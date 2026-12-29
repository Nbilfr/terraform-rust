//! The `s3` backend, with AWS credentials and request signing.

use super::web::{self, escape, hex, hmac256, host_of, sha256, tag, tags, Client, Headers, Options, Reply};
use super::{env, expand, locked, same_lock, Conf, LockInfo, Remote, Res};
use crate::json::Json;
use crate::value::go_quote;
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::time::Duration;

// ---- Signing ----

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Creds {
    key: String,
    secret: String,
    token: Option<String>,
    /// When to fetch new ones, in Unix seconds.
    expires: Option<i64>,
}

struct Signer<'a> {
    creds: &'a Creds,
    region: &'a str,
    service: &'a str,
    now: i64,
}

impl Signer<'_> {
    /// Adds the signature version 4 headers to a request.
    fn sign(&self, method: &str, url: &str, extra: &Headers, body: &[u8]) -> Headers {
        let (base, rest) = web::split_url(url);
        let (path, query) = rest.split_once('?').unwrap_or((rest, ""));
        let stamp: String = crate::funcs::rfc3339(self.now).chars().filter(|c| !matches!(c, '-' | ':')).collect();
        let day = &stamp[..8];
        let digest = hex(sha256(body));
        let mut h = extra.clone();
        h.push(("x-amz-date".into(), stamp.clone()));
        if self.service == "s3" {
            h.push(("x-amz-content-sha256".into(), digest.clone()));
        }
        if let Some(t) = &self.creds.token {
            h.push(("x-amz-security-token".into(), t.clone()));
        }
        let mut signed: Vec<(String, String)> = h.iter().map(|(k, v)| (k.to_ascii_lowercase(), v.split_whitespace().collect::<Vec<_>>().join(" "))).collect();
        signed.push(("host".into(), host_of(base).into()));
        signed.sort();
        let names = signed.iter().map(|(k, _)| &**k).collect::<Vec<_>>().join(";");
        let mut q: Vec<&str> = query.split('&').filter(|p| !p.is_empty()).collect();
        q.sort();
        let q: Vec<String> = q.iter().map(|p| if p.contains('=') { p.to_string() } else { format!("{p}=") }).collect();
        let lines: String = signed.iter().map(|(k, v)| format!("{k}:{v}\n")).collect();
        let request = format!("{method}\n{}\n{}\n{lines}\n{names}\n{digest}", if path.is_empty() { "/" } else { path }, q.join("&"));
        let scope = format!("{day}/{}/{}/aws4_request", self.region, self.service);
        let text = format!("AWS4-HMAC-SHA256\n{stamp}\n{scope}\n{}", hex(sha256(request.as_bytes())));
        let mut k = hmac256(format!("AWS4{}", self.creds.secret).as_bytes(), day.as_bytes());
        for part in [self.region, self.service, "aws4_request"] {
            k = hmac256(&k, part.as_bytes());
        }
        h.push(("Authorization".into(), format!("AWS4-HMAC-SHA256 Credential={}/{scope}, SignedHeaders={names}, Signature={}", self.creds.key, hex(hmac256(&k, text.as_bytes())))));
        h
    }
}

// ---- Shared configuration files ----

type Profiles = BTreeMap<String, BTreeMap<String, String>>;

fn read_ini(text: &str, out: &mut Profiles) {
    let mut cur = String::new();
    for l in text.lines() {
        let t = l.trim();
        if t.is_empty() || t.starts_with(['#', ';']) {
            continue;
        }
        if let Some(n) = t.strip_prefix('[').and_then(|t| t.split(']').next()) {
            let n = n.trim();
            let (kind, name) = n.split_once(char::is_whitespace).map_or(("", n), |(k, r)| (k, r.trim()));
            // Names may be quoted, which matters when they contain spaces.
            let name = name.trim_matches(['"', '\'']);
            cur = match kind {
                "" | "profile" => name.into(),
                k => format!("{k} {name}"),
            };
            out.entry(cur.clone()).or_default();
        } else if let (Some((k, v)), false) = (t.split_once('='), l.starts_with([' ', '\t'])) {
            let v = v.split(" #").next().unwrap_or("").trim();
            out.entry(cur.clone()).or_default().insert(k.trim().to_ascii_lowercase(), v.into());
        }
    }
}

// ---- Credentials ----

/// One role to assume, from the backend block or a profile.
#[derive(Clone, Default)]
struct Role {
    arn: String,
    session: Option<String>,
    duration: Option<i64>,
    external_id: Option<String>,
    policy: Option<String>,
    policy_arns: Vec<String>,
    source_identity: Option<String>,
    tags: BTreeMap<String, String>,
    transitive: Vec<String>,
    token: Option<String>,
    token_file: Option<String>,
}

struct Account {
    client: Client,
    region: String,
    given: Option<Creds>,
    profile: Option<String>,
    profiles: Profiles,
    sts: Option<String>,
    sts_region: String,
    sso: Option<String>,
    metadata: Option<String>,
    use_metadata: bool,
    role: Option<Role>,
    web_role: Option<Role>,
    cached: Mutex<Option<Creds>>,
}

fn dns_suffix(region: &str) -> &'static str {
    match region {
        r if r.starts_with("cn-") => "amazonaws.com.cn",
        r if r.starts_with("us-iso-") => "c2s.ic.gov",
        r if r.starts_with("us-isob-") => "sc2s.sgov.gov",
        r if r.starts_with("us-isof-") => "csp.hci.ic.gov",
        r if r.starts_with("eu-isoe-") => "cloud.adc-e.uk",
        r if r.starts_with("eusc-") => "amazonaws.eu",
        _ => "amazonaws.com",
    }
}

fn expiry(t: Option<&str>) -> Option<i64> {
    t.and_then(|t| crate::funcs::parse_time(t).ok()).map(|t| t.unix)
}

fn from_json(j: &Json) -> Option<Creds> {
    let g = |ks: &[&str]| ks.iter().find_map(|k| j.get(k).and_then(Json::as_str)).map(String::from);
    let expires = j.get("expiration").and_then(Json::as_i64).map(|ms| ms / 1000).or_else(|| expiry(g(&["Expiration", "expiration"]).as_deref()));
    Some(Creds { key: g(&["AccessKeyId", "accessKeyId"])?, secret: g(&["SecretAccessKey", "secretAccessKey"])?, token: g(&["SessionToken", "Token", "sessionToken"]), expires })
}

impl Account {
    fn creds(&self) -> Res<Creds> {
        let mut c = crate::core::lock(&self.cached);
        if let Some(c) = c.as_ref().filter(|c| c.expires.is_none_or(|e| e > crate::funcs::now() + 300)) {
            return Ok(c.clone());
        }
        let mut got = match &self.web_role {
            Some(r) => self.web_identity(r)?,
            None => self.base()?,
        };
        if let Some(r) = &self.role {
            got = self.assume(&got, r)?;
        }
        *c = Some(got.clone());
        Ok(got)
    }

    fn base(&self) -> Res<Creds> {
        if let Some(c) = &self.given {
            return Ok(c.clone());
        }
        // A profile named in the configuration wins over the environment.
        if let Some(p) = &self.profile {
            return self.from_profile(p, 0);
        }
        if let (Some(key), Some(secret)) = (env("AWS_ACCESS_KEY_ID").or(env("AWS_ACCESS_KEY")), env("AWS_SECRET_ACCESS_KEY").or(env("AWS_SECRET_KEY"))) {
            return Ok(Creds { key, secret, token: env("AWS_SESSION_TOKEN"), expires: None });
        }
        if let Some(p) = env("AWS_PROFILE").or(env("AWS_DEFAULT_PROFILE")) {
            return self.from_profile(&p, 0);
        }
        if let (Some(f), Some(arn)) = (env("AWS_WEB_IDENTITY_TOKEN_FILE"), env("AWS_ROLE_ARN")) {
            return self.web_identity(&Role { arn, token_file: Some(f), session: env("AWS_ROLE_SESSION_NAME"), ..Role::default() });
        }
        if self.profiles.get("default").is_some_and(|p| ["aws_access_key_id", "role_arn", "sso_session", "sso_start_url", "credential_process", "login_session"].iter().any(|k| p.contains_key(*k))) {
            return self.from_profile("default", 0);
        }
        self.container().or_else(|| self.instance()).ok_or_else(|| "No valid credential sources found: set the AWS_ACCESS_KEY_ID and AWS_SECRET_ACCESS_KEY environment variables, name a profile, or run where a role is attached.".into())
    }

    fn from_profile(&self, name: &str, depth: usize) -> Res<Creds> {
        let name = name.trim_matches(['"', '\'']);
        let p = self.profiles.get(name).ok_or_else(|| format!("failed to get shared config profile, {name}"))?;
        if depth > 8 {
            return Err(format!("the source_profile settings of profile {name} form a loop"));
        }
        let g = |k: &str| p.get(k).filter(|v| !v.is_empty()).cloned();
        let keys = || Some(Creds { key: g("aws_access_key_id")?, secret: g("aws_secret_access_key")?, token: g("aws_session_token"), expires: None });
        if let Some(arn) = g("role_arn") {
            let r = Role { arn, session: g("role_session_name"), external_id: g("external_id"), duration: g("duration_seconds").and_then(|d| d.parse().ok()), token_file: g("web_identity_token_file"), ..Role::default() };
            if r.token_file.is_some() {
                return self.web_identity(&r);
            }
            if g("mfa_serial").is_some() {
                return export(name);
            }
            let from = match (g("source_profile"), g("credential_source").as_deref()) {
                // A profile may name itself as the source of its own keys.
                (Some(s), _) if s == name => keys().ok_or_else(|| format!("profile {name} has no access keys"))?,
                (Some(s), _) => self.from_profile(&s, depth + 1)?,
                (_, Some("Environment")) => Creds { key: env("AWS_ACCESS_KEY_ID").unwrap_or_default(), secret: env("AWS_SECRET_ACCESS_KEY").unwrap_or_default(), token: env("AWS_SESSION_TOKEN"), expires: None },
                (_, Some("EcsContainer")) => self.container().ok_or("no container credentials are available")?,
                (_, Some("Ec2InstanceMetadata")) => self.instance().ok_or("no instance credentials are available")?,
                _ => return Err(format!("profile {name} has a role_arn but neither source_profile nor credential_source")),
            };
            return self.assume(&from, &r);
        }
        if let Some(c) = keys() {
            return Ok(c);
        }
        if let Some(line) = g("credential_process") {
            let t = web::shell(&line)?;
            return Json::parse(&t).ok().as_ref().and_then(from_json).ok_or_else(|| "the output of credential_process is not valid".into());
        }
        if g("sso_session").is_some() || g("sso_start_url").is_some() {
            return self.sso(name, p);
        }
        // Newer sign-in methods are left to the AWS CLI that created them.
        export(name)
    }

    fn sso(&self, name: &str, p: &BTreeMap<String, String>) -> Res<Creds> {
        let session = p.get("sso_session").and_then(|s| self.profiles.get(&format!("sso-session {s}")));
        let g = |k: &str| p.get(k).or(session.and_then(|s| s.get(k))).cloned().ok_or_else(|| format!("profile {name} has no {k}"));
        let id = match p.get("sso_session") {
            Some(s) => s.clone(),
            None => g("sso_start_url")?,
        };
        let file = super::home().join(".aws/sso/cache").join(format!("{}.json", hex(web::sha1(id.as_bytes()))));
        let stale = || format!("the SSO session of profile {name} has expired or is invalid; run \"aws sso login --profile {name}\"");
        let j = std::fs::read_to_string(file).ok().and_then(|t| Json::parse(&t).ok()).ok_or_else(stale)?;
        let live = expiry(j.get("expiresAt").and_then(Json::as_str)).is_none_or(|e| e > crate::funcs::now());
        if !live {
            // The CLI can renew sessions that have a refresh token.
            return export(name).map_err(|_| stale());
        }
        let token = j.get("accessToken").and_then(Json::as_str).ok_or_else(stale)?;
        let region = g("sso_region")?;
        let base = self.sso.clone().unwrap_or(format!("https://portal.sso.{region}.{}", dns_suffix(&region)));
        let url = format!("{base}/federation/credentials?role_name={}&account_id={}", escape(&g("sso_role_name")?, false), g("sso_account_id")?);
        let r = self.client.send("GET", &url, &web::headers(&[("x-amz-sso_bearer_token", token)]), None)?;
        if matches!(r.status, 401 | 403) {
            return Err(stale());
        }
        r.check("AWS SSO")?.json()?.get("roleCredentials").and_then(from_json).ok_or_else(stale)
    }

    fn container(&self) -> Option<Creds> {
        let url = env("AWS_CONTAINER_CREDENTIALS_RELATIVE_URI").map(|p| format!("http://169.254.170.2{p}")).or(env("AWS_CONTAINER_CREDENTIALS_FULL_URI"))?;
        let token = env("AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE").and_then(|f| std::fs::read_to_string(f).ok()).map(|t| t.trim().to_string()).or(env("AWS_CONTAINER_AUTHORIZATION_TOKEN"));
        let h = token.map(|t| ("Authorization".to_string(), t)).into_iter().collect();
        let r = Client::quick().send("GET", &url, &h, None).ok().filter(Reply::ok)?;
        from_json(&r.json().ok()?)
    }

    fn metadata(&self, path: &str) -> Option<String> {
        if !self.use_metadata || env("AWS_EC2_METADATA_DISABLED").is_some_and(|v| v.eq_ignore_ascii_case("true")) {
            return None;
        }
        let base = self.metadata.as_deref().unwrap_or("http://169.254.169.254").trim_end_matches('/');
        let c = Client::quick();
        let t = c.send("PUT", &format!("{base}/latest/api/token"), &web::headers(&[("X-aws-ec2-metadata-token-ttl-seconds", "21600")]), None).ok()?;
        let h = if t.ok() { web::headers(&[("X-aws-ec2-metadata-token", &t.text())]) } else { Vec::new() };
        c.send("GET", &format!("{base}/latest/{path}"), &h, None).ok().filter(Reply::ok).map(|r| r.text())
    }

    fn instance(&self) -> Option<Creds> {
        let roles = "meta-data/iam/security-credentials/";
        let name = self.metadata(roles)?;
        from_json(&Json::parse(&self.metadata(&format!("{roles}{}", name.lines().next()?.trim()))?).ok()?)
    }

    fn sts_url(&self) -> String {
        self.sts.clone().unwrap_or_else(|| format!("https://sts.{}.{}/", self.sts_region, dns_suffix(&self.sts_region)))
    }

    fn role_fields(&self, action: &str, r: &Role) -> Vec<(String, String)> {
        let mut f: Vec<(String, String)> = vec![("Action".into(), action.into()), ("Version".into(), "2011-06-15".into()), ("RoleArn".into(), r.arn.clone())];
        f.push(("RoleSessionName".into(), r.session.clone().unwrap_or_else(|| format!("terraform-{}", crate::funcs::now()))));
        let mut add = |k: &str, v: Option<String>| f.extend(v.map(|v| (k.to_string(), v)));
        add("DurationSeconds", r.duration.map(|d| d.to_string()));
        add("ExternalId", r.external_id.clone());
        add("Policy", r.policy.clone());
        add("SourceIdentity", r.source_identity.clone());
        r.policy_arns.iter().enumerate().for_each(|(i, a)| add(&format!("PolicyArns.member.{}.arn", i + 1), Some(a.clone())));
        for (i, (k, v)) in r.tags.iter().enumerate() {
            add(&format!("Tags.member.{}.Key", i + 1), Some(k.clone()));
            add(&format!("Tags.member.{}.Value", i + 1), Some(v.clone()));
        }
        r.transitive.iter().enumerate().for_each(|(i, t)| add(&format!("TransitiveTagKeys.member.{}", i + 1), Some(t.clone())));
        f
    }

    fn sts(&self, creds: Option<&Creds>, fields: &[(String, String)]) -> Res<String> {
        let body = web::form(&fields.iter().map(|(k, v)| (&**k, &**v)).collect::<Vec<_>>());
        let url = self.sts_url();
        let h = web::headers(&[("Content-Type", "application/x-www-form-urlencoded; charset=utf-8")]);
        let r = self.client.send_signed("POST", &url, Some(body.as_bytes()), &|| {
            Ok(creds.map_or(h.clone(), |c| Signer { creds: c, region: &self.sts_region, service: "sts", now: crate::funcs::now() }.sign("POST", &url, &h, body.as_bytes())))
        })?;
        if r.ok() {
            return Ok(r.text());
        }
        let t = r.text();
        Err(match (tag(&t, "Code"), tag(&t, "Message")) {
            (Some(c), m) => format!("{c}: {}", m.unwrap_or_default()),
            _ => r.explain("AWS STS"),
        })
    }

    fn assume(&self, from: &Creds, r: &Role) -> Res<Creds> {
        let t = self.sts(Some(from), &self.role_fields("AssumeRole", r)).map_err(|e| format!("Cannot assume IAM Role {}: {e}", go_quote(&r.arn)))?;
        sts_creds(&t)
    }

    fn web_identity(&self, r: &Role) -> Res<Creds> {
        let token = match (&r.token, &r.token_file) {
            (Some(t), _) => t.clone(),
            (_, Some(f)) => std::fs::read_to_string(expand(f)).map_err(|e| format!("cannot read the web identity token file {f}: {e}"))?.trim().into(),
            _ => return Err("a web identity token or token file is required".into()),
        };
        let mut f = self.role_fields("AssumeRoleWithWebIdentity", r);
        f.push(("WebIdentityToken".into(), token));
        let t = self.sts(None, &f).map_err(|e| format!("Cannot assume IAM Role {} with web identity: {e}", go_quote(&r.arn)))?;
        sts_creds(&t)
    }

    fn call(&self, service: &str, method: &str, url: &str, h: &Headers, body: Option<&[u8]>) -> Res<Reply> {
        let c = self.creds()?;
        self.client.send_signed(method, url, body, &|| Ok(Signer { creds: &c, region: &self.region, service, now: crate::funcs::now() }.sign(method, url, h, body.unwrap_or(&[]))))
    }
}

/// Lets the AWS CLI resolve a profile that uses a method unknown here.
fn export(profile: &str) -> Res<Creds> {
    let t = web::run("aws", &["configure", "export-credentials", "--profile", profile, "--format", "process"], &[]).map_err(|e| format!("cannot get credentials for profile {profile}: {e}"))?;
    Json::parse(&t).ok().as_ref().and_then(from_json).ok_or_else(|| format!("the AWS CLI returned no credentials for profile {profile}"))
}

fn sts_creds(t: &str) -> Res<Creds> {
    let g = |k| tag(t, k);
    match (g("AccessKeyId"), g("SecretAccessKey")) {
        (Some(key), Some(secret)) => Ok(Creds { key, secret, token: g("SessionToken"), expires: expiry(g("Expiration").as_deref()) }),
        _ => Err("AWS STS returned no credentials".into()),
    }
}

// ---- The backend ----

pub struct S3 {
    acct: Account,
    bucket: String,
    key: String,
    prefix: String,
    base: String,
    dynamo: String,
    table: Option<String>,
    lockfile: bool,
    acl: Option<String>,
    encrypt: bool,
    kms: Option<String>,
    customer_key: Option<Vec<u8>>,
    checksum: bool,
}

const SETTINGS: &[&str] = &[
    "bucket", "key", "region", "allowed_account_ids", "dynamodb_endpoint", "ec2_metadata_service_endpoint", "ec2_metadata_service_endpoint_mode", "endpoint", "endpoints", "forbidden_account_ids",
    "iam_endpoint", "sts_endpoint", "sts_region", "encrypt", "acl", "access_key", "secret_key", "kms_key_id", "dynamodb_table", "use_lockfile", "profile", "retry_mode", "shared_config_files",
    "shared_credentials_file", "shared_credentials_files", "token", "skip_credentials_validation", "skip_requesting_account_id", "skip_metadata_api_check", "skip_region_validation", "skip_s3_checksum",
    "sse_customer_key", "workspace_key_prefix", "force_path_style", "use_path_style", "max_retries", "custom_ca_bundle", "http_proxy", "https_proxy", "no_proxy", "insecure", "use_fips_endpoint",
    "use_dualstack_endpoint", "assume_role", "assume_role_with_web_identity",
];

fn role(c: &Conf, web: bool) -> Res<Role> {
    let e = |k: &str, v: &str| if web { c.env(k, &[v]) } else { c.str(k) };
    let duration = c.str("duration").map(|d| crate::session::duration(&d)).transpose()?.map(|d: Duration| d.as_secs() as i64);
    Ok(Role {
        arn: e("role_arn", "AWS_ROLE_ARN").ok_or("role_arn must be set to assume a role")?,
        session: e("session_name", "AWS_ROLE_SESSION_NAME"),
        duration,
        external_id: c.str("external_id"),
        policy: c.str("policy"),
        policy_arns: c.list("policy_arns"),
        source_identity: c.str("source_identity"),
        tags: c.map("tags"),
        transitive: c.list("transitive_tag_keys"),
        token: c.str("web_identity_token"),
        token_file: e("web_identity_token_file", "AWS_WEB_IDENTITY_TOKEN_FILE"),
    })
}

impl S3 {
    pub fn new(c: &Conf) -> Res<S3> {
        c.only(SETTINGS)?;
        let (bucket, key) = (c.need("bucket", &[])?, c.need("key", &[])?);
        if key.starts_with('/') || key.ends_with('/') {
            return Err("The value of \"key\" must not start or end with \"/\"".into());
        }
        let prefix = if c.has("workspace_key_prefix") { c.str("workspace_key_prefix").unwrap_or_default() } else { "env:".into() };
        if prefix.starts_with('/') || prefix.ends_with('/') {
            return Err("The value of \"workspace_key_prefix\" must not start or end with \"/\"".into());
        }
        if c.on("insecure", &[])? {
            return Err("The insecure argument is not supported: state often holds secrets, so certificates are always checked. Set custom_ca_bundle to trust a private certificate authority.".into());
        }
        let mut profiles = Profiles::new();
        let files = |k: &str, vars: &[&str], default: &str| {
            let l = c.list(k);
            if l.is_empty() { vars.iter().find_map(|v| env(v)).map_or(vec![default.to_string()], |v| vec![v]) } else { l }
        };
        let mut creds = files("shared_credentials_files", &["AWS_SHARED_CREDENTIALS_FILE"], "~/.aws/credentials");
        if let Some(f) = c.str("shared_credentials_file") {
            creds = vec![f];
        }
        for f in files("shared_config_files", &["AWS_SHARED_CONFIG_FILE", "AWS_CONFIG_FILE"], "~/.aws/config").iter().chain(&creds) {
            if let Ok(t) = std::fs::read_to_string(expand(f)) {
                read_ini(&t, &mut profiles);
            }
        }
        let profile = c.str("profile");
        let named = profile.clone().or(env("AWS_PROFILE")).unwrap_or("default".into());
        let ca = c.env("custom_ca_bundle", &["AWS_CA_BUNDLE"]).map(|p| std::fs::read_to_string(expand(&p)).map_err(|e| format!("cannot read {p}: {e}"))).transpose()?;
        let client = Client::new(Options { ca, proxy: c.str("https_proxy").or(c.str("http_proxy")), retries: Some(c.int("max_retries", &["AWS_MAX_ATTEMPTS"])?.unwrap_or(5).clamp(0, 50) as u32), ..Options::default() })?;
        let ends = c.sub("endpoints");
        let end = |k: &str, old: &str, vars: &[&str]| ends.as_ref().and_then(|e| e.str(k)).or(c.str(old)).or_else(|| vars.iter().find_map(|v| env(v))).or(env("AWS_ENDPOINT_URL")).map(|e| {
            let e = e.trim_end_matches('/').to_string();
            if e.contains("://") { e } else { format!("https://{e}") }
        });
        let mut acct = Account {
            client,
            region: String::new(),
            given: match (c.str("access_key"), c.str("secret_key")) {
                (Some(key), Some(secret)) => Some(Creds { key, secret, token: c.env("token", &[]), expires: None }),
                (None, None) => None,
                _ => return Err("access_key and secret_key must be set together".into()),
            },
            profile,
            sts: end("sts", "sts_endpoint", &["AWS_ENDPOINT_URL_STS", "AWS_STS_ENDPOINT"]),
            sts_region: String::new(),
            sso: end("sso", "", &["AWS_ENDPOINT_URL_SSO"]),
            metadata: c.env("ec2_metadata_service_endpoint", &["AWS_EC2_METADATA_SERVICE_ENDPOINT", "AWS_METADATA_URL"]),
            use_metadata: !c.on("skip_metadata_api_check", &[])?,
            role: c.sub("assume_role").map(|r| role(&r, false)).transpose()?,
            web_role: c.sub("assume_role_with_web_identity").map(|r| role(&r, true)).transpose()?,
            cached: Mutex::new(None),
            profiles,
        };
        let from_file = acct.profiles.get(named.trim_matches(['"', '\''])).and_then(|p| p.get("region")).cloned();
        let region = c.env("region", &["AWS_REGION", "AWS_DEFAULT_REGION"]).or(from_file).or_else(|| acct.metadata("meta-data/placement/region"));
        acct.region = region.ok_or("Missing region value: the \"region\" attribute or the \"AWS_REGION\" or \"AWS_DEFAULT_REGION\" environment variables must be set.")?;
        acct.sts_region = c.str("sts_region").unwrap_or(acct.region.clone());

        let kms = c.str("kms_key_id");
        let customer_key = c.env("sse_customer_key", &["AWS_SSE_CUSTOMER_KEY"]).map(|k| if k.len() == 44 { web::unb64(&k).map_err(|e| format!("sse_customer_key must be base64 encoded: {e}")) } else { Err("sse_customer_key must be 44 characters in length".into()) }).transpose()?;
        if kms.is_some() && customer_key.is_some() {
            return Err("Only one of \"kms_key_id\" and \"sse_customer_key\" can be set. A customer key can also come from the AWS_SSE_CUSTOMER_KEY environment variable.".into());
        }
        let r = &acct.region;
        let (fips, dual) = (c.on("use_fips_endpoint", &["AWS_USE_FIPS_ENDPOINT"])?, c.on("use_dualstack_endpoint", &["AWS_USE_DUALSTACK_ENDPOINT"])?);
        let custom = end("s3", "endpoint", &["AWS_ENDPOINT_URL_S3", "AWS_S3_ENDPOINT"]);
        let service = custom.unwrap_or_else(|| format!("https://s3{}{}.{r}.{}", if fips { "-fips" } else { "" }, if dual { ".dualstack" } else { "" }, dns_suffix(r)));
        // Certificates only cover one level of names below the service.
        let path_style = c.on("use_path_style", &[])? || c.on("force_path_style", &[])? || bucket.contains('.');
        let base = match service.split_once("://") {
            Some((scheme, host)) if !path_style => format!("{scheme}://{bucket}.{host}"),
            _ => format!("{service}/{bucket}"),
        };
        let dynamo = end("dynamodb", "dynamodb_endpoint", &["AWS_ENDPOINT_URL_DYNAMODB", "AWS_DYNAMODB_ENDPOINT"]).unwrap_or_else(|| format!("https://dynamodb{}.{r}.{}", if fips { "-fips" } else { "" }, dns_suffix(r)));
        let out = S3 {
            bucket, key, prefix, base, dynamo,
            table: c.str("dynamodb_table"),
            lockfile: c.on("use_lockfile", &[])?,
            acl: c.str("acl"),
            encrypt: c.on("encrypt", &[])?,
            kms, customer_key,
            checksum: !c.on("skip_s3_checksum", &[])?,
            acct,
        };
        let (allowed, forbidden) = (c.list("allowed_account_ids"), c.list("forbidden_account_ids"));
        if !allowed.is_empty() && !forbidden.is_empty() {
            return Err("Only one of \"allowed_account_ids\" and \"forbidden_account_ids\" can be set.".into());
        }
        if !allowed.is_empty() || !forbidden.is_empty() {
            let f = [("Action".to_string(), "GetCallerIdentity".to_string()), ("Version".into(), "2011-06-15".into())];
            let id = tag(&out.acct.sts(Some(&out.acct.creds()?), &f)?, "Account").unwrap_or_default();
            if forbidden.contains(&id) || (!allowed.is_empty() && !allowed.contains(&id)) {
                return Err(format!("AWS account ID not allowed: {id}"));
            }
        }
        Ok(out)
    }

    fn path(&self, ws: &str) -> String {
        match (ws, &*self.prefix) {
            ("default", _) => self.key.clone(),
            (_, "") => format!("{ws}/{}", self.key),
            (_, p) => format!("{p}/{ws}/{}", self.key),
        }
    }

    fn url(&self, path: &str) -> String {
        format!("{}/{}", self.base, escape(path, true))
    }

    fn customer(&self, h: &mut Headers) {
        if let (Some(k), true) = (&self.customer_key, self.encrypt) {
            h.push(("x-amz-server-side-encryption-customer-algorithm".into(), "AES256".into()));
            h.push(("x-amz-server-side-encryption-customer-key".into(), web::b64(k)));
            h.push(("x-amz-server-side-encryption-customer-key-md5".into(), web::b64(web::md5(k))));
        }
    }

    fn fail(&self, r: &Reply, what: &str) -> String {
        let t = r.text();
        match tag(&t, "Code").as_deref() {
            Some("NoSuchBucket") => format!("S3 bucket {} does not exist.\n\nThe referenced S3 bucket must have been previously created. If the S3 bucket\nwas created within the last minute, please wait for a minute or two and try\nagain.", go_quote(&self.bucket)),
            Some("PermanentRedirect" | "AuthorizationHeaderMalformed") => format!("{what}: the bucket is in another region{}; the configured region is {}", tag(&t, "Region").map_or(String::new(), |r| format!(" ({r})")), self.acct.region),
            Some(c) => format!("{what}: {c}: {}", tag(&t, "Message").unwrap_or_default()),
            None => r.explain(what),
        }
    }

    /// Reads any object of the bucket; `query` may name a version.
    pub fn read(&self, key: &str, query: &str) -> Res<Vec<u8>> {
        let r = self.acct.call("s3", "GET", &format!("{}{query}", self.url(key)), &Vec::new(), None)?;
        if r.ok() { Ok(r.body) } else { Err(self.fail(&r, &format!("Unable to access object {} in S3 bucket {}", go_quote(key), go_quote(&self.bucket)))) }
    }

    /// Names of all objects that start with a prefix.
    pub fn names(&self, prefix: &str) -> Res<Vec<String>> {
        let (mut out, mut next) = (Vec::new(), None::<String>);
        loop {
            let more = next.take().map_or(String::new(), |n| format!("continuation-token={}&", escape(&n, false)));
            let r = self.acct.call("s3", "GET", &format!("{}/?{more}list-type=2&max-keys=1000&prefix={}", self.base, escape(prefix, false)), &Vec::new(), None)?;
            if !r.ok() {
                return Err(self.fail(&r, &format!("Unable to list objects in S3 bucket {} with prefix {}", go_quote(&self.bucket), go_quote(prefix))));
            }
            let t = r.text();
            out.extend(tags(&t, "Key"));
            next = tag(&t, "NextContinuationToken").filter(|n| !n.is_empty());
            if next.is_none() {
                return Ok(out);
            }
        }
    }

    fn fetch(&self, path: &str) -> Res<Option<Vec<u8>>> {
        let mut h = Vec::new();
        self.customer(&mut h);
        let r = self.acct.call("s3", "GET", &self.url(path), &h, None)?;
        match r.status {
            200 => Ok(Some(r.body).filter(|b| !b.is_empty())),
            404 if tag(&r.text(), "Code").as_deref() != Some("NoSuchBucket") => Ok(None),
            _ => Err(self.fail(&r, &format!("Unable to access object {} in S3 bucket {}", go_quote(path), go_quote(&self.bucket)))),
        }
    }

    fn store(&self, path: &str, data: &[u8], create: bool) -> Res<Reply> {
        let mut h = web::headers(&[("Content-Type", "application/json")]);
        if self.checksum {
            h.push(("x-amz-checksum-sha256".into(), web::b64(sha256(data))));
        }
        if create {
            h.push(("If-None-Match".into(), "*".into()));
        }
        if self.encrypt {
            match (&self.kms, &self.customer_key) {
                (Some(k), _) => {
                    h.push(("x-amz-server-side-encryption".into(), "aws:kms".into()));
                    h.push(("x-amz-server-side-encryption-aws-kms-key-id".into(), k.clone()));
                }
                (_, Some(_)) => self.customer(&mut h),
                _ => h.push(("x-amz-server-side-encryption".into(), "AES256".into())),
            }
        }
        h.extend(self.acl.clone().map(|a| ("x-amz-acl".into(), a)));
        self.acct.call("s3", "PUT", &self.url(path), &h, Some(data))
    }

    fn remove(&self, path: &str) -> Res<()> {
        let r = self.acct.call("s3", "DELETE", &self.url(path), &Vec::new(), None)?;
        if r.ok() || r.status == 404 { Ok(()) } else { Err(self.fail(&r, &format!("failed to delete {path}"))) }
    }

    // DynamoDB keeps locks and digests of states in one table.

    fn table(&self, op: &str, mut fields: Vec<(&str, Json)>) -> Res<Result<Json, (String, String)>> {
        fields.insert(0, ("TableName", Json::str(self.table.clone().unwrap_or_default())));
        let body = super::obj(fields).compact();
        let h = web::headers(&[("Content-Type", "application/x-amz-json-1.0"), ("X-Amz-Target", &format!("DynamoDB_20120810.{op}"))]);
        let r = self.acct.call("dynamodb", "POST", &format!("{}/", self.dynamo), &h, Some(body.as_bytes()))?;
        let j = r.json().unwrap_or(Json::Null);
        if r.ok() {
            return Ok(Ok(j));
        }
        let g = |k: &str| j.get(k).and_then(Json::as_str).unwrap_or("").to_string();
        let kind = g("__type").rsplit('#').next().unwrap_or("").to_string();
        let msg = if g("message").is_empty() { g("Message") } else { g("message") };
        Ok(Err(if kind.is_empty() { ("".into(), r.explain("DynamoDB")) } else { (kind.clone(), format!("{kind}: {msg}")) }))
    }

    fn row(&self, id: &str, more: Vec<(&str, &str)>) -> Json {
        let s = |v: &str| super::obj(vec![("S", Json::str(v))]);
        super::obj([("LockID", id)].into_iter().chain(more).map(|(k, v)| (k, s(v))).collect())
    }

    fn column(&self, id: &str, name: &str) -> Res<Option<String>> {
        let j = self.table("GetItem", vec![("Key", self.row(id, vec![])), ("ConsistentRead", Json::Bool(true))])?.map_err(|e| format!("Unable to retrieve item from DynamoDB table {}: {}", go_quote(self.table.as_deref().unwrap_or("")), e.1))?;
        Ok(j.get("Item").and_then(|i| i.get(name)).and_then(|d| d.get("S")).and_then(Json::as_str).map(String::from))
    }

    fn lock_id(&self, ws: &str) -> String {
        format!("{}/{}", self.bucket, self.path(ws))
    }

    fn unlock_file(&self, ws: &str, id: &str) -> Res<()> {
        let p = format!("{}.tflock", self.path(ws));
        let held = self.fetch(&p)?.ok_or_else(|| format!("unable to retrieve file from S3 bucket '{}' with key '{p}'", self.bucket))?;
        same_lock(&String::from_utf8_lossy(&held), id)?;
        self.remove(&p)
    }

    fn unlock_table(&self, ws: &str, id: &str) -> Res<()> {
        let row = self.lock_id(ws);
        let held = self.column(&row, "Info")?.ok_or_else(|| format!("no lock info found for {} within the DynamoDB table", go_quote(&row)))?;
        same_lock(&held, id)?;
        self.table("DeleteItem", vec![("Key", self.row(&row, vec![]))])?.map(drop).map_err(|e| e.1)
    }

    fn lock_file(&self, ws: &str, info: &LockInfo) -> Res<()> {
        let p = format!("{}.tflock", self.path(ws));
        let r = self.store(&p, info.text(&self.lock_id(ws)).as_bytes(), true)?;
        if r.ok() {
            return Ok(());
        }
        let why = self.fail(&r, "operation error S3: PutObject");
        if !matches!(r.status, 409 | 412) {
            return Err(why);
        }
        let held = self.fetch(&p)?.map(|b| String::from_utf8_lossy(&b).into_owned());
        // A retried request can run into the lock its first attempt made.
        if held.as_deref().is_some_and(|h| same_lock(h, &info.id).is_ok()) {
            return Ok(());
        }
        Err(locked(why, held.as_deref(), None))
    }
}

impl Remote for S3 {
    fn get(&self, ws: &str) -> Res<Option<Vec<u8>>> {
        let p = self.path(ws);
        let start = std::time::Instant::now();
        loop {
            let data = self.fetch(&p)?;
            let want = if self.table.is_some() { self.column(&format!("{}-md5", self.lock_id(ws)), "Digest")? } else { None };
            let have = data.as_ref().map_or(String::new(), |d| hex(web::md5(d)));
            match want.filter(|w| w.len() == 32) {
                Some(w) if w != have => {
                    if start.elapsed() > Duration::from_secs(10) {
                        return Err(format!("state data in S3 does not have the expected content.\n\nThe checksum calculated for the state stored in S3 does not match the checksum\nstored in DynamoDB.\n\nBucket: {}\nKey:    {p}\nCalculated checksum: {have}\nStored checksum:     {w}\n\nThis may be caused by unusually long delays in S3 processing a previous state\nupdate. Please wait for a minute or two and try again.\n\nIf this problem persists, and neither S3 nor DynamoDB are experiencing an\noutage, you may need to manually verify the remote state and update the Digest\nvalue stored in the DynamoDB table", self.bucket));
                    }
                    std::thread::sleep(Duration::from_secs(2));
                }
                _ => return Ok(data),
            }
        }
    }

    fn put(&self, ws: &str, data: &[u8], _: Option<&str>) -> Res<()> {
        let p = self.path(ws);
        let r = self.store(&p, data, false)?;
        if !r.ok() {
            return Err(self.fail(&r, "failed to upload state"));
        }
        if self.table.is_some() {
            let row = self.row(&format!("{}-md5", self.lock_id(ws)), vec![("Digest", &hex(web::md5(data)))]);
            self.table("PutItem", vec![("Item", row)])?.map_err(|e| format!("failed to store state MD5: {}", e.1))?;
        }
        Ok(())
    }

    fn lock(&self, ws: &str, info: &LockInfo) -> Res<Option<String>> {
        if self.lockfile {
            self.lock_file(ws, info)?;
        }
        if self.table.is_some() {
            let id = self.lock_id(ws);
            let item = self.row(&id, vec![("Info", &info.text(&id))]);
            let r = self.table("PutItem", vec![("Item", item), ("ConditionExpression", Json::str("attribute_not_exists(LockID)"))]).and_then(|r| r.or_else(|(kind, why)| {
                let held = if kind == "ConditionalCheckFailedException" { self.column(&id, "Info")? } else { return Err(why) };
                if held.as_deref().is_some_and(|h| same_lock(h, &info.id).is_ok()) { Ok(Json::Null) } else { Err(locked(why, held.as_deref(), None)) }
            }));
            if let Err(e) = r {
                if self.lockfile {
                    self.unlock_file(ws, &info.id).map_err(|u| format!("failed to clean up file lock after DynamoDB lock error: {u}; original error: {e}"))?;
                }
                return Err(e);
            }
        }
        Ok((self.lockfile || self.table.is_some()).then(|| info.id.clone()))
    }

    fn unlock(&self, ws: &str, id: &str) -> Res<()> {
        let f = if self.lockfile { self.unlock_file(ws, id) } else { Ok(()) };
        let t = if self.table.is_some() { self.unlock_table(ws, id) } else { Ok(()) };
        match (f, t) {
            (Err(a), Err(b)) => Err(format!("failed to unlock both S3 and DynamoDB: S3 error: {a}, DynamoDB error: {b}")),
            (a, b) => a.and(b),
        }
    }

    fn list(&self) -> Res<Option<Vec<String>>> {
        let prefix = if self.prefix.is_empty() { String::new() } else { format!("{}/", self.prefix) };
        let (mut out, mut next) = (Vec::new(), None::<String>);
        loop {
            let mut q = vec![("list-type", "2".to_string()), ("max-keys", "1000".into()), ("prefix", prefix.clone())];
            q.extend(next.take().map(|n| ("continuation-token", n)));
            let q = q.iter().map(|(k, v)| format!("{k}={}", escape(v, false))).collect::<Vec<_>>().join("&");
            let r = self.acct.call("s3", "GET", &format!("{}/?{q}", self.base), &Vec::new(), None)?;
            if !r.ok() {
                if self.prefix == "env:" && tag(&r.text(), "Code").as_deref() == Some("AccessDenied") {
                    return Ok(Some(Vec::new()));
                }
                return Err(self.fail(&r, &format!("Unable to list objects in S3 bucket {} with prefix {}", go_quote(&self.bucket), go_quote(&prefix))));
            }
            let t = r.text();
            for k in tags(&t, "Key") {
                let ws = k.strip_prefix(&prefix).and_then(|k| k.split_once('/')).filter(|(_, rest)| *rest == self.key);
                out.extend(ws.map(|(w, _)| w.to_string()));
            }
            match tag(&t, "NextContinuationToken") {
                Some(n) if !n.is_empty() => next = Some(n),
                _ => return Ok(Some(out)),
            }
        }
    }

    fn delete(&self, ws: &str) -> Res<()> {
        self.remove(&self.path(ws))?;
        if self.table.is_some() {
            let row = self.row(&format!("{}-md5", self.lock_id(ws)), vec![]);
            let _ = self.table("DeleteItem", vec![("Key", row)]);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The "GET Object" example from the Amazon S3 API reference.
    #[test]
    fn signs_like_the_documentation() {
        let creds = Creds { key: "AKIAIOSFODNN7EXAMPLE".into(), secret: "wJalrXUtnFEMI/K7MDENG/bPxRfiCYEXAMPLEKEY".into(), token: None, expires: None };
        let now = crate::funcs::parse_time("2013-05-24T00:00:00Z").unwrap().unix;
        let s = Signer { creds: &creds, region: "us-east-1", service: "s3", now };
        let h = s.sign("GET", "https://examplebucket.s3.amazonaws.com/test.txt", &web::headers(&[("Range", "bytes=0-9")]), b"");
        let auth = &h.last().unwrap().1;
        assert!(auth.ends_with("Signature=f0e8bdb87c964420e857bd35b5d6ed310bd44f0170aba48dd91039c6036bdb41"), "{auth}");
        let h = s.sign("GET", "https://examplebucket.s3.amazonaws.com/?prefix=J&max-keys=2", &Vec::new(), b"");
        assert!(h.last().unwrap().1.ends_with("Signature=34b48302e7b5fa45bde8084f4b7868a86f0a534bc59db6670ed5711ef69dc6f7"));
    }

    #[test]
    fn reads_quoted_profiles() {
        let mut p = Profiles::new();
        read_ini("[profile \"my team\"]\nregion = eu-west-1 # near\ns3 =\n  region = nested\n[default]\naws_access_key_id=A\n[sso-session corp]\nsso_region=x", &mut p);
        assert_eq!(p["my team"]["region"], "eu-west-1");
        assert_eq!(p["default"]["aws_access_key_id"], "A");
        assert_eq!(p["sso-session corp"]["sso_region"], "x");
    }
}
