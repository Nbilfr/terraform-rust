//! The `azurerm` backend: one blob per workspace, locked with a lease.

use super::web::{self, b64, escape, headers, hmac256, tags, unb64, Client, Headers, Options, Reply};
use super::{env, expand, locked, obj, same_lock, Conf, LockInfo, Remote, Res};
use crate::json::Json;
use std::sync::Mutex;

const LOCK_META: &str = "x-ms-meta-terraformlockid";

/// Addresses of one Azure cloud.
struct Cloud {
    login: String,
    manager: String,
    suffix: String,
}

enum Auth {
    Key(Vec<u8>),
    Sas(String),
    Aad,
}

/// Everything that can prove who we are to Azure Active Directory.
struct Identity {
    tenant: String,
    client: String,
    secret: Option<String>,
    cert: Option<(Vec<u8>, String)>,
    oidc: bool,
    assertion: Option<String>,
    request: Option<(String, String)>,
    pipeline: Option<String>,
    msi: bool,
    msi_url: Option<String>,
    cli: bool,
}

pub struct Azure {
    http: Client,
    cloud: Cloud,
    who: Identity,
    account: String,
    container: String,
    key: String,
    base: String,
    auth: Auth,
    snapshot: bool,
    token: Mutex<Option<(String, i64)>>,
}

const SETTINGS: &[&str] = &[
    "subscription_id", "resource_group_name", "storage_account_name", "container_name", "key", "lookup_blob_endpoint", "snapshot", "environment", "metadata_host", "access_key", "sas_token",
    "tenant_id", "client_id", "client_id_file_path", "endpoint", "client_certificate", "client_certificate_path", "client_certificate_password", "client_secret", "client_secret_file_path",
    "use_oidc", "ado_pipeline_service_connection_id", "oidc_request_token", "oidc_request_url", "oidc_token", "oidc_token_file_path", "use_msi", "msi_endpoint", "use_cli",
    "use_aks_workload_identity", "use_azuread_auth",
];

fn cloud(name: &str) -> Res<Cloud> {
    let c = |l: &str, m: &str, s: &str| Ok(Cloud { login: format!("https://{l}"), manager: format!("https://{m}"), suffix: s.into() });
    match &*name.to_ascii_lowercase() {
        "public" | "azurepubliccloud" | "azurecloud" => c("login.microsoftonline.com", "management.azure.com", "core.windows.net"),
        "usgovernment" | "azureusgovernmentcloud" | "azureusgovernment" | "usgovernmentl4" => c("login.microsoftonline.us", "management.usgovcloudapi.net", "core.usgovcloudapi.net"),
        "usgovernmentl5" | "dod" => c("login.microsoftonline.us", "management.usgovcloudapi.net", "core.usgovcloudapi.net"),
        "china" | "azurechinacloud" => c("login.chinacloudapi.cn", "management.chinacloudapi.cn", "core.chinacloudapi.cn"),
        n => Err(format!("no environment was found with the name {n:?}; use public, usgovernment or china")),
    }
}

/// Clouds other than the well-known ones describe themselves.
fn discover(http: &Client, host: &str) -> Res<Cloud> {
    let j = http.send("GET", &format!("https://{host}/metadata/endpoints?api-version=2022-09-01"), &Vec::new(), None)?.check("reading the Azure metadata service failed")?.json()?;
    let at = |p: &[&str]| p.iter().try_fold(&j, |j, k| j.get(k)).and_then(Json::as_str).map(|s| s.trim_end_matches('/').to_string()).ok_or_else(|| format!("the Azure metadata service returned no {}", p.join(".")));
    Ok(Cloud { login: at(&["authentication", "loginEndpoint"])?, manager: at(&["resourceManager"])?, suffix: at(&["suffixes", "storage"])? })
}

impl Azure {
    pub fn new(c: &Conf) -> Res<Azure> {
        c.only(SETTINGS)?;
        let http = Client::new(Options::default())?;
        let (account, container, key) = (c.need("storage_account_name", &[])?, c.need("container_name", &[])?, c.need("key", &[])?);
        let cloud = match c.env("metadata_host", &["ARM_METADATA_HOSTNAME", "ARM_METADATA_HOST"]) {
            Some(h) => discover(&http, &h)?,
            None => cloud(&c.env("environment", &["ARM_ENVIRONMENT"]).unwrap_or("public".into()))?,
        };
        let aks = c.on("use_aks_workload_identity", &["ARM_USE_AKS_WORKLOAD_IDENTITY"])?;
        // A value may be given directly, in a file, or both if they agree.
        let or_file = |k: &str, v: &[&str], fk: &str, fv: &[&str]| -> Res<Option<String>> {
            let direct = c.env(k, v);
            let Some(f) = c.env(fk, fv) else { return Ok(direct) };
            let t = std::fs::read_to_string(expand(&f)).map_err(|e| format!("reading {fk} {f}: {e}"))?.trim().to_string();
            match direct {
                Some(d) if d != t => Err(format!("mismatch between supplied {k} and the contents of {fk}; please either remove one or ensure they match")),
                _ => Ok(Some(t)),
            }
        };
        let mut client = or_file("client_id", &["ARM_CLIENT_ID"], "client_id_file_path", &["ARM_CLIENT_ID_FILE_PATH"])?;
        let mut tenant = c.env("tenant_id", &["ARM_TENANT_ID"]);
        let mut assertion = or_file("oidc_token", &["ARM_OIDC_TOKEN"], "oidc_token_file_path", &["ARM_OIDC_TOKEN_FILE_PATH"])?;
        if aks {
            client = client.or(env("AZURE_CLIENT_ID"));
            tenant = tenant.or(env("AZURE_TENANT_ID"));
            if let (None, Some(f)) = (&assertion, env("AZURE_FEDERATED_TOKEN_FILE")) {
                assertion = Some(std::fs::read_to_string(&f).map_err(|e| format!("reading {f}: {e}"))?.trim().into());
            }
        }
        let cert = match (c.env("client_certificate", &["ARM_CLIENT_CERTIFICATE"]), c.env("client_certificate_path", &["ARM_CLIENT_CERTIFICATE_PATH"])) {
            (Some(b), _) => Some(unb64(&b).map_err(|e| format!("client_certificate: {e}"))?),
            (_, Some(p)) => Some(std::fs::read(expand(&p)).map_err(|e| format!("reading client_certificate_path {p}: {e}"))?),
            _ => None,
        };
        let who = Identity {
            tenant: tenant.unwrap_or_default(),
            client: client.unwrap_or_default(),
            secret: or_file("client_secret", &["ARM_CLIENT_SECRET"], "client_secret_file_path", &["ARM_CLIENT_SECRET_FILE_PATH"])?,
            cert: cert.map(|d| (d, c.env("client_certificate_password", &["ARM_CLIENT_CERTIFICATE_PASSWORD"]).unwrap_or_default())),
            oidc: aks || c.on("use_oidc", &["ARM_USE_OIDC"])?,
            assertion,
            request: c.env("oidc_request_url", &["ARM_OIDC_REQUEST_URL", "ACTIONS_ID_TOKEN_REQUEST_URL", "SYSTEM_OIDCREQUESTURI"]).zip(c.env("oidc_request_token", &["ARM_OIDC_REQUEST_TOKEN", "ACTIONS_ID_TOKEN_REQUEST_TOKEN", "SYSTEM_ACCESSTOKEN"])),
            pipeline: c.env("ado_pipeline_service_connection_id", &["ARM_ADO_PIPELINE_SERVICE_CONNECTION_ID", "ARM_OIDC_AZURE_SERVICE_CONNECTION_ID"]),
            msi: c.on("use_msi", &["ARM_USE_MSI"])?,
            msi_url: c.env("msi_endpoint", &["ARM_MSI_ENDPOINT"]).or(c.str("endpoint")),
            cli: c.flag("use_cli", &["ARM_USE_CLI"])?.unwrap_or(true),
        };
        let mut auth = match (c.env("access_key", &["ARM_ACCESS_KEY"]), c.env("sas_token", &["ARM_SAS_TOKEN"])) {
            (_, Some(s)) => Some(Auth::Sas(s.trim_start_matches('?').into())),
            (Some(k), _) => Some(Auth::Key(unb64(&k).map_err(|e| format!("access_key: {e}"))?)),
            _ if c.on("use_azuread_auth", &["ARM_USE_AZUREAD"])? => Some(Auth::Aad),
            _ => None,
        };
        let lookup = c.on("lookup_blob_endpoint", &["ARM_USE_DNS_ZONE_ENDPOINT"])?;
        let group = c.str("resource_group_name");
        let mut base = format!("https://{account}.blob.{}", cloud.suffix);
        if auth.is_none() || lookup {
            let Some(group) = group else {
                return Err(if auth.is_none() { "One of `access_key`, `sas_token`, `use_azuread_auth` and `resource_group_name` must be specified" } else { "`resource_group_name` is required when `lookup_blob_endpoint` is set" }.into());
            };
            let (token, _) = who.token(&http, &cloud, &cloud.manager)?;
            let sub = match c.env("subscription_id", &["ARM_SUBSCRIPTION_ID"]) {
                Some(s) => s,
                None if who.uses_cli() => az(&["account", "show", "--query", "id", "--output", "tsv"])?,
                None => return Err("subscription id not specified".into()),
            };
            let id = format!("{}/subscriptions/{sub}/resourceGroups/{group}/providers/Microsoft.Storage/storageAccounts/{account}", cloud.manager);
            let h = headers(&[("Authorization", &format!("Bearer {token}"))]);
            if lookup {
                let j = http.send("GET", &format!("{id}?api-version=2023-01-01"), &h, None)?.check(&format!("retrieving storage account {account}"))?.json()?;
                let blob = j.get("properties").and_then(|p| p.get("primaryEndpoints")).and_then(|e| e.get("blob")).and_then(Json::as_str).ok_or("the storage account has no blob endpoint")?;
                base = blob.trim_end_matches('/').into();
            }
            if auth.is_none() {
                let j = http.send("POST", &format!("{id}/listKeys?api-version=2023-01-01"), &h, Some(b""))?.check(&format!("retrieving key for Storage Account {account:?}"))?.json()?;
                // Read-only keys cannot store state.
                let k = j.get("keys").map_or(&[][..], Json::as_arr).iter().find(|k| k.get("permissions").and_then(Json::as_str).is_some_and(|p| p.eq_ignore_ascii_case("full"))).and_then(|k| k.get("value")).and_then(Json::as_str).ok_or("the storage account has no access key with full permissions")?;
                auth = Some(Auth::Key(unb64(k)?));
            }
        }
        Ok(Azure { http, cloud, who, account, container, key, base, auth: auth.unwrap_or(Auth::Aad), snapshot: c.on("snapshot", &["ARM_SNAPSHOT"])?, token: Mutex::new(None) })
    }

    fn name(&self, ws: &str) -> String {
        if ws == "default" { self.key.clone() } else { format!("{}env:{ws}", self.key) }
    }

    /// Calls the blob service. `query` holds decoded parameters.
    fn call(&self, method: &str, blob: Option<&str>, query: &[(&str, &str)], extra: &[(&str, &str)], body: Option<&[u8]>) -> Res<Reply> {
        let path = format!("/{}{}", self.container, blob.map_or(String::new(), |b| format!("/{}", escape(b, true))));
        let mut url = format!("{}{path}", self.base);
        let mut q = query.iter().map(|(k, v)| format!("{k}={}", escape(v, false))).collect::<Vec<_>>();
        if let Auth::Sas(s) = &self.auth {
            q.push(s.clone());
        }
        if !q.is_empty() {
            url = format!("{url}?{}", q.join("&"));
        }
        let bearer = match &self.auth {
            Auth::Aad => {
                let mut t = crate::core::lock(&self.token);
                if t.as_ref().is_none_or(|t| t.1 < crate::funcs::now() + 120) {
                    *t = Some(self.who.token(&self.http, &self.cloud, "https://storage.azure.com")?);
                }
                t.as_ref().map(|t| t.0.clone())
            }
            _ => None,
        };
        // Writes always carry a length, even when there is nothing to send.
        let body = body.or(if method == "PUT" { Some(b"") } else { None });
        self.http.send_signed(method, &url, body, &|| {
            let mut h = headers(&[("x-ms-date", &web::http_date(crate::funcs::now())), ("x-ms-version", "2023-11-03")]);
            h.extend(headers(extra));
            match (&self.auth, &bearer) {
                (Auth::Key(k), _) => {
                    let sig = shared_key(k, &self.account, method, web::split_url(&self.base).1, &path, query, &h, body.map_or(0, <[u8]>::len));
                    h.push(("Authorization".into(), format!("SharedKey {}:{sig}", self.account)));
                }
                (_, Some(t)) => h.push(("Authorization".into(), format!("Bearer {t}"))),
                _ => {}
            }
            Ok(h)
        })
    }

    fn head(&self, blob: &str) -> Res<Option<Reply>> {
        let r = self.call("HEAD", Some(blob), &[], &[], None)?;
        if r.status == 404 { Ok(None) } else { r.check(&format!("reading properties of blob {blob}")).map(Some) }
    }

    fn holder(&self, blob: &str) -> Option<String> {
        let r = self.head(blob).ok()??;
        String::from_utf8(unb64(r.header(LOCK_META)?).ok()?).ok()
    }

    fn write(&self, blob: &str, data: &[u8], more: &[(&str, &str)]) -> Res<()> {
        let mut h = vec![("Content-Type", "application/json"), ("x-ms-blob-type", "BlockBlob")];
        h.extend(more);
        self.call("PUT", Some(blob), &[], &h, Some(data))?.check(&format!("writing blob {blob}")).map(drop)
    }

    fn lease(&self, blob: &str, action: &str, id: &str) -> Res<Reply> {
        let h: &[(&str, &str)] = match action {
            "acquire" => &[("x-ms-lease-action", action), ("x-ms-lease-duration", "-1"), ("x-ms-proposed-lease-id", id)],
            _ => &[("x-ms-lease-action", action), ("x-ms-lease-id", id)],
        };
        self.call("PUT", Some(blob), &[("comp", "lease")], h, None)
    }

    /// Replaces the metadata, keeping entries that belong to someone else.
    fn describe(&self, blob: &str, id: &str, info: Option<&str>) -> Res<()> {
        let r = self.head(blob)?.ok_or("the state blob has disappeared")?;
        let mut h: Vec<(&str, &str)> = r.headers().iter().filter(|(k, _)| k.to_ascii_lowercase().starts_with("x-ms-meta-") && !k.eq_ignore_ascii_case(LOCK_META)).map(|(k, v)| (&**k, &**v)).collect();
        h.push(("x-ms-lease-id", id));
        h.extend(info.map(|i| (LOCK_META, i)));
        self.call("PUT", Some(blob), &[("comp", "metadata")], &h, None)?.check("writing the lock metadata").map(drop)
    }
}

#[allow(clippy::too_many_arguments)]
fn shared_key(key: &[u8], account: &str, method: &str, prefix: &str, path: &str, query: &[(&str, &str)], h: &Headers, len: usize) -> String {
    let get = |n: &str| h.iter().find(|(k, _)| k.eq_ignore_ascii_case(n)).map_or("", |(_, v)| v);
    let mut ms: Vec<String> = h.iter().map(|(k, v)| (k.to_ascii_lowercase(), v)).filter(|(k, _)| k.starts_with("x-ms-")).map(|(k, v)| format!("{k}:{}\n", v.trim())).collect();
    ms.sort();
    let mut q: Vec<String> = query.iter().map(|(k, v)| format!("\n{}:{v}", k.to_ascii_lowercase())).collect();
    q.sort();
    let len = if len == 0 { String::new() } else { len.to_string() };
    let text = format!("{method}\n\n\n{len}\n\n{}\n\n\n{}\n{}\n\n\n{}/{account}{prefix}{path}{}", get("Content-Type"), get("If-Match"), get("If-None-Match"), ms.concat(), q.concat());
    b64(hmac256(key, text.as_bytes()))
}

fn az(args: &[&str]) -> Res<String> {
    web::run(if cfg!(windows) { "az.cmd" } else { "az" }, args, &[]).map_err(|e| format!("{e}\nInstall the Azure CLI and run \"az login\", or configure another way to authenticate."))
}

impl Identity {
    fn uses_cli(&self) -> bool {
        self.cli && !self.msi && self.secret.is_none() && self.cert.is_none() && !(self.oidc && (self.assertion.is_some() || self.request.is_some()))
    }

    /// An access token for a service, and when it expires.
    fn token(&self, http: &Client, cloud: &Cloud, resource: &str) -> Res<(String, i64)> {
        let now = crate::funcs::now();
        let login = format!("{}/{}/oauth2/v2.0/token", cloud.login, self.tenant);
        let scope = format!("{resource}/.default");
        let ready = || if self.tenant.is_empty() || self.client.is_empty() { Err("tenant_id and client_id must be set to authenticate as a service principal".to_string()) } else { Ok(()) };
        let grant = |how: &[(&str, &str)]| -> Res<(String, i64)> {
            ready()?;
            let mut f = vec![("grant_type", "client_credentials"), ("client_id", &*self.client), ("scope", &*scope)];
            f.extend(how);
            read_token(&http.form(&login, &Vec::new(), &f)?.check("authenticating with Azure Active Directory failed")?.json()?, now)
        };
        let assert = |jwt: &str| grant(&[("client_assertion_type", "urn:ietf:params:oauth:client-assertion-type:jwt-bearer"), ("client_assertion", jwt)]);
        if let Some((data, pass)) = &self.cert {
            let (key, cert) = open_p12(data, pass)?;
            let print = web::sha1(&cert);
            let head = obj(vec![("alg", Json::str("RS256")), ("typ", Json::str("JWT")), ("x5t", Json::str(url64(&print))), ("x5c", Json::Arr(vec![Json::str(b64(&cert))]))]);
            let claims = obj(vec![("aud", Json::str(&*login)), ("iss", Json::str(&*self.client)), ("sub", Json::str(&*self.client)), ("jti", Json::str(crate::funcs::uuid4()?)), ("nbf", Json::int(now - 60)), ("exp", Json::int(now + 600))]);
            return assert(&web::jwt(&key, &head, &claims)?);
        }
        if let Some(s) = &self.secret {
            return grant(&[("client_secret", s)]);
        }
        if self.oidc {
            if let Some(t) = &self.assertion {
                return assert(t);
            }
            if let Some((url, token)) = &self.request {
                let h = headers(&[("Authorization", &format!("Bearer {token}")), ("Accept", "application/json"), ("Content-Type", "application/json")]);
                let sep = if url.contains('?') { '&' } else { '?' };
                let aud = "audience=api%3A%2F%2FAzureADTokenExchange";
                let (r, field) = match &self.pipeline {
                    Some(p) => (http.send("POST", &format!("{url}{sep}api-version=7.1&serviceConnectionId={}&{aud}", escape(p, false)), &h, Some(b""))?, "oidcToken"),
                    None => (http.send("GET", &format!("{url}{sep}{aud}"), &h, None)?, "value"),
                };
                let j = r.check("requesting an OIDC token failed")?.json()?;
                return assert(j.get(field).and_then(Json::as_str).ok_or("the OIDC provider returned no token")?);
            }
        }
        if self.msi {
            let id = if self.client.is_empty() { String::new() } else { format!("&client_id={}", escape(&self.client, false)) };
            let res = escape(resource, false);
            let r = match (env("IDENTITY_ENDPOINT"), env("IDENTITY_HEADER")) {
                (Some(u), Some(secret)) if self.msi_url.is_none() => http.send("GET", &format!("{u}?api-version=2019-08-01&resource={res}{id}"), &headers(&[("X-IDENTITY-HEADER", &secret)]), None)?,
                _ => {
                    let u = self.msi_url.as_deref().unwrap_or("http://169.254.169.254/metadata/identity/oauth2/token");
                    http.send("GET", &format!("{u}?api-version=2018-02-01&resource={res}{id}"), &headers(&[("Metadata", "true")]), None)?
                }
            };
            return read_token(&r.check("requesting a managed identity token failed")?.json()?, now);
        }
        if self.cli {
            let mut a = vec!["account", "get-access-token", "--output", "json", "--resource", resource];
            if !self.tenant.is_empty() {
                a.extend(["--tenant", &self.tenant]);
            }
            let j = Json::parse(&az(&a)?)?;
            let t = j.get("accessToken").and_then(Json::as_str).ok_or("the Azure CLI returned no token")?;
            return Ok((t.into(), j.get("expires_on").and_then(Json::as_i64).unwrap_or(now + 300)));
        }
        Err("could not configure an authorizer for Azure: set client credentials, use_oidc, use_msi or use_cli".into())
    }
}

fn read_token(j: &Json, now: i64) -> Res<(String, i64)> {
    let t = j.get("access_token").and_then(Json::as_str).ok_or("no access token was returned")?;
    // Managed identities send numbers as text.
    let life = j.get("expires_in").and_then(|e| e.as_i64().or(e.as_str().and_then(|s| s.parse().ok()))).unwrap_or(300);
    Ok((t.into(), now + life))
}

fn url64(d: &[u8]) -> String {
    b64(d).replace('+', "-").replace('/', "_").trim_end_matches('=').into()
}

fn open_p12(data: &[u8], pass: &str) -> Res<(ring::signature::RsaKeyPair, Vec<u8>)> {
    let store = p12_keystore::KeyStore::from_pkcs12(data, pass).map_err(|e| format!("cannot read the client certificate: {e}"))?;
    let (_, chain) = store.private_key_chain().ok_or("the client certificate bundle has no private key")?;
    let cert = chain.chain().first().ok_or("the client certificate bundle has no certificate")?;
    let key = ring::signature::RsaKeyPair::from_pkcs8(chain.key()).map_err(|e| format!("the client certificate's key cannot be used: {e}"))?;
    Ok((key, cert.as_der().to_vec()))
}

impl Remote for Azure {
    fn get(&self, ws: &str) -> Res<Option<Vec<u8>>> {
        let r = self.call("GET", Some(&self.name(ws)), &[], &[], None)?;
        match r.status {
            404 if r.text().contains("ContainerNotFound") => Err(format!("the storage container {:?} does not exist", self.container)),
            404 => Ok(None),
            // Locking creates an empty blob, which is not a state yet.
            _ => Ok(Some(r.check("reading the state blob")?.body).filter(|b| !b.is_empty())),
        }
    }

    fn put(&self, ws: &str, data: &[u8], lock: Option<&str>) -> Res<()> {
        let n = self.name(ws);
        let old = self.head(&n)?;
        if self.snapshot && old.as_ref().is_some_and(|o| o.header("Content-Length").is_some_and(|l| l != "0")) {
            self.call("PUT", Some(&n), &[("comp", "snapshot")], &[], None)?.check("creating a snapshot of the state blob")?;
        }
        // Writing a blob drops its metadata, which says who holds the lock.
        let mut h: Vec<(&str, &str)> = old.iter().flat_map(|o| o.headers()).filter(|(k, _)| k.to_ascii_lowercase().starts_with("x-ms-meta-")).map(|(k, v)| (&**k, &**v)).collect();
        h.extend(lock.map(|l| ("x-ms-lease-id", l)));
        self.write(&n, data, &h)
    }

    fn lock(&self, ws: &str, info: &LockInfo) -> Res<Option<String>> {
        let n = self.name(ws);
        if self.head(&n)?.is_none() {
            match self.write(&n, b"", &[("If-None-Match", "*")]) {
                Err(e) if !e.contains("BlobAlreadyExists") && !e.contains("status 412") => return Err(e),
                _ => {}
            }
        }
        let r = self.lease(&n, "acquire", &info.id)?;
        if r.status == 409 {
            return Err(locked("state blob is already locked", self.holder(&n).as_deref(), None));
        }
        r.check("acquiring a lease on the state blob")?;
        if let Err(e) = self.describe(&n, &info.id, Some(&b64(info.text(&format!("{}/{n}", self.container))))) {
            let _ = self.lease(&n, "release", &info.id);
            return Err(e);
        }
        Ok(Some(info.id.clone()))
    }

    fn unlock(&self, ws: &str, id: &str) -> Res<()> {
        let n = self.name(ws);
        if let Some(h) = self.holder(&n) {
            same_lock(&h, id)?;
        }
        self.describe(&n, id, None)?;
        self.lease(&n, "release", id)?.check("releasing the lease on the state blob").map(drop)
    }

    fn list(&self) -> Res<Option<Vec<String>>> {
        let prefix = format!("{}env:", self.key);
        let (mut out, mut marker) = (Vec::new(), String::new());
        loop {
            let mut q = vec![("comp", "list"), ("prefix", &*prefix), ("restype", "container")];
            if !marker.is_empty() {
                q.push(("marker", &marker));
            }
            let t = self.call("GET", None, &q, &[], None)?.check("listing blobs")?.text();
            out.extend(tags(&t, "Name").iter().filter_map(|n| n.strip_prefix(&*prefix)).filter(|n| !n.contains('/')).map(String::from));
            match web::tag(&t, "NextMarker") {
                Some(m) if !m.is_empty() => marker = m,
                _ => return Ok(Some(out)),
            }
        }
    }

    fn delete(&self, ws: &str) -> Res<()> {
        let r = self.call("DELETE", Some(&self.name(ws)), &[], &[("x-ms-delete-snapshots", "include")], None)?;
        if r.status == 404 { Ok(()) } else { r.check("deleting the state blob").map(drop) }
    }
}
