//! The `gcs` backend, over the Cloud Storage JSON API.

use super::web::{self, escape, headers, Client, Headers, Reply};
use super::{env, expand, locked, obj, path_or_contents, Conf, LockInfo, Remote, Res};
use crate::json::Json;
use std::sync::Mutex;

const SCOPE: &str = "https://www.googleapis.com/auth/devstorage.read_write";
const CLOUD: &str = "https://www.googleapis.com/auth/cloud-platform";

pub struct Gcs {
    client: Client,
    bucket: String,
    prefix: String,
    base: String,
    customer_key: Option<Vec<u8>>,
    kms: Option<String>,
    fixed: Option<String>,
    creds: Option<Json>,
    impersonate: Option<String>,
    delegates: Vec<String>,
    token: Mutex<Option<(String, i64)>>,
}

impl Gcs {
    pub fn new(c: &Conf) -> Res<Gcs> {
        c.only(&["bucket", "prefix", "credentials", "access_token", "impersonate_service_account", "impersonate_service_account_delegates", "encryption_key", "kms_encryption_key", "storage_custom_endpoint"])?;
        let bucket = c.need("bucket", &[])?;
        let mut prefix = c.str("prefix").unwrap_or_default().trim_start_matches('/').to_string();
        if !prefix.is_empty() && !prefix.ends_with('/') {
            prefix.push('/');
        }
        let key = c.env("encryption_key", &["GOOGLE_ENCRYPTION_KEY"]);
        let kms = c.env("kms_encryption_key", &["GOOGLE_KMS_ENCRYPTION_KEY"]);
        if key.is_some() && kms.is_some() {
            return Err("can't set both encryption_key and kms_encryption_key".into());
        }
        let customer_key = key.map(|k| path_or_contents(&k).and_then(|k| web::unb64(&k)).map_err(|e| format!("Error decoding encryption key: {e}"))).transpose()?;
        let fixed = c.env("access_token", &["GOOGLE_OAUTH_ACCESS_TOKEN"]);
        let creds = match c.env("credentials", &["GOOGLE_BACKEND_CREDENTIALS", "GOOGLE_CREDENTIALS"]) {
            Some(v) if fixed.is_none() => Some(Json::parse(&path_or_contents(&v)?).map_err(|_| "the string provided in credentials is neither valid json nor a valid file path")?),
            _ if fixed.is_some() => None,
            _ => {
                let well_known = || {
                    let d = env("CLOUDSDK_CONFIG").map(Into::into).unwrap_or_else(|| if cfg!(windows) { expand(&format!("{}/gcloud", env("APPDATA").unwrap_or_default())) } else { expand("~/.config/gcloud") });
                    Some(d.join("application_default_credentials.json")).filter(|p| p.exists())
                };
                let file = env("GOOGLE_APPLICATION_CREDENTIALS").map(Into::into).or_else(well_known);
                file.map(|f| std::fs::read_to_string(&f).map_err(|e| e.to_string()).and_then(|t| Json::parse(&t)).map_err(|e| format!("cannot read credentials from {}: {e}", f.display()))).transpose()?
            }
        };
        let base = match c.env("storage_custom_endpoint", &["GOOGLE_BACKEND_STORAGE_CUSTOM_ENDPOINT", "GOOGLE_STORAGE_CUSTOM_ENDPOINT"]) {
            Some(e) => e.trim_end_matches('/').trim_end_matches("/storage/v1").trim_end_matches("/b").to_string(),
            None => "https://storage.googleapis.com".into(),
        };
        Ok(Gcs {
            client: Client::plain(), bucket, prefix, base, customer_key, kms, fixed, creds,
            impersonate: c.env("impersonate_service_account", &["GOOGLE_BACKEND_IMPERSONATE_SERVICE_ACCOUNT", "GOOGLE_IMPERSONATE_SERVICE_ACCOUNT"]),
            delegates: c.list("impersonate_service_account_delegates"),
            token: Mutex::new(None),
        })
    }

    // ---- Tokens ----

    fn token(&self) -> Res<String> {
        let mut t = crate::core::lock(&self.token);
        let now = crate::funcs::now();
        if let Some((t, _)) = t.as_ref().filter(|t| t.1 > now + 120) {
            return Ok(t.clone());
        }
        let mut got = match (&self.fixed, &self.creds) {
            (Some(f), _) => (f.clone(), i64::MAX),
            (_, Some(c)) => self.exchange(c)?,
            _ => self.metadata()?,
        };
        if let Some(who) = &self.impersonate {
            got = self.impersonated(&got.0, who, &self.delegates)?;
        }
        *t = Some(got.clone());
        Ok(got.0)
    }

    fn impersonated(&self, token: &str, who: &str, delegates: &[String]) -> Res<(String, i64)> {
        let url = if who.starts_with("https://") { who.to_string() } else { format!("https://iamcredentials.googleapis.com/v1/projects/-/serviceAccounts/{who}:generateAccessToken") };
        let list = delegates.iter().map(|d| Json::str(format!("projects/-/serviceAccounts/{d}"))).collect();
        let body = obj(vec![("scope", Json::Arr(vec![Json::str(SCOPE)])), ("delegates", Json::Arr(list)), ("lifetime", Json::str("3600s"))]).compact();
        let h = headers(&[("Authorization", &format!("Bearer {token}")), ("Content-Type", "application/json")]);
        let j = self.client.send("POST", &url, &h, Some(body.as_bytes()))?.check("impersonating the service account failed")?.json()?;
        let t = j.get("accessToken").and_then(Json::as_str).ok_or("no access token was returned for the service account")?;
        Ok((t.into(), crate::funcs::now() + 3500))
    }

    fn exchange(&self, c: &Json) -> Res<(String, i64)> {
        let g = |k: &str| c.get(k).and_then(Json::as_str).ok_or_else(|| format!("the Google credentials have no {k}"));
        let uri = c.get("token_uri").and_then(Json::as_str).unwrap_or("https://oauth2.googleapis.com/token");
        let reply = match g("type")? {
            "service_account" => {
                let now = crate::funcs::now();
                let head = obj(vec![("alg", Json::str("RS256")), ("typ", Json::str("JWT")), ("kid", Json::str(g("private_key_id").unwrap_or("")))]);
                let claims = obj(vec![("iss", Json::str(g("client_email")?)), ("scope", Json::str(SCOPE)), ("aud", Json::str(uri)), ("iat", Json::int(now)), ("exp", Json::int(now + 3600))]);
                let jwt = web::jwt(&web::rsa_key(g("private_key")?)?, &head, &claims)?;
                self.client.form(uri, &Vec::new(), &[("grant_type", "urn:ietf:params:oauth:grant-type:jwt-bearer"), ("assertion", &jwt)])?
            }
            "authorized_user" => self.client.form(uri, &Vec::new(), &[("grant_type", "refresh_token"), ("client_id", g("client_id")?), ("client_secret", g("client_secret")?), ("refresh_token", g("refresh_token")?)])?,
            "impersonated_service_account" => {
                let from = self.exchange(c.get("source_credentials").ok_or("the Google credentials have no source_credentials")?)?;
                let d: Vec<String> = c.get("delegates").map_or(Vec::new(), |d| d.as_arr().iter().filter_map(|d| d.as_str().map(String::from)).collect());
                return self.impersonated(&from.0, g("service_account_impersonation_url")?, &d);
            }
            "external_account" => {
                let subject = self.subject(c.get("credential_source").ok_or("the Google credentials have no credential_source")?)?;
                let j = self.client.form(g("token_url")?, &Vec::new(), &[
                    ("grant_type", "urn:ietf:params:oauth:grant-type:token-exchange"), ("audience", g("audience")?), ("scope", CLOUD),
                    ("requested_token_type", "urn:ietf:params:oauth:token-type:access_token"), ("subject_token", &subject), ("subject_token_type", g("subject_token_type")?),
                ])?.check("exchanging the workload identity token failed")?.json()?;
                let t = j.get("access_token").and_then(Json::as_str).ok_or("no access token was returned")?;
                return match c.get("service_account_impersonation_url").and_then(Json::as_str) {
                    Some(u) => self.impersonated(t, u, &[]),
                    None => Ok((t.into(), crate::funcs::now() + j.get("expires_in").and_then(Json::as_i64).unwrap_or(3600))),
                };
            }
            t => return Err(format!("Google credentials of type {t} are not supported")),
        };
        let j = reply.check("getting a Google access token failed")?.json()?;
        let t = j.get("access_token").and_then(Json::as_str).ok_or("no access token was returned")?;
        Ok((t.into(), crate::funcs::now() + j.get("expires_in").and_then(Json::as_i64).unwrap_or(3600)))
    }

    /// The outside token that workload identity federation trades in.
    fn subject(&self, s: &Json) -> Res<String> {
        let g = |k: &str| s.get(k).and_then(Json::as_str);
        let raw = if let Some(f) = g("file") {
            std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?
        } else if let Some(u) = g("url") {
            let h: Headers = s.get("headers").map_or(Vec::new(), |h| h.as_obj().iter().filter_map(|(k, v)| Some((k.clone(), v.as_str()?.to_string()))).collect());
            self.client.send("GET", u, &h, None)?.check("getting the workload identity token failed")?.text()
        } else {
            return Err("only file and url sources of workload identity tokens are supported".into());
        };
        match s.get("format").filter(|f| f.get("type").and_then(Json::as_str) == Some("json")).and_then(|f| f.get("subject_token_field_name")).and_then(Json::as_str) {
            Some(f) => Json::parse(&raw)?.get(f).and_then(Json::as_str).map(String::from).ok_or_else(|| format!("the workload identity response has no {f}")),
            None => Ok(raw.trim().into()),
        }
    }

    fn metadata(&self) -> Res<(String, i64)> {
        let host = env("GCE_METADATA_HOST").unwrap_or("169.254.169.254".into());
        let none = "could not find default credentials. Run \"gcloud auth application-default login\", or set the credentials argument or GOOGLE_APPLICATION_CREDENTIALS";
        let r = Client::quick().send("GET", &format!("http://{host}/computeMetadata/v1/instance/service-accounts/default/token"), &headers(&[("Metadata-Flavor", "Google")]), None).map_err(|_| none)?;
        let j = r.check(none)?.json()?;
        let t = j.get("access_token").and_then(Json::as_str).ok_or(none)?;
        Ok((t.into(), crate::funcs::now() + j.get("expires_in").and_then(Json::as_i64).unwrap_or(300)))
    }

    // ---- Objects ----

    fn call(&self, method: &str, url: &str, state: bool, body: Option<&[u8]>) -> Res<Reply> {
        let mut h = headers(&[("Authorization", &format!("Bearer {}", self.token()?))]);
        if body.is_some() {
            h.push(("Content-Type".into(), "application/json".into()));
        }
        if let (Some(k), true) = (&self.customer_key, state) {
            h.push(("x-goog-encryption-algorithm".into(), "AES256".into()));
            h.push(("x-goog-encryption-key".into(), web::b64(k)));
            h.push(("x-goog-encryption-key-sha256".into(), web::b64(web::sha256(k))));
        }
        self.client.send(method, url, &h, body)
    }

    fn url(&self, name: &str) -> String {
        format!("{}/storage/v1/b/{}/o/{}", self.base, escape(&self.bucket, false), escape(name, false))
    }

    /// Reads any object of the bucket, in its given generation if not empty.
    pub fn read(&self, name: &str, generation: &str) -> Res<Vec<u8>> {
        let g = if generation.is_empty() { String::new() } else { format!("&generation={generation}") };
        self.call("GET", &format!("{}?alt=media{g}", self.url(name)), false, None)?.check(&format!("reading {} failed", self.show(name))).map(|r| r.body)
    }

    /// Names of all objects that start with a prefix.
    pub fn names(&self, prefix: &str) -> Res<Vec<String>> {
        let (mut out, mut page) = (Vec::new(), String::new());
        loop {
            let u = format!("{}/storage/v1/b/{}/o?prefix={}&fields=items(name),nextPageToken{page}", self.base, escape(&self.bucket, false), escape(prefix, false));
            let j = self.call("GET", &u, false, None)?.check("querying Cloud Storage failed")?.json()?;
            out.extend(j.get("items").map_or(&[][..], Json::as_arr).iter().filter_map(|i| i.get("name")?.as_str().map(String::from)));
            match j.get("nextPageToken").and_then(Json::as_str) {
                Some(t) => page = format!("&pageToken={}", escape(t, false)),
                None => return Ok(out),
            }
        }
    }

    fn show(&self, name: &str) -> String {
        format!("gs://{}/{name}", self.bucket)
    }

    fn state(&self, ws: &str) -> String {
        format!("{}{ws}.tfstate", self.prefix)
    }

    fn lock_file(&self, ws: &str) -> String {
        format!("{}{ws}.tflock", self.prefix)
    }

    fn upload(&self, name: &str, data: &[u8], state: bool, more: &str) -> Res<Reply> {
        self.call("POST", &format!("{}/upload/storage/v1/b/{}/o?uploadType=media&name={}{more}", self.base, escape(&self.bucket, false), escape(name, false)), state, Some(data))
    }

    /// The lock file's contents and generation, which serves as the lock ID.
    fn holder(&self, ws: &str) -> Option<(String, String)> {
        let u = self.url(&self.lock_file(ws));
        let gen = self.call("GET", &u, false, None).ok().filter(Reply::ok)?.json().ok()?.get("generation")?.as_str()?.to_string();
        let text = self.call("GET", &format!("{u}?alt=media"), false, None).ok().filter(Reply::ok)?.text();
        Some((text, gen))
    }

    fn held(&self, ws: &str, why: String) -> String {
        match self.holder(ws) {
            Some((t, g)) => locked(why, Some(&t), Some(&g)),
            None => locked(why, None, None),
        }
    }
}

impl Remote for Gcs {
    fn get(&self, ws: &str) -> Res<Option<Vec<u8>>> {
        let n = self.state(ws);
        let r = self.call("GET", &format!("{}?alt=media", self.url(&n)), true, None)?;
        match r.status {
            404 if r.text().contains("bucket does not exist") => Err(format!("Failed to open state file at {}: the bucket does not exist", self.show(&n))),
            404 => Ok(None),
            _ => Ok(Some(r.check(&format!("Failed to open state file at {}", self.show(&n)))?.body)),
        }
    }

    fn put(&self, ws: &str, data: &[u8], _: Option<&str>) -> Res<()> {
        let n = self.state(ws);
        let kms = self.kms.as_ref().map_or(String::new(), |k| format!("&kmsKeyName={}", escape(k, false)));
        self.upload(&n, data, true, &kms)?.check(&format!("Failed to upload state to {}", self.show(&n))).map(drop)
    }

    fn lock(&self, ws: &str, info: &LockInfo) -> Res<Option<String>> {
        let n = self.lock_file(ws);
        let r = self.upload(&n, info.text(&self.show(&n)).as_bytes(), false, "&ifGenerationMatch=0")?;
        if r.status == 412 {
            // A retried request can run into the lock its first attempt made.
            if let Some((_, g)) = self.holder(ws).filter(|(t, _)| super::same_lock(t, &info.id).is_ok()) {
                return Ok(Some(g));
            }
            return Err(self.held(ws, format!("writing \"{}\" failed: the lock file already exists", self.show(&n))));
        }
        let j = r.check(&format!("writing \"{}\" failed", self.show(&n)))?.json()?;
        j.get("generation").and_then(Json::as_str).map(|g| Some(g.to_string())).ok_or("the lock file has no generation number".into())
    }

    fn unlock(&self, ws: &str, id: &str) -> Res<()> {
        if id.parse::<i64>().is_err() {
            return Err(format!("Lock ID should be numerical value, got '{id}'"));
        }
        let r = self.call("DELETE", &format!("{}?ifGenerationMatch={id}", self.url(&self.lock_file(ws))), false, None)?;
        if r.ok() { Ok(()) } else { Err(self.held(ws, r.explain("deleting the lock file failed"))) }
    }

    fn list(&self) -> Res<Option<Vec<String>>> {
        let (mut out, mut page) = (Vec::new(), String::new());
        loop {
            let u = format!("{}/storage/v1/b/{}/o?delimiter=%2F&prefix={}&fields=items(name),nextPageToken{page}", self.base, escape(&self.bucket, false), escape(&self.prefix, false));
            let j = self.call("GET", &u, false, None)?.check("querying Cloud Storage failed")?.json()?;
            for i in j.get("items").map_or(&[][..], Json::as_arr) {
                let n = i.get("name").and_then(Json::as_str).and_then(|n| n.strip_prefix(&*self.prefix)?.strip_suffix(".tfstate"));
                out.extend(n.map(String::from));
            }
            match j.get("nextPageToken").and_then(Json::as_str) {
                Some(t) => page = format!("&pageToken={}", escape(t, false)),
                None => return Ok(Some(out)),
            }
        }
    }

    fn delete(&self, ws: &str) -> Res<()> {
        let n = self.state(ws);
        self.call("DELETE", &self.url(&n), true, None)?.check(&format!("Failed to delete state file {}", self.show(&n))).map(drop)
    }
}
