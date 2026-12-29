//! The `cos` backend for Tencent Cloud Object Storage.

use super::web::{self, escape, headers, hex, hmac1, hmac256, sha1, sha256, tags, Client, Headers, Reply};
use super::{env, expand, home, locked, obj, Conf, LockInfo, Remote, Res};
use crate::json::Json;

#[derive(Clone, Default)]
struct Creds {
    id: String,
    key: String,
    token: Option<String>,
}

pub struct Cos {
    client: Client,
    creds: Creds,
    base: String,
    bucket: String,
    region: String,
    domain: String,
    prefix: String,
    key: String,
    encrypt: bool,
    acl: String,
}

/// Values the Tencent CLI has stored for a profile.
fn profile(c: &Conf) -> Vec<(String, String)> {
    let name = c.env("profile", &["TENCENTCLOUD_PROFILE"]).unwrap_or("default".into());
    let dir = c.env("shared_credentials_dir", &["TENCENTCLOUD_SHARED_CREDENTIALS_DIR"]).map_or(home().join(".tccli"), |d| expand(&d));
    let j = std::fs::read_to_string(dir.join(format!("{name}.credential"))).ok().and_then(|t| Json::parse(&t).ok()).unwrap_or(Json::Null);
    j.as_obj().iter().filter_map(|(k, v)| Some((k.clone(), v.as_str()?.trim().to_string()))).filter(|(_, v)| !v.is_empty()).collect()
}

/// Calls one of the management APIs, which use their own kind of signature.
fn api(client: &Client, creds: &Creds, domain: &str, region: &str, service: &str, action: &str, body: &Json) -> Res<Json> {
    let host = format!("{service}.{domain}");
    let body = body.compact();
    let r = client.send_signed("POST", &format!("https://{host}/"), Some(body.as_bytes()), &|| {
        let now = crate::funcs::now();
        let day = crate::funcs::rfc3339(now)[..10].to_string();
        let request = format!("POST\n/\n\ncontent-type:application/json\nhost:{host}\n\ncontent-type;host\n{}", hex(sha256(body.as_bytes())));
        let scope = format!("{day}/{service}/tc3_request");
        let text = format!("TC3-HMAC-SHA256\n{now}\n{scope}\n{}", hex(sha256(request.as_bytes())));
        let k = [&*day, service, "tc3_request"].iter().fold(format!("TC3{}", creds.key).into_bytes(), |k, p| hmac256(&k, p.as_bytes()));
        let auth = format!("TC3-HMAC-SHA256 Credential={}/{scope}, SignedHeaders=content-type;host, Signature={}", creds.id, hex(hmac256(&k, text.as_bytes())));
        let mut h = headers(&[("Authorization", &auth), ("Content-Type", "application/json"), ("X-TC-Action", action), ("X-TC-Version", "2018-08-13"), ("X-TC-Timestamp", &now.to_string()), ("X-TC-Region", region), ("X-TC-Language", "en-US")]);
        h.extend(creds.token.clone().map(|t| ("X-TC-Token".into(), t)));
        Ok(h)
    })?;
    let j = r.check(&format!("Tencent Cloud {action}"))?.json()?;
    let j = j.get("Response").cloned().unwrap_or(Json::Null);
    match j.get("Error") {
        Some(e) => {
            let g = |k: &str| e.get(k).and_then(Json::as_str).unwrap_or("");
            Err(format!("{}: {}", g("Code"), g("Message")))
        }
        None => Ok(j),
    }
}

/// Joins path elements like Go's `path.Join`, for the simple cases used here.
pub fn join(parts: &[&str]) -> String {
    let all = parts.iter().filter(|p| !p.is_empty()).copied().collect::<Vec<_>>().join("/");
    let clean: Vec<&str> = all.split('/').filter(|p| !p.is_empty() && *p != ".").collect();
    clean.join("/")
}

impl Cos {
    pub fn new(c: &Conf) -> Res<Cos> {
        c.only(&["secret_id", "secret_key", "security_token", "region", "bucket", "endpoint", "domain", "prefix", "key", "encrypt", "acl", "accelerate", "assume_role", "shared_credentials_dir", "profile", "cam_role_name"])?;
        let (region, bucket) = (c.need("region", &["TENCENTCLOUD_REGION"])?, c.need("bucket", &[])?);
        let key = c.str("key").unwrap_or("terraform.tfstate".into());
        if key.starts_with('/') || key.ends_with('/') {
            return Err("key can not start and end with '/'".into());
        }
        let acl = c.str("acl").unwrap_or("private".into());
        if !matches!(&*acl, "private" | "public-read") {
            return Err(format!("acl value invalid, expected private or public-read, got {acl}"));
        }
        let base = match c.env("endpoint", &["TENCENTCLOUD_ENDPOINT"]) {
            Some(e) => {
                let (scheme, host) = e.split_once("://").filter(|(s, h)| matches!(*s, "http" | "https") && h.starts_with("cos-internal.") && h.ends_with(".tencentcos.cn")).ok_or_else(|| format!("Invalid URL: {e} must be: http(s)://cos-internal.{{Region}}.tencentcos.cn"))?;
                format!("{scheme}://{bucket}.{host}")
            }
            None if c.on("accelerate", &[])? => format!("https://{bucket}.cos.accelerate.myqcloud.com"),
            None => format!("https://{bucket}.cos.{region}.myqcloud.com"),
        };
        let client = Client::plain();
        let domain = c.env("domain", &["TENCENTCLOUD_DOMAIN"]).unwrap_or("tencentcloudapi.com".into());
        let mut creds = Creds { id: c.env("secret_id", &["TENCENTCLOUD_SECRET_ID"]).unwrap_or_default(), key: c.env("secret_key", &["TENCENTCLOUD_SECRET_KEY"]).unwrap_or_default(), token: c.env("security_token", &["TENCENTCLOUD_SECURITY_TOKEN"]) };
        let mut role = (None, None);
        if creds.id.is_empty() && creds.key.is_empty() && creds.token.is_none() {
            let p = profile(c);
            let g = |k: &str| p.iter().find(|(n, _)| n == k).map(|(_, v)| v.clone());
            creds = Creds { id: g("secretId").unwrap_or_default(), key: g("secretKey").unwrap_or_default(), token: g("token") };
            role = (g("role-arn"), g("role-session-name"));
        }
        if let Some(r) = c.env("cam_role_name", &["TENCENTCLOUD_CAM_ROLE_NAME"]) {
            let j = Client::quick().send("GET", &format!("http://metadata.tencentyun.com/latest/meta-data/cam/security-credentials/{}", escape(&r, false)), &Vec::new(), None)?.check("reading CAM role credentials")?.json()?;
            let g = |k: &str| j.get(k).and_then(Json::as_str).map(String::from).ok_or_else(|| format!("the CAM role credentials have no {k}"));
            creds = Creds { id: g("TmpSecretId")?, key: g("TmpSecretKey")?, token: Some(g("Token")?) };
        }
        let from_env = (env("TENCENTCLOUD_ASSUME_ROLE_ARN"), env("TENCENTCLOUD_ASSUME_ROLE_SESSION_NAME"));
        let a = c.sub("assume_role");
        let from = |k: &str| a.as_ref().and_then(|a| a.str(k));
        let seconds = match &a {
            Some(a) => a.int("session_duration", &["TENCENTCLOUD_ASSUME_ROLE_SESSION_DURATION"])?,
            None => env("TENCENTCLOUD_ASSUME_ROLE_SESSION_DURATION").map(|d| d.parse().map_err(|_| "TENCENTCLOUD_ASSUME_ROLE_SESSION_DURATION must be a whole number")).transpose()?,
        };
        let arn = from("role_arn").or(from_env.0).or(role.0);
        let name = from("session_name").or(from_env.1).or(role.1);
        if let (Some(arn), Some(name)) = (arn, name) {
            let mut q = vec![("RoleArn", Json::str(arn)), ("RoleSessionName", Json::str(name)), ("DurationSeconds", Json::int(seconds.unwrap_or(7200)))];
            q.extend(from("policy").map(|p| ("Policy", Json::str(escape(&p, false)))));
            q.extend(from("external_id").or(env("TENCENTCLOUD_ASSUME_ROLE_EXTERNAL_ID")).map(|p| ("ExternalId", Json::str(p))));
            let j = api(&client, &creds, &domain, &region, "sts", "AssumeRole", &obj(q)).map_err(|e| format!("cannot assume the role: {e}"))?;
            let g = |k: &str| j.get("Credentials").and_then(|c| c.get(k)).and_then(Json::as_str).map(String::from).ok_or_else(|| format!("the assumed role has no {k}"));
            creds = Creds { id: g("TmpSecretId")?, key: g("TmpSecretKey")?, token: Some(g("Token")?) };
        }
        if creds.id.is_empty() || creds.key.is_empty() {
            return Err("no Tencent Cloud credentials were found: set secret_id and secret_key, or TENCENTCLOUD_SECRET_ID and TENCENTCLOUD_SECRET_KEY".into());
        }
        Ok(Cos { client, creds, base, bucket, region, domain, prefix: c.str("prefix").unwrap_or_default(), key, encrypt: c.flag("encrypt", &[])?.unwrap_or(true), acl })
    }

    fn path(&self, ws: &str) -> String {
        if ws == "default" { join(&[&self.prefix, &self.key]) } else { join(&[&self.prefix, ws, &self.key]) }
    }

    fn call(&self, method: &str, path: &str, query: &[(&str, &str)], extra: &Headers, body: Option<&[u8]>) -> Res<Reply> {
        let q = query.iter().map(|(k, v)| format!("{k}={}", escape(v, false))).collect::<Vec<_>>().join("&");
        let url = format!("{}/{}{}{q}", self.base, escape(path, true), if q.is_empty() { "" } else { "?" });
        self.client.send_signed(method, &url, body, &|| {
            let mut h = extra.clone();
            h.extend(self.creds.token.clone().map(|t| ("x-cos-security-token".into(), t)));
            h.push(("Authorization".into(), sign(&self.creds, method, path, query, web::host_of(&self.base), crate::funcs::now())));
            Ok(h)
        })
    }

    fn read(&self, path: &str) -> Res<Option<(Vec<u8>, String)>> {
        let r = self.call("GET", path, &[], &Vec::new(), None)?;
        if r.status == 404 && !r.text().contains("NoSuchBucket") {
            return Ok(None);
        }
        let r = r.check(&format!("failed to open file at {path}"))?;
        let have = hex(web::md5(&r.body));
        match r.header("x-cos-meta-md5") {
            Some(m) if m == have => Ok(Some((r.body, have))),
            m => Err(format!("failed to open file at {path}: checksum mismatch, {have} != {}", m.unwrap_or("(none)"))),
        }
    }

    fn write(&self, path: &str, data: &[u8]) -> Res<()> {
        let mut h = headers(&[("x-cos-meta-md5", &hex(web::md5(data))), ("x-cos-acl", &self.acl)]);
        if self.encrypt {
            h.push(("x-cos-server-side-encryption".into(), "AES256".into()));
        }
        self.call("PUT", path, &[], &h, Some(data))?.check(&format!("failed to save file to {path}")).map(drop)
    }

    fn remove(&self, path: &str) -> Res<()> {
        let r = self.call("DELETE", path, &[], &Vec::new(), None)?;
        if r.status == 404 { Ok(()) } else { r.check(&format!("failed to delete file {path}")).map(drop) }
    }

    /// Creating a tag fails if it exists, which makes it usable as a mutex
    /// around the lock file.
    fn mutex(&self, action: &str, file: &str) -> Res<()> {
        let v = hex(web::md5(format!("{}:{file}", self.bucket).as_bytes()));
        let body = obj(vec![("TagKey", Json::str("tencentcloud-terraform-lock")), ("TagValue", Json::str(v))]);
        match api(&self.client, &self.creds, &self.domain, &self.region, "tag", action, &body) {
            Err(e) if action == "DeleteTag" && e.contains("ResourceNotFound.TagNonExist") => Ok(()),
            r => r.map(drop).map_err(|e| format!("failed to {} the lock tag: {e}", if action == "DeleteTag" { "delete" } else { "create" })),
        }
    }

    fn held(&self, file: &str, why: String) -> String {
        match self.read(file) {
            Ok(Some((d, id))) => locked(why, Some(&String::from_utf8_lossy(&d)), Some(&id)),
            _ => locked(why, None, None),
        }
    }
}

fn sign(c: &Creds, method: &str, path: &str, query: &[(&str, &str)], host: &str, now: i64) -> String {
    let time = format!("{};{}", now - 60, now + 3600);
    let key = hex(hmac1(c.key.as_bytes(), time.as_bytes()));
    let mut q: Vec<(String, String)> = query.iter().map(|(k, v)| (escape(k, false).to_lowercase(), escape(v, false))).collect();
    q.sort();
    let names = q.iter().map(|(k, _)| &**k).collect::<Vec<_>>().join(";");
    let params = q.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join("&");
    let request = format!("{}\n/{path}\n{params}\nhost={}\n", method.to_lowercase(), escape(host, false));
    let sig = hex(hmac1(key.as_bytes(), format!("sha1\n{time}\n{}\n", hex(sha1(request.as_bytes()))).as_bytes()));
    format!("q-sign-algorithm=sha1&q-ak={}&q-sign-time={time}&q-key-time={time}&q-header-list=host&q-url-param-list={names}&q-signature={sig}", c.id)
}

impl Remote for Cos {
    fn get(&self, ws: &str) -> Res<Option<Vec<u8>>> {
        Ok(self.read(&self.path(ws))?.map(|r| r.0))
    }

    fn put(&self, ws: &str, data: &[u8], _: Option<&str>) -> Res<()> {
        self.write(&self.path(ws), data)
    }

    fn lock(&self, ws: &str, info: &LockInfo) -> Res<Option<String>> {
        let f = format!("{}.tflock", self.path(ws));
        self.mutex("CreateTag", &f).map_err(|e| self.held(&f, e))?;
        let text = info.text(&f);
        let r = self.read(&f).and_then(|r| match r {
            Some((d, id)) => Err(locked(format!("lock file {f} exists"), Some(&String::from_utf8_lossy(&d)), Some(&id))),
            None => self.write(&f, text.as_bytes()),
        });
        let freed = self.mutex("DeleteTag", &f);
        r?;
        freed?;
        // The ID other versions expect is the checksum of the lock file.
        Ok(Some(hex(web::md5(text.as_bytes()))))
    }

    fn unlock(&self, ws: &str, id: &str) -> Res<()> {
        let f = format!("{}.tflock", self.path(ws));
        match self.read(&f)? {
            None => Err(format!("lock file {f} not exists")),
            Some((d, have)) if have != id => Err(locked(format!("lock id mismatch, {have} != {id}"), Some(&String::from_utf8_lossy(&d)), Some(&have))),
            Some(_) => self.remove(&f).and_then(|()| self.mutex("DeleteTag", &f)),
        }
    }

    fn list(&self) -> Res<Option<Vec<String>>> {
        let prefix = if join(&[&self.prefix]).is_empty() { String::new() } else { format!("{}/", join(&[&self.prefix])) };
        let (mut out, mut marker) = (Vec::new(), String::new());
        loop {
            let t = self.call("GET", "", &[("marker", &marker), ("prefix", &prefix)], &Vec::new(), None)?.check(&format!("cannot list bucket {}", self.bucket))?.text();
            out.extend(tags(&t, "Key").iter().filter_map(|k| k.strip_prefix(&*prefix)?.strip_suffix(&*self.key)?.strip_suffix('/').map(String::from)).filter(|w| !w.contains('/')));
            match web::tag(&t, "NextMarker") {
                Some(m) if !m.is_empty() => marker = m,
                _ => return Ok(Some(out)),
            }
        }
    }

    fn delete(&self, ws: &str) -> Res<()> {
        self.remove(&self.path(ws))
    }
}
