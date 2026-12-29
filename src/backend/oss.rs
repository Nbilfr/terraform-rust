//! The `oss` backend for Alibaba Cloud, with locks kept in Tablestore.

use super::cos::join;
use super::web::{self, b64, escape, headers, hex, hmac1, tag, tags, Client, Reply};
use super::{env, expand, home, locked, same_lock, Conf, LockInfo, Remote, Res};
use crate::json::Json;
use crate::wire::{field, Msg};
use std::time::Duration;

#[derive(Clone, Default)]
struct Creds {
    id: String,
    secret: String,
    token: Option<String>,
}

struct Tables {
    endpoint: String,
    instance: String,
    table: String,
}

pub struct Oss {
    client: Client,
    creds: Creds,
    bucket: String,
    base: String,
    prefix: String,
    key: String,
    encrypt: bool,
    acl: Option<String>,
    locks: Option<Tables>,
}

const SETTINGS: &[&str] = &[
    "access_key", "secret_key", "security_token", "ecs_role_name", "region", "sts_endpoint", "tablestore_endpoint", "endpoint", "bucket", "prefix", "key", "tablestore_instance_name", "tablestore_table",
    "encrypt", "acl", "shared_credentials_file", "profile", "assume_role", "assume_role_role_arn", "assume_role_session_name", "assume_role_policy", "assume_role_session_expiration",
];

/// Signs a call to one of the RPC style services.
fn rpc(client: &Client, c: &Creds, url: &str, fields: &[(&str, &str)]) -> Res<Json> {
    let mut f: Vec<(String, String)> = fields.iter().map(|(k, v)| (k.to_string(), v.to_string())).collect();
    for (k, v) in [("Format", "JSON"), ("AccessKeyId", &c.id), ("SignatureMethod", "HMAC-SHA1"), ("SignatureVersion", "1.0"), ("SignatureNonce", &crate::funcs::uuid4()?), ("Timestamp", &crate::funcs::rfc3339(crate::funcs::now()))] {
        f.push((k.into(), v.into()));
    }
    f.extend(c.token.clone().map(|t| ("SecurityToken".into(), t)));
    f.sort();
    let q = web::form(&f.iter().map(|(k, v)| (&**k, &**v)).collect::<Vec<_>>());
    let sig = b64(hmac1(format!("{}&", c.secret).as_bytes(), format!("GET&%2F&{}", escape(&q, false)).as_bytes()));
    client.send("GET", &format!("{url}/?{q}&Signature={}", escape(&sig, false)), &Vec::new(), None)?.check("Alibaba Cloud")?.json()
}

impl Oss {
    pub fn new(c: &Conf) -> Res<Oss> {
        c.only(SETTINGS)?;
        let bucket = c.need("bucket", &[])?;
        let prefix = if c.has("prefix") { c.str("prefix").unwrap_or_default() } else { "env:".into() };
        if prefix.starts_with('/') || prefix.starts_with("./") {
            return Err("workspace_key_prefix must not start with '/' or './'".into());
        }
        let key = c.str("key").unwrap_or("terraform.tfstate".into());
        if key.starts_with('/') || key.ends_with('/') {
            return Err("key can not start and end with '/'".into());
        }
        // The Alibaba CLI's profile is only read when one is named.
        let profile = c.env("profile", &["ALICLOUD_PROFILE", "ALIBABA_CLOUD_PROFILE"]).and_then(|name| {
            let f = c.env("shared_credentials_file", &["ALICLOUD_SHARED_CREDENTIALS_FILE", "ALIBABA_CLOUD_CREDENTIALS_FILE"]).map_or(home().join(".aliyun/config.json"), |f| expand(&f));
            let j = Json::parse(&std::fs::read_to_string(f).ok()?).ok()?;
            j.get("profiles")?.as_arr().iter().find(|p| p.get("name").and_then(Json::as_str) == Some(&name)).cloned()
        }).unwrap_or(Json::Null);
        let p = |k: &str| profile.get(k).and_then(Json::as_str).filter(|v| !v.is_empty()).map(String::from);
        let mode = p("mode").unwrap_or_default();
        let only = |m: &str, k: &str| if mode == m { p(k) } else { None };
        let keys = |k: &str| if mode == "EcsRamRole" { None } else { p(k) };
        let mut creds = Creds {
            id: c.env("access_key", &["ALICLOUD_ACCESS_KEY", "ALIBABA_CLOUD_ACCESS_KEY_ID", "ALICLOUD_ACCESS_KEY_ID"]).or(keys("access_key_id")).unwrap_or_default(),
            secret: c.env("secret_key", &["ALICLOUD_SECRET_KEY", "ALIBABA_CLOUD_ACCESS_KEY_SECRET", "ALICLOUD_ACCESS_KEY_SECRET"]).or(keys("access_key_secret")).unwrap_or_default(),
            token: c.env("security_token", &["ALICLOUD_SECURITY_TOKEN", "ALIBABA_CLOUD_SECURITY_TOKEN"]).or(only("StsToken", "sts_token")),
        };
        let region = c.env("region", &["ALICLOUD_REGION", "ALIBABA_CLOUD_REGION", "ALICLOUD_DEFAULT_REGION"]).or(p("region_id")).ok_or("The oss backend requires the \"region\" argument.")?;
        let client = Client::plain();
        if creds.id.is_empty() {
            let role = c.env("ecs_role_name", &["ALICLOUD_ECS_ROLE_NAME", "ALIBABA_CLOUD_ECS_METADATA"]).or(only("EcsRamRole", "ram_role_name")).ok_or("no Alibaba Cloud credentials were found: set access_key and secret_key, name a profile, or set ecs_role_name")?;
            let j = Client::quick().send("GET", &format!("http://100.100.100.200/latest/meta-data/ram/security-credentials/{role}"), &Vec::new(), None).map_err(|e| format!("get Ecs sts token err : {e}"))?.check("reading the ECS role credentials")?.json()?;
            creds = read_creds(&j)?;
        }
        let old = c.sub("assume_role");
        let from = |k: &str, o: &str, vars: &[&str]| c.str(k).or_else(|| old.as_ref()?.str(o)).or_else(|| vars.iter().find_map(|v| env(v)));
        if let Some(arn) = from("assume_role_role_arn", "role_arn", &["ALICLOUD_ASSUME_ROLE_ARN", "ALIBABA_CLOUD_ROLE_ARN"]).or(only("RamRoleArn", "ram_role_arn")) {
            let name = from("assume_role_session_name", "session_name", &["ALICLOUD_ASSUME_ROLE_SESSION_NAME", "ALIBABA_CLOUD_ROLE_SESSION_NAME"]).or(only("RamRoleArn", "ram_session_name")).unwrap_or("terraform".into());
            let secs = from("assume_role_session_expiration", "session_expiration", &["ALICLOUD_ASSUME_ROLE_SESSION_EXPIRATION"]).or(profile.get("expired_seconds").and_then(Json::as_i64).filter(|s| *s > 0).map(|s| s.to_string())).unwrap_or("3600".into());
            let sts = c.env("sts_endpoint", &["ALICLOUD_STS_ENDPOINT", "ALIBABA_CLOUD_STS_ENDPOINT"]).unwrap_or(format!("sts.{region}.aliyuncs.com"));
            let mut f = vec![("Action", "AssumeRole"), ("Version", "2015-04-01"), ("RoleArn", &*arn), ("RoleSessionName", &*name), ("DurationSeconds", &*secs)];
            let policy = from("assume_role_policy", "policy", &[]);
            f.extend(policy.as_deref().map(|p| ("Policy", p)));
            let j = rpc(&client, &creds, &https(&sts), &f).map_err(|e| format!("cannot assume role {arn}: {e}"))?;
            creds = read_creds(j.get("Credentials").unwrap_or(&Json::Null))?;
        }
        let endpoint = https(&c.env("endpoint", &["ALICLOUD_OSS_ENDPOINT", "ALIBABA_CLOUD_OSS_ENDPOINT", "OSS_ENDPOINT"]).unwrap_or(format!("oss-{region}.aliyuncs.com")));
        let (scheme, host) = endpoint.split_once("://").unwrap_or(("https", &endpoint));
        let table = c.str("tablestore_table");
        let locks = match (table, c.env("tablestore_endpoint", &["ALICLOUD_TABLESTORE_ENDPOINT", "ALIBABA_CLOUD_TABLESTORE_ENDPOINT"])) {
            (None, _) => None,
            (Some(_), None) => return Err("tablestore_endpoint is required when tablestore_table is set".into()),
            (Some(table), Some(e)) => {
                let endpoint = https(&e);
                let instance = c.str("tablestore_instance_name").unwrap_or_else(|| web::host_of(&endpoint).split('.').next().unwrap_or("").into());
                Some(Tables { endpoint, instance, table })
            }
        };
        Ok(Oss {
            base: format!("{scheme}://{bucket}.{host}"),
            client, creds, bucket, prefix: join(&[&prefix]), key, encrypt: c.on("encrypt", &[])?, acl: c.str("acl"), locks,
        })
    }

    fn path(&self, ws: &str) -> String {
        if ws == "default" { join(&[&self.prefix, &self.key]) } else { join(&[&self.prefix, ws, &self.key]) }
    }

    fn call(&self, method: &str, path: &str, query: &str, more: &[(&str, &str)], body: Option<&[u8]>) -> Res<Reply> {
        let url = format!("{}/{}{}{query}", self.base, escape(path, true), if query.is_empty() { "" } else { "?" });
        self.client.send_signed(method, &url, body, &|| {
            let date = web::http_date(crate::funcs::now());
            let kind = if body.is_some() { "application/json" } else { "" };
            let mut h = headers(more);
            h.extend(self.creds.token.clone().map(|t| ("x-oss-security-token".into(), t)));
            h.sort();
            let own: String = h.iter().map(|(k, v)| format!("{k}:{v}\n")).collect();
            let sig = b64(hmac1(self.creds.secret.as_bytes(), format!("{method}\n\n{kind}\n{date}\n{own}/{}/{path}", self.bucket).as_bytes()));
            h.push(("Date".into(), date));
            h.push(("Authorization".into(), format!("OSS {}:{sig}", self.creds.id)));
            if body.is_some() {
                h.push(("Content-Type".into(), kind.into()));
            }
            Ok(h)
        })
    }

    fn row(&self, ws: &str) -> String {
        format!("{}/{}", self.bucket, self.path(ws))
    }
}

fn https(e: &str) -> String {
    if e.starts_with("http") { e.trim_end_matches('/').into() } else { format!("https://{}", e.trim_end_matches('/')) }
}

fn read_creds(j: &Json) -> Res<Creds> {
    let g = |k: &str| j.get(k).and_then(Json::as_str).map(String::from).ok_or_else(|| format!("the credentials have no {k}"));
    Ok(Creds { id: g("AccessKeyId")?, secret: g("AccessKeySecret")?, token: Some(g("SecurityToken")?) })
}

// ---- Tablestore ----

fn crc8(crc: u8, d: &[u8]) -> u8 {
    d.iter().fold(crc, |c, b| (0..8).fold(c ^ b, |x, _| if x & 0x80 != 0 { (x << 1) ^ 7 } else { x << 1 }))
}

/// Encodes a row in "plain buffer" form.
fn plain_row(key: &str, cells: &[(&str, &str)], delete: bool) -> Vec<u8> {
    let mut out = 0x75u32.to_le_bytes().to_vec();
    let mut sum = 0;
    let mut cell = |out: &mut Vec<u8>, name: &str, v: &str| {
        let len = (v.len() as u32).to_le_bytes();
        out.extend([3, 4]);
        out.extend((name.len() as u32).to_le_bytes());
        out.extend(name.as_bytes());
        // A value is its size, its type (text), and its contents.
        out.push(5);
        out.extend((v.len() as u32 + 5).to_le_bytes());
        out.push(3);
        out.extend(len);
        out.extend(v.as_bytes());
        let c = crc8(crc8(crc8(crc8(0, name.as_bytes()), &[3]), &len), v.as_bytes());
        out.extend([10, c]);
        sum = crc8(sum, &[c]);
    };
    out.push(1);
    cell(&mut out, "LockID", key);
    if !cells.is_empty() {
        out.push(2);
        cells.iter().for_each(|(n, v)| cell(&mut out, n, v));
    }
    if delete {
        out.push(8);
    }
    out.extend([9, crc8(sum, &[delete as u8])]);
    out
}

/// Finds a text column in an encoded row.
fn plain_cell(row: &[u8], want: &str) -> Option<String> {
    let mut at = 4;
    let int = |at: &mut usize| -> Option<usize> {
        let v = u32::from_le_bytes(row.get(*at..*at + 4)?.try_into().ok()?);
        *at += 4;
        Some(v as usize)
    };
    loop {
        match *row.get(at)? {
            1..=3 => at += 1,
            4 => {
                at += 1;
                let n = int(&mut at)?;
                let name = row.get(at..at.checked_add(n)?)?;
                at += n;
                if row.get(at) == Some(&5) {
                    at += 1;
                    let n = int(&mut at)?;
                    let v = row.get(at..at.checked_add(n)?)?;
                    if name == want.as_bytes() && v.first() == Some(&3) {
                        return String::from_utf8(v.get(5..)?.to_vec()).ok();
                    }
                    at += n;
                }
            }
            6 | 10 => at += 2,
            7 => at += 9,
            _ => return None,
        }
    }
}

const IGNORE: i64 = 0;
const MUST_NOT_EXIST: i64 = 2;

impl Oss {
    fn table(&self, t: &Tables, op: &str, body: &[u8]) -> Res<Vec<u8>> {
        let r = self.client.send_signed("POST", &format!("{}/{op}", t.endpoint), Some(body), &|| {
            // The service wants milliseconds in its dates.
            let date = crate::funcs::rfc3339(crate::funcs::now()).replace('Z', ".000Z");
            let mut h = headers(&[("x-ots-accesskeyid", &self.creds.id), ("x-ots-apiversion", "2015-12-31"), ("x-ots-contentmd5", &b64(web::md5(body))), ("x-ots-date", &date), ("x-ots-instancename", &t.instance)]);
            h.extend(self.creds.token.clone().map(|t| ("x-ots-ststoken".into(), t)));
            let own: String = h.iter().map(|(k, v)| format!("{k}:{v}\n")).collect();
            h.push(("x-ots-signature".into(), b64(hmac1(self.creds.secret.as_bytes(), format!("/{op}\nPOST\n\n{own}").as_bytes()))));
            Ok(h)
        })?;
        if r.ok() {
            return Ok(r.body);
        }
        let g = |n| field(&r.body, n).map_or("", |f| f.str()).to_string();
        Err(if g(1).is_empty() { r.explain("Tablestore") } else { format!("{}: {}", g(1), g(2)) })
    }

    fn change(&self, t: &Tables, op: &str, row: Vec<u8>, rule: i64) -> Res<()> {
        // The rule is a required field, so it is sent even when zero.
        let rule = [0x08, rule as u8];
        self.table(t, op, &Msg::new().str(1, &t.table).bytes(2, &row).msg(3, &rule).0).map(drop)
    }

    fn column(&self, t: &Tables, key: &str, name: &str) -> Res<Option<String>> {
        let b = self.table(t, "GetRow", &Msg::new().str(1, &t.table).bytes(2, &plain_row(key, &[], false)).str(3, "LockID").str(3, name).int(5, 1).0)?;
        Ok(field(&b, 2).and_then(|f| plain_cell(f.bytes(), name)))
    }
}

impl Remote for Oss {
    fn get(&self, ws: &str) -> Res<Option<Vec<u8>>> {
        let start = std::time::Instant::now();
        loop {
            let r = self.call("GET", &self.path(ws), "", &[], None)?;
            let data = match r.status {
                404 if tag(&r.text(), "Code").as_deref() != Some("NoSuchBucket") => None,
                _ => Some(r.check("reading the state from OSS")?.body).filter(|b| !b.is_empty()),
            };
            let want = match &self.locks {
                Some(t) => self.column(t, &format!("{}-md5", self.row(ws)), "Digest")?.filter(|d| d.len() == 32),
                None => None,
            };
            let have = data.as_ref().map_or(String::new(), |d| hex(web::md5(d)));
            match want {
                Some(w) if w != have => {
                    if start.elapsed() > Duration::from_secs(10) {
                        return Err(format!("state data in OSS does not have the expected content.\n\nThis may be caused by unusually long delays in OSS processing a previous state\nupdate. Please wait for a minute or two and try again. If this problem\npersists, and neither OSS nor TableStore are experiencing an outage, you may need\nto manually verify the remote state and update the Digest value stored in the\nTableStore table to the following value: {have}"));
                    }
                    std::thread::sleep(Duration::from_secs(2));
                }
                _ => return Ok(data),
            }
        }
    }

    fn put(&self, ws: &str, data: &[u8], _: Option<&str>) -> Res<()> {
        let mut h = Vec::new();
        h.extend(self.acl.as_deref().map(|a| ("x-oss-object-acl", a)));
        if self.encrypt {
            h.push(("x-oss-server-side-encryption", "AES256"));
        }
        self.call("PUT", &self.path(ws), "", &h, Some(data))?.check("failed to upload state to OSS")?;
        if let Some(t) = &self.locks {
            self.change(t, "PutRow", plain_row(&format!("{}-md5", self.row(ws)), &[("Digest", &hex(web::md5(data)))], false), IGNORE).map_err(|e| format!("failed to store state MD5: {e}"))?;
        }
        Ok(())
    }

    fn lock(&self, ws: &str, info: &LockInfo) -> Res<Option<String>> {
        let Some(t) = &self.locks else { return Ok(None) };
        let row = self.row(ws);
        if let Err(e) = self.change(t, "PutRow", plain_row(&row, &[("Info", &info.text(&row))], false), MUST_NOT_EXIST) {
            if !e.starts_with("OTSConditionCheckFail") {
                return Err(e);
            }
            let held = self.column(t, &row, "Info")?;
            // A retried request can run into the row its first attempt made.
            if !held.as_deref().is_some_and(|h| same_lock(h, &info.id).is_ok()) {
                return Err(locked(e, held.as_deref(), None));
            }
        }
        Ok(Some(info.id.clone()))
    }

    fn unlock(&self, ws: &str, id: &str) -> Res<()> {
        let Some(t) = &self.locks else { return Ok(()) };
        let row = self.row(ws);
        same_lock(&self.column(t, &row, "Info")?.ok_or("the state is not locked")?, id)?;
        self.change(t, "DeleteRow", plain_row(&row, &[], true), IGNORE)
    }

    fn list(&self) -> Res<Option<Vec<String>>> {
        let prefix = if self.prefix.is_empty() { String::new() } else { format!("{}/", self.prefix) };
        let (mut out, mut marker) = (Vec::new(), String::new());
        loop {
            let t = self.call("GET", "", &format!("marker={}&max-keys=1000&prefix={}", escape(&marker, false), escape(&prefix, false)), &[], None)?.check(&format!("cannot list bucket {}", self.bucket))?.text();
            out.extend(tags(&t, "Key").iter().filter_map(|k| k.strip_prefix(&*prefix)?.strip_suffix(&*self.key)?.strip_suffix('/').map(String::from)).filter(|w| !w.contains('/')));
            match tag(&t, "NextMarker") {
                Some(m) if !m.is_empty() => marker = m,
                _ => return Ok(Some(out)),
            }
        }
    }

    fn delete(&self, ws: &str) -> Res<()> {
        self.call("DELETE", &self.path(ws), "", &[], None)?.check("deleting the state from OSS")?;
        if let Some(t) = &self.locks {
            let _ = self.change(t, "DeleteRow", plain_row(&format!("{}-md5", self.row(ws)), &[], true), IGNORE);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn plain_buffer_round_trips() {
        assert_eq!(crc8(0, b"123456789"), 0xF4);
        let r = plain_row("b/k", &[("Info", "{\"ID\":\"x\"}")], false);
        assert_eq!(plain_cell(&r, "Info").as_deref(), Some("{\"ID\":\"x\"}"));
        assert_eq!(plain_cell(&r, "LockID").as_deref(), Some("b/k"));
        assert_eq!(plain_cell(&r, "None"), None);
        assert_eq!(plain_cell(&r[..12], "Info"), None);
    }
}
