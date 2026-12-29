//! The JSON:API spoken by HCP Terraform and Terraform Enterprise.

use crate::backend::web::{headers, Client, Headers, Reply};
use crate::json::Json;
use std::time::Duration;

pub const MEDIA: &str = "application/vnd.api+json";

#[derive(Debug)]
pub enum Fail {
    NotFound,
    Unauthorized,
    Other { status: u16, text: String },
}

impl std::fmt::Display for Fail {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Fail::NotFound => f.write_str("resource not found"),
            Fail::Unauthorized => f.write_str("unauthorized"),
            Fail::Other { text, .. } => f.write_str(text),
        }
    }
}

impl From<Fail> for String {
    fn from(f: Fail) -> String {
        f.to_string()
    }
}

pub fn obj<const N: usize>(items: [(&str, Json); N]) -> Json {
    Json::Obj(items.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}

/// `{"data": {"type": ..., "attributes": ..., "relationships": ...}}`
pub fn document(kind: &str, attributes: Vec<(&str, Json)>, relations: Vec<(&str, &str, &str)>) -> Json {
    let mut data = vec![("type".to_string(), Json::str(kind)), ("attributes".into(), Json::Obj(attributes.into_iter().map(|(k, v)| (k.to_string(), v)).collect()))];
    if !relations.is_empty() {
        let r = relations.into_iter().map(|(name, kind, id)| (name.to_string(), obj([("data", obj([("type", Json::str(kind)), ("id", Json::str(id))]))])));
        data.push(("relationships".into(), Json::Obj(r.collect())));
    }
    obj([("data", Json::Obj(data))])
}

/// A resource object of a reply.
#[derive(Clone, Debug)]
pub struct Res(pub Json);

impl Res {
    pub fn id(&self) -> &str {
        self.0.get("id").and_then(Json::as_str).unwrap_or("")
    }

    pub fn attr(&self, k: &str) -> Option<&Json> {
        self.0.get("attributes")?.get(k).filter(|v| !matches!(v, Json::Null))
    }

    pub fn text(&self, k: &str) -> &str {
        self.attr(k).and_then(Json::as_str).unwrap_or("")
    }

    pub fn flag(&self, k: &str) -> bool {
        self.attr(k).and_then(Json::as_bool).unwrap_or(false)
    }

    /// A flag within a group such as `permissions` or `actions`.
    pub fn can(&self, group: &str, k: &str) -> bool {
        self.attr(group).and_then(|g| g.get(k)).and_then(Json::as_bool).unwrap_or(false)
    }

    pub fn number(&self, k: &str) -> i64 {
        self.attr(k).and_then(Json::as_i64).unwrap_or(0)
    }

    /// The IDs a relationship points to.
    pub fn related(&self, name: &str) -> Vec<String> {
        let Some(d) = self.0.get("relationships").and_then(|r| r.get(name)).and_then(|r| r.get("data")) else { return Vec::new() };
        let one = |j: &Json| j.get("id").and_then(Json::as_str).map(String::from);
        match d {
            Json::Arr(a) => a.iter().filter_map(one).collect(),
            o => one(o).into_iter().collect(),
        }
    }
}

/// A reply: the resources asked for and whatever was included with them.
pub struct Doc(pub Json);

impl Doc {
    pub fn one(&self) -> Res {
        Res(self.0.get("data").cloned().unwrap_or(Json::Null))
    }

    pub fn many(&self) -> Vec<Res> {
        match self.0.get("data") {
            Some(Json::Arr(a)) => a.iter().cloned().map(Res).collect(),
            _ => Vec::new(),
        }
    }

    pub fn included(&self, kind: &str) -> Vec<Res> {
        match self.0.get("included") {
            Some(Json::Arr(a)) => a.iter().filter(|r| r.get("type").and_then(Json::as_str) == Some(kind)).cloned().map(Res).collect(),
            _ => Vec::new(),
        }
    }
}

pub struct Api {
    http: Client,
    /// Ends with a slash.
    pub base: String,
    token: String,
    source: &'static str,
}

fn explain(r: &Reply) -> Fail {
    match r.status {
        401 => Fail::Unauthorized,
        404 => Fail::NotFound,
        status => {
            let list = r.json().ok().and_then(|j| match j.get("errors")? {
                Json::Arr(a) => Some(a.iter().filter_map(|e| match e {
                    Json::Str(s) => Some(s.to_string()),
                    e => {
                        let title = e.get("title").and_then(Json::as_str)?;
                        Some(match e.get("detail").and_then(Json::as_str).filter(|d| !d.is_empty()) {
                            Some(d) => format!("{title}\n\n{d}"),
                            None => title.to_string(),
                        })
                    }
                }).collect::<Vec<_>>()),
                _ => None,
            }).unwrap_or_default();
            Fail::Other { status, text: if list.is_empty() { format!("unexpected response: {status}") } else { list.join("\n") } }
        }
    }
}

impl Api {
    pub fn new(base: &str, token: &str, source: &'static str) -> Api {
        Api { http: Client::plain(), base: format!("{}/", base.trim_end_matches('/')), token: token.into(), source }
    }

    fn headers(&self, kind: &str) -> Headers {
        let auth = format!("Bearer {}", self.token);
        headers(&[("Authorization", &auth), ("Content-Type", kind), ("Accept", MEDIA), ("User-Agent", &crate::registry::user_agent()), ("Terraform-Version", crate::config::VERSION), ("X-Terraform-Version", crate::config::VERSION), ("X-Terraform-Integration", self.source)])
    }

    /// Sends a request, waiting out rate limits and passing failures on.
    pub fn send(&self, method: &str, path: &str, body: Option<&Json>) -> Result<Reply, Fail> {
        let url = if path.starts_with("http") { path.to_string() } else { format!("{}{path}", self.base) };
        let body = body.map(Json::compact);
        let r = self.http.send(method, &url, &self.headers(MEDIA), body.as_ref().map(String::as_bytes)).map_err(|e| Fail::Other { status: 0, text: e })?;
        crate::log::event(crate::log::Level::Debug, || format!("{method} {} -> {}", url.split('?').next().unwrap_or(&url), r.status));
        if r.ok() { Ok(r) } else { Err(explain(&r)) }
    }

    pub fn call(&self, method: &str, path: &str, body: Option<&Json>) -> Result<Doc, Fail> {
        let r = self.send(method, path, body)?;
        if r.body.iter().all(u8::is_ascii_whitespace) {
            return Ok(Doc(Json::Null));
        }
        r.json().map(Doc).map_err(|e| Fail::Other { status: r.status, text: e })
    }

    pub fn get(&self, path: &str) -> Result<Doc, Fail> {
        self.call("GET", path, None)
    }

    /// Every entry of a paginated list.
    pub fn list(&self, path: &str) -> Result<Vec<Res>, Fail> {
        let mut all = Vec::new();
        let mut page = 1;
        loop {
            let sep = if path.contains('?') { '&' } else { '?' };
            let d = self.get(&format!("{path}{sep}page%5Bnumber%5D={page}&page%5Bsize%5D=100"))?;
            all.extend(d.many());
            let next = d.0.get("meta").and_then(|m| m.get("pagination")).and_then(|p| p.get("next-page")).and_then(Json::as_i64);
            match next {
                Some(n) if n > page => page = n,
                _ => return Ok(all),
            }
        }
    }

    /// Fetches something that lives at an address of its own, such as a state
    /// snapshot or a chunk of a log.
    pub fn fetch(&self, url: &str, authorize: bool) -> Result<Vec<u8>, Fail> {
        let url = if url.starts_with('/') { format!("{}{url}", crate::backend::web::split_url(&self.base).0) } else { url.to_string() };
        let mut h = self.headers(MEDIA);
        if !authorize {
            h.retain(|(k, _)| k != "Authorization");
        }
        let r = self.http.send("GET", &url, &h, None).map_err(|e| Fail::Other { status: 0, text: e })?;
        if r.ok() { Ok(r.body) } else { Err(explain(&r)) }
    }

    pub fn upload(&self, url: &str, data: &[u8]) -> Result<(), Fail> {
        let h = headers(&[("Content-Type", "application/octet-stream")]);
        let r = self.http.send("PUT", url, &h, Some(data)).map_err(|e| Fail::Other { status: 0, text: e })?;
        if r.ok() { Ok(()) } else { Err(explain(&r)) }
    }

    /// Streams a log line by line while it is being written. Logs begin with
    /// STX and end with ETX.
    pub fn log(&self, url: &str, line: &mut dyn FnMut(&str)) -> Result<(), Fail> {
        self.log_until(url, &|| false, line)
    }

    /// As `log`, also ending once nothing more arrives and `over` says the
    /// writer is gone.
    pub fn log_until(&self, url: &str, over: &dyn Fn() -> bool, line: &mut dyn FnMut(&str)) -> Result<(), Fail> {
        let (mut offset, mut pending, mut started, mut empty) = (0usize, Vec::new(), false, 0u32);
        loop {
            if crate::core::STOP.load(std::sync::atomic::Ordering::Relaxed) {
                return Ok(());
            }
            let sep = if url.contains('?') { '&' } else { '?' };
            let chunk = self.fetch(&format!("{url}{sep}limit=65536&offset={offset}"), false)?;
            offset += chunk.len();
            empty = if chunk.is_empty() { empty + 1 } else { 0 };
            let mut chunk = &chunk[..];
            if !started && !chunk.is_empty() {
                started = true;
                chunk = chunk.strip_prefix(&[2u8]).unwrap_or(chunk);
            }
            let done = chunk.last() == Some(&3);
            pending.extend_from_slice(if done { &chunk[..chunk.len() - 1] } else { chunk });
            while let Some(i) = pending.iter().position(|b| *b == b'\n') {
                let l: Vec<u8> = pending.drain(..=i).collect();
                line(String::from_utf8_lossy(&l[..i]).trim_end_matches('\r'));
            }
            if done {
                if !pending.is_empty() {
                    line(&String::from_utf8_lossy(&pending));
                }
                return Ok(());
            }
            if chunk.is_empty() && empty > 1 && over() {
                if !pending.is_empty() {
                    line(&String::from_utf8_lossy(&pending));
                }
                return Ok(());
            }
            if chunk.is_empty() {
                std::thread::sleep(Duration::from_millis(500 * u64::from(empty.min(4))));
            }
        }
    }
}
