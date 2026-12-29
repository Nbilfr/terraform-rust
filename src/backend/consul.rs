//! The `consul` backend: keys in Consul's store, locked through a session.

use super::web::{self, b64, escape, unb64, Client, Headers, Options, Reply};
use super::{env, expand, locked, obj, Conf, LockInfo, Remote, Res};
use crate::json::Json;
use std::collections::BTreeMap;
use std::sync::mpsc::{channel, RecvTimeoutError, Sender};
use std::sync::Mutex;
use std::time::Duration;

/// Marks a key as a lock, as Consul's own client does.
const LOCK_FLAG: u64 = 0x2ddccbc058a50c18;
const CHUNK: usize = 524288;

struct Session {
    /// Dropping it ends the thread that keeps the session alive.
    _alive: Sender<()>,
}

pub struct Consul {
    client: Client,
    base: String,
    head: Headers,
    dc: String,
    path: String,
    gzip: bool,
    lock: bool,
    /// Version of each key as last seen, which a write must match.
    index: Mutex<BTreeMap<String, u64>>,
    held: Mutex<BTreeMap<String, Session>>,
}

/// A stored state may be an index of the chunks that hold it.
fn chunks(data: &[u8]) -> Option<(String, Vec<String>)> {
    let j = Json::parse(std::str::from_utf8(data).ok()?).ok()?;
    Some((j.get("current-hash")?.as_str()?.into(), j.get("chunks")?.as_arr().iter().filter_map(|c| c.as_str().map(String::from)).collect()))
}

impl Consul {
    pub fn new(c: &Conf) -> Res<Consul> {
        c.only(&["path", "access_token", "address", "scheme", "datacenter", "http_auth", "gzip", "lock", "ca_file", "cert_file", "key_file"])?;
        let addr = c.env("address", &["CONSUL_HTTP_ADDR"]).unwrap_or("127.0.0.1:8500".into());
        let tls = env("CONSUL_HTTP_SSL").is_some_and(|v| matches!(&*v, "1" | "true" | "TRUE" | "True"));
        let base = if addr.starts_with("http://") || addr.starts_with("https://") { addr } else { format!("{}://{addr}", c.str("scheme").unwrap_or(if tls { "https" } else { "http" }.into())) };
        let read = |k: &str, v: &str| c.env(k, &[v]).map(|p| std::fs::read_to_string(expand(&p)).map_err(|e| format!("cannot read {p}: {e}"))).transpose();
        let identity = read("cert_file", "CONSUL_CLIENT_CERT")?.zip(read("key_file", "CONSUL_CLIENT_KEY")?);
        let from_file = env("CONSUL_HTTP_TOKEN_FILE").map(|p| std::fs::read_to_string(&p).map_err(|e| format!("cannot read {p}: {e}"))).transpose()?.map(|t| t.trim().to_string());
        let mut head = Vec::new();
        if let Some(t) = c.env("access_token", &["CONSUL_HTTP_TOKEN"]).or(from_file) {
            head.push(("X-Consul-Token".into(), t));
        }
        if let Some(a) = c.env("http_auth", &["CONSUL_HTTP_AUTH"]) {
            head.push(("Authorization".into(), format!("Basic {}", b64(if a.contains(':') { a } else { format!("{a}:") }))));
        }
        if let Some(n) = env("CONSUL_NAMESPACE") {
            head.push(("X-Consul-Namespace".into(), n));
        }
        Ok(Consul {
            client: Client::new(Options { ca: read("ca_file", "CONSUL_CACERT")?, identity, ..Options::default() })?,
            base: base.trim_end_matches('/').into(),
            head,
            dc: c.str("datacenter").map_or(String::new(), |d| format!("dc={}", escape(&d, false))),
            path: c.need("path", &[])?,
            gzip: c.on("gzip", &[])?,
            lock: c.flag("lock", &[])?.unwrap_or(true),
            index: Mutex::default(),
            held: Mutex::default(),
        })
    }

    fn key(&self, ws: &str) -> String {
        if ws == "default" { self.path.clone() } else { format!("{}-env:{ws}", self.path) }
    }

    fn url(&self, what: &str, query: &str) -> String {
        let q: Vec<&str> = [query, &*self.dc].into_iter().filter(|q| !q.is_empty()).collect();
        format!("{}/v1/{what}{}{}", self.base, if q.is_empty() { "" } else { "?" }, q.join("&"))
    }

    fn call(&self, method: &str, what: &str, query: &str, body: Option<&[u8]>) -> Res<Reply> {
        self.client.send(method, &self.url(what, query), &self.head, body).map_err(|e| format!("Consul: {e}"))
    }

    fn kv(&self, key: &str) -> String {
        format!("kv/{}", escape(key.trim_start_matches('/'), true))
    }

    /// A key's value and version.
    fn read(&self, key: &str) -> Res<Option<(Vec<u8>, u64)>> {
        let r = self.call("GET", &self.kv(key), "consistent", None)?;
        if r.status == 404 {
            return Ok(None);
        }
        let j = r.check(&format!("reading Consul key {key:?}"))?.json()?;
        let e = j.as_arr().first().ok_or("Consul returned no entry")?;
        let v = e.get("Value").and_then(Json::as_str).map_or(Ok(Vec::new()), unb64)?;
        Ok(Some((v, e.get("ModifyIndex").and_then(Json::as_i64).unwrap_or(0) as u64)))
    }

    fn write(&self, key: &str, data: &[u8], query: &str) -> Res<bool> {
        Ok(self.call("PUT", &self.kv(key), query, Some(data))?.check(&format!("writing Consul key {key:?}"))?.text().trim() == "true")
    }

    fn drop_tree(&self, key: &str, hash: &str) {
        let _ = self.call("DELETE", &self.kv(&format!("{}/tfstate.{hash}/", key.trim_end_matches('/'))), "recurse", None);
    }

    /// Replaces the state's key, unless another writer got there first.
    fn store(&self, key: &str, data: &[u8]) -> Res<Result<(), String>> {
        let seen = crate::core::lock(&self.index).get(key).copied().unwrap_or(0);
        let mut op = vec![("Verb", Json::str(if seen == 0 { "set" } else { "cas" })), ("Key", Json::str(key.trim_start_matches('/'))), ("Value", Json::str(b64(data)))];
        if seen != 0 {
            op.push(("Index", Json::int(seen as i64)));
        }
        let r = self.call("PUT", "txn", "", Some(Json::Arr(vec![obj(vec![("KV", obj(op))])]).compact().as_bytes()))?;
        match r.status {
            200 => {
                let at = r.json()?.get("Results").and_then(|r| r.as_arr().first()?.get("KV")?.get("ModifyIndex")?.as_i64()).unwrap_or(0);
                crate::core::lock(&self.index).insert(key.into(), at as u64);
                Ok(Ok(()))
            }
            409 => {
                let why: Vec<String> = r.json()?.get("Errors").map_or(Vec::new(), |e| e.as_arr().iter().filter_map(|e| e.get("What")?.as_str().map(String::from)).collect());
                Err(format!("consul CAS failed with transaction errors: {}", why.join("; ")))
            }
            413 => Ok(Err(r.explain("Consul"))),
            _ if r.text().contains("too large") || r.text().contains("exceeds") => Ok(Err(r.explain("Consul"))),
            _ => Err(r.explain("saving the state in Consul")),
        }
    }

    fn end(&self, session: &str) {
        let _ = self.call("PUT", &format!("session/destroy/{session}"), "", Some(b""));
    }
}

fn lock_key(key: &str, name: &str) -> String {
    format!("{}/{name}", key.trim_end_matches('/'))
}

impl Remote for Consul {
    fn get(&self, ws: &str) -> Res<Option<Vec<u8>>> {
        let key = self.key(ws);
        let Some((mut data, at)) = self.read(&key)? else { return Ok(None) };
        crate::core::lock(&self.index).insert(key.clone(), at);
        let index = chunks(&data);
        if let Some((_, parts)) = &index {
            data.clear();
            for p in parts {
                data.extend(self.read(p)?.ok_or_else(|| format!("Key {p:?} could not be found"))?.0);
            }
        }
        if data.first() == Some(&0x1f) {
            data = web::gunzip(&data)?;
        }
        if index.is_some_and(|(h, _)| h != web::hex(web::md5(&data))) {
            return Err("The remote state does not match the expected hash".into());
        }
        Ok(Some(data).filter(|d| !d.is_empty()))
    }

    fn put(&self, ws: &str, data: &[u8], _: Option<&str>) -> Res<()> {
        let key = self.key(ws);
        let old = self.read(&key)?.and_then(|(d, _)| chunks(&d)).map(|(h, _)| h);
        let body = if self.gzip { web::gzip(data)? } else { data.into() };
        let hash = web::hex(web::md5(data));
        let whole = self.store(&key, &body)?;
        let split = whole.is_err();
        if split {
            let mut paths = Vec::new();
            for (i, part) in body.chunks(CHUNK).enumerate() {
                let p = format!("{}/tfstate.{hash}/{i}", key.trim_end_matches('/'));
                self.write(&p, part, "")?;
                paths.push(Json::str(p));
            }
            self.store(&key, obj(vec![("chunks", Json::Arr(paths)), ("current-hash", Json::str(&*hash))]).compact().as_bytes())??;
        }
        if let Some(h) = old.filter(|h| !split || *h != hash) {
            self.drop_tree(&key, &h);
        }
        Ok(())
    }

    fn lock(&self, ws: &str, info: &LockInfo) -> Res<Option<String>> {
        if !self.lock {
            return Ok(None);
        }
        let key = self.key(ws);
        let spec = obj(vec![("Name", Json::str("Terraform state lock")), ("TTL", Json::str("15s")), ("LockDelay", Json::str("5s"))]).compact();
        let j = self.call("PUT", "session/create", "", Some(spec.as_bytes()))?.check("creating a Consul session")?.json()?;
        let id = j.get("ID").and_then(Json::as_str).ok_or("Consul returned no session")?.to_string();
        let got = self.write(&lock_key(&key, ".lock"), id.as_bytes(), &format!("acquire={id}&flags={LOCK_FLAG}")).and_then(|ok| {
            if ok {
                return self.write(&lock_key(&key, ".lockinfo"), info.json(&id, &key, &format!("consul session: {id}")).compact().as_bytes(), "").map(drop);
            }
            let held = self.read(&lock_key(&key, ".lockinfo"))?.map(|(d, _)| String::from_utf8_lossy(&d).into_owned());
            Err(locked("the Consul lock is held by another session", held.as_deref(), None))
        });
        if let Err(e) = got {
            self.end(&id);
            return Err(e);
        }
        let (tx, rx) = channel::<()>();
        let (client, head, url) = (self.client.clone(), self.head.clone(), self.url(&format!("session/renew/{id}"), ""));
        std::thread::spawn(move || {
            while let Err(RecvTimeoutError::Timeout) = rx.recv_timeout(Duration::from_secs(5)) {
                let _ = client.send("PUT", &url, &head, Some(b""));
            }
        });
        crate::core::lock(&self.held).insert(id.clone(), Session { _alive: tx });
        Ok(Some(id))
    }

    fn unlock(&self, ws: &str, id: &str) -> Res<()> {
        let key = self.key(ws);
        let mine = crate::core::lock(&self.held).remove(id).is_some();
        if !mine {
            // The lock of another process, named by "force-unlock".
            let held = self.read(&lock_key(&key, ".lockinfo"))?.map(|(d, _)| String::from_utf8_lossy(&d).into_owned()).ok_or("the state is not locked")?;
            super::same_lock(&held, id)?;
        }
        let info = self.call("DELETE", &self.kv(&lock_key(&key, ".lockinfo")), "", None);
        let freed = self.write(&lock_key(&key, ".lock"), b"", &format!("release={id}"));
        self.end(id);
        let gone = self.call("DELETE", &self.kv(&lock_key(&key, ".lock")), "", None);
        freed?;
        info.and(gone)?.check("deleting the Consul lock").map(drop)
    }

    fn list(&self) -> Res<Option<Vec<String>>> {
        let prefix = format!("{}-env:", self.path.trim_start_matches('/'));
        let r = self.call("GET", &self.kv(&prefix), "keys&separator=%2F", None)?;
        if r.status == 404 {
            return Ok(Some(Vec::new()));
        }
        let j = r.check("listing Consul keys")?.json()?;
        // Keys below a state hold its lock and chunks.
        Ok(Some(j.as_arr().iter().filter_map(|k| k.as_str()?.strip_prefix(&*prefix)).filter(|k| !k.contains('/')).map(String::from).collect()))
    }

    fn delete(&self, ws: &str) -> Res<()> {
        let key = self.key(ws);
        let old = self.read(&key)?.and_then(|(d, _)| chunks(&d));
        self.call("DELETE", &self.kv(&key), "", None)?.check("deleting the state from Consul")?;
        crate::core::lock(&self.index).remove(&key);
        if let Some((h, _)) = old {
            self.drop_tree(&key, &h);
        }
        Ok(())
    }
}
