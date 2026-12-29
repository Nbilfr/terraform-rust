//! Where state lives: the local disk or one of the remote services.

pub mod aws;
mod azure;
mod consul;
pub mod gcs;
mod http;
mod k8s;
mod oci;
mod oss;
mod cos;
mod pg;
pub mod web;

use crate::json::Json;
use crate::state::{decode, encode, read_file, State};
use crate::value::{go_quote, Type, Value, V};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub type Res<T> = Result<T, String>;

/// A service that keeps one state per workspace.
pub trait Remote: Send + Sync {
    fn get(&self, ws: &str) -> Res<Option<Vec<u8>>>;
    /// Saves a snapshot. `lock` is the token from `lock`, if one is held.
    fn put(&self, ws: &str, data: &[u8], lock: Option<&str>) -> Res<()>;
    /// Takes the lock described by `info`, returning the token that releases
    /// it, or `None` where locking is not configured.
    fn lock(&self, ws: &str, info: &LockInfo) -> Res<Option<String>>;
    fn unlock(&self, ws: &str, token: &str) -> Res<()>;
    /// Whether a failed upload leaves the workspace locked, so that nothing
    /// else runs against the state that is now out of date.
    fn keeps_lock_on_failure(&self) -> bool {
        false
    }
    /// Every workspace, or `None` where only the default one can exist.
    fn list(&self) -> Res<Option<Vec<String>>> {
        Ok(None)
    }
    fn delete(&self, _ws: &str) -> Res<()> {
        Err("workspaces not supported".into())
    }
    /// Whether the workspace called "default" can be used.
    fn has_default(&self) -> bool {
        true
    }
    /// The connection to HCP Terraform, for backends that are one.
    fn cloud(&self) -> Option<&crate::cloud::Cloud> {
        None
    }
}

pub enum Backend {
    Local { path: PathBuf, workspace_dir: PathBuf },
    Remote(Box<dyn Remote>),
}

pub const KINDS: &[&str] = &["azurerm", "consul", "cos", "gcs", "http", "inmem", "kubernetes", "local", "oci", "oss", "pg", "remote", "s3"];

/// Whether a type of backend has no such setting, and if so what was likely meant.
pub fn unknown(kind: &str, k: &str) -> Option<String> {
    let one = BTreeMap::from([(k.to_string(), Value::str(""))]);
    match Backend::new(kind, &one, Path::new("")) {
        Err(e) => e.strip_prefix(&format!("The {kind} backend has no argument named {}.", go_quote(k))).map(String::from),
        Ok(_) => None,
    }
}

impl Backend {
    pub fn local(base: &Path) -> Backend {
        Backend::Local { path: base.join("terraform.tfstate"), workspace_dir: base.join("terraform.tfstate.d") }
    }

    pub fn new(kind: &str, conf: &BTreeMap<String, Value>, base: &Path) -> Res<Backend> {
        let c = Conf::new(kind, conf);
        Ok(Backend::Remote(match kind {
            "local" => {
                c.only(&["path", "workspace_dir"])?;
                let path = |k: &str, d: &str| base.join(c.str(k).unwrap_or(d.into()));
                return Ok(Backend::Local { path: path("path", "terraform.tfstate"), workspace_dir: path("workspace_dir", "terraform.tfstate.d") });
            }
            "http" => Box::new(http::Http::new(&c)?),
            "s3" => Box::new(aws::S3::new(&c)?),
            "gcs" => Box::new(gcs::Gcs::new(&c)?),
            "azurerm" => Box::new(azure::Azure::new(&c)?),
            "consul" => Box::new(consul::Consul::new(&c)?),
            "kubernetes" => Box::new(k8s::Kubernetes::new(&c)?),
            "pg" => Box::new(pg::Postgres::new(&c)?),
            "cos" => Box::new(cos::Cos::new(&c)?),
            "oss" => Box::new(oss::Oss::new(&c)?),
            "oci" => Box::new(oci::Oci::new(&c)?),
            "inmem" => Box::new(Memory::new(&c)?),
            "cloud" | "remote" => Box::new(crate::cloud::Cloud::new(kind, &c)?),
            k => return Err(format!("There is no backend type named {}. Available backends: {}.", go_quote(k), KINDS.join(", "))),
        }))
    }

    /// Local file holding a workspace's state.
    pub fn file(&self, ws: &str) -> Option<PathBuf> {
        match self {
            Backend::Local { path, .. } if ws == "default" => Some(path.clone()),
            Backend::Local { workspace_dir, .. } => Some(workspace_dir.join(ws).join("terraform.tfstate")),
            Backend::Remote(_) => None,
        }
    }

    pub fn read(&self, ws: &str) -> Res<Option<State>> {
        match self {
            Backend::Remote(r) => parse(r.get(ws)?),
            b => read_file(&b.file(ws).unwrap_or_default()),
        }
    }

    /// Workspaces that exist, starting with the default one. `None` means the
    /// backend keeps a single state.
    pub fn workspaces(&self) -> Res<Option<Vec<String>>> {
        let mut all = match self {
            Backend::Local { workspace_dir, .. } => std::fs::read_dir(workspace_dir).into_iter().flatten().flatten().filter(|e| e.path().is_dir()).map(|e| e.file_name().to_string_lossy().into_owned()).collect(),
            Backend::Remote(r) => match r.list()? {
                Some(l) => l,
                None => return Ok(None),
            },
        };
        all.retain(|w| w != "default" && !w.is_empty());
        all.sort();
        all.dedup();
        if !matches!(self, Backend::Remote(r) if !r.has_default()) {
            all.insert(0, "default".into());
        }
        Ok(Some(all))
    }

    /// Makes a workspace visible to `workspaces`.
    pub fn create(&self, ws: &str) -> Res<()> {
        match self {
            Backend::Local { workspace_dir, .. } => std::fs::create_dir_all(workspace_dir.join(ws)).map_err(|e| e.to_string()),
            // A hosted workspace exists without holding any state.
            Backend::Remote(r) if r.cloud().is_some() => r.cloud().map_or(Ok(()), |c| c.ensure(ws).map(drop)),
            Backend::Remote(r) => {
                // Take the lock so that a concurrent creation is not lost.
                let l = r.lock(ws, &LockInfo::new("init")?)?;
                let done = (|| match r.get(ws)? {
                    Some(_) => Ok(()),
                    None => {
                        let st = State { lineage: crate::funcs::uuid4()?, serial: 1, ..State::default() };
                        r.put(ws, encode(&st)?.as_bytes(), l.as_deref())
                    }
                })();
                done.and(l.map_or(Ok(()), |l| r.unlock(ws, &l)))
            }
        }
    }

    pub fn delete(&self, ws: &str) -> Res<()> {
        match self {
            Backend::Local { workspace_dir, .. } => std::fs::remove_dir_all(workspace_dir.join(ws)).map_err(|e| e.to_string()),
            Backend::Remote(r) => r.delete(ws),
        }
    }
}

pub fn parse(data: Option<Vec<u8>>) -> Res<Option<State>> {
    let Some(d) = data.filter(|d| !d.iter().all(u8::is_ascii_whitespace)) else { return Ok(None) };
    decode(std::str::from_utf8(&d).map_err(|_| "the stored state is not valid UTF-8 text")?).map(Some)
}

// ---- Locks ----

/// Who holds a lock and why, in the form every version of Terraform reads.
#[derive(Clone)]
pub struct LockInfo {
    pub id: String,
    pub op: String,
    who: String,
    created: String,
}

impl LockInfo {
    pub fn new(op: &str) -> Res<LockInfo> {
        let env = |k: &[&str]| k.iter().find_map(|k| std::env::var(k).ok()).unwrap_or_default();
        Ok(LockInfo {
            id: crate::funcs::uuid4()?,
            op: op.into(),
            who: format!("{}@{}", crate::state::account(), env(&["COMPUTERNAME", "HOSTNAME"])),
            created: crate::state::precise_now(),
        })
    }

    pub fn json(&self, id: &str, path: &str, note: &str) -> Json {
        obj(vec![
            ("ID", Json::str(id)), ("Operation", Json::str(&*self.op)), ("Info", Json::str(note)), ("Who", Json::str(&*self.who)),
            ("Version", Json::str(crate::config::VERSION)), ("Created", Json::str(&*self.created)), ("Path", Json::str(path)),
        ])
    }

    pub fn text(&self, path: &str) -> String {
        self.json(&self.id, path, "").compact()
    }
}

/// An error for a lock someone else holds, showing whatever is known of them.
pub fn locked(why: impl std::fmt::Display, holder: Option<&str>, id: Option<&str>) -> String {
    let j = holder.and_then(|t| Json::parse(t).ok());
    let Some(j) = j else { return format!("{why} (the state is locked, but details of the lock are not available)") };
    let g = |k: &str| j.get(k).and_then(Json::as_str).unwrap_or("").to_string();
    format!("{why}\nLock Info:\n  ID:        {}\n  Path:      {}\n  Operation: {}\n  Who:       {}\n  Version:   {}\n  Created:   {}\n  Info:      {}\n", id.map_or(g("ID"), String::from), g("Path"), g("Operation"), g("Who"), g("Version"), crate::state::spelled(&g("Created")), g("Info"))
}

/// Checks that the lock found is the one about to be released.
pub fn same_lock(holder: &str, id: &str) -> Res<()> {
    let have = Json::parse(holder).ok().and_then(|j| j.get("ID").and_then(Json::as_str).map(String::from)).unwrap_or_default();
    if have == id { Ok(()) } else { Err(locked(format!("lock ID {} does not match existing lock ({})", go_quote(id), go_quote(&have)), Some(holder), None)) }
}

pub fn obj(v: Vec<(&str, Json)>) -> Json {
    Json::Obj(v.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}

// ---- Configuration ----

/// Settings of one backend block.
pub struct Conf<'a> {
    kind: &'a str,
    vals: BTreeMap<String, Value>,
}

/// Settings for a storage client that serves something other than state.
pub fn plain<'a>(kind: &'a str, vals: Vec<(&str, String)>) -> Conf<'a> {
    Conf { kind, vals: vals.into_iter().map(|(k, v)| (k.into(), Value::str(v))).collect() }
}

impl<'a> Conf<'a> {
    fn new(kind: &'a str, vals: &BTreeMap<String, Value>) -> Conf<'a> {
        Conf { kind, vals: vals.iter().filter(|(_, v)| !v.is_null()).map(|(k, v)| (k.clone(), v.clone())).collect() }
    }

    pub fn only(&self, known: &[&str]) -> Res<()> {
        match self.vals.keys().find(|k| !known.contains(&k.as_str())) {
            Some(k) => Err(format!("The {} backend has no argument named {}.{}", self.kind, go_quote(k), crate::decode::suggest(k, known.iter().copied()))),
            None => Ok(()),
        }
    }

    pub fn raw(&self, k: &str) -> Option<&Value> {
        self.vals.get(k)
    }

    pub fn has(&self, k: &str) -> bool {
        self.vals.contains_key(k)
    }

    pub fn str(&self, k: &str) -> Option<String> {
        self.vals.get(k).and_then(|v| v.convert(&Type::Str).ok()).and_then(|v| v.as_str().map(String::from)).filter(|v| !v.is_empty())
    }

    /// A setting that can also come from the environment.
    pub fn env(&self, k: &str, vars: &[&str]) -> Option<String> {
        self.str(k).or_else(|| vars.iter().find_map(|v| env(v)))
    }

    pub fn need(&self, k: &str, vars: &[&str]) -> Res<String> {
        self.env(k, vars).ok_or_else(|| format!("The {} backend requires the {} argument.", self.kind, go_quote(k)))
    }

    pub fn flag(&self, k: &str, vars: &[&str]) -> Res<Option<bool>> {
        if let Some(v) = self.vals.get(k) {
            return v.convert(&Type::Bool).ok().and_then(|v| v.as_bool()).map(Some).ok_or_else(|| format!("The {} argument must be true or false.", go_quote(k)));
        }
        match vars.iter().find_map(|v| Some((v, env(v)?))) {
            Some((_, v)) if matches!(&*v.to_ascii_lowercase(), "true" | "1" | "t") => Ok(Some(true)),
            Some((_, v)) if matches!(&*v.to_ascii_lowercase(), "false" | "0" | "f") => Ok(Some(false)),
            Some((n, _)) => Err(format!("The environment variable {n} must be true or false.")),
            None => Ok(None),
        }
    }

    pub fn on(&self, k: &str, vars: &[&str]) -> Res<bool> {
        Ok(self.flag(k, vars)?.unwrap_or(false))
    }

    pub fn int(&self, k: &str, vars: &[&str]) -> Res<Option<i64>> {
        self.env(k, vars).map(|v| v.parse().map_err(|_| format!("The {} argument must be a whole number.", go_quote(k)))).transpose()
    }

    pub fn list(&self, k: &str) -> Vec<String> {
        self.vals.get(k).map_or(Vec::new(), |v| match &v.v {
            V::Str(s) => s.split(',').map(|s| s.trim().to_string()).collect(),
            _ => v.seq().iter().filter_map(|x| x.as_str().map(String::from)).collect(),
        })
    }

    pub fn map(&self, k: &str) -> BTreeMap<String, String> {
        self.vals.get(k).and_then(|v| v.entries()).into_iter().flatten().filter_map(|(k, v)| Some((k.to_string(), v.convert(&Type::Str).ok()?.as_str()?.to_string()))).collect()
    }

    /// A nested object, also accepting a list holding a single one.
    pub fn sub(&self, k: &str) -> Option<Conf<'a>> {
        let v = self.vals.get(k)?;
        let v = v.seq().first().unwrap_or(v);
        Some(Conf { kind: self.kind, vals: v.entries()?.iter().filter(|(_, v)| !v.is_null()).map(|(k, v)| (k.to_string(), v.clone())).collect() })
    }
}

pub fn env(k: &str) -> Option<String> {
    std::env::var(k).ok().filter(|v| !v.is_empty())
}

pub fn home() -> PathBuf {
    std::env::var_os(if cfg!(windows) { "USERPROFILE" } else { "HOME" }).map(PathBuf::from).unwrap_or_default()
}

/// Expands a leading `~/`.
pub fn expand(p: &str) -> PathBuf {
    match p.strip_prefix("~/").or(p.strip_prefix("~\\")) {
        Some(r) => home().join(r),
        None => p.into(),
    }
}

/// Settings that hold either a file's path or its contents.
pub fn path_or_contents(v: &str) -> Res<String> {
    let p = expand(v);
    if v.trim_start().starts_with('{') || v.contains('\n') || !p.exists() {
        return Ok(v.into());
    }
    std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()))
}

// ---- inmem ----

/// Keeps states in memory, which only makes sense for tests.
struct Memory {
    lock_id: Option<String>,
}

type Cell = std::sync::Mutex<BTreeMap<String, (Option<Vec<u8>>, Option<String>)>>;
static MEMORY: Cell = std::sync::Mutex::new(BTreeMap::new());

impl Memory {
    fn new(c: &Conf) -> Res<Memory> {
        c.only(&["lock_id"])?;
        Ok(Memory { lock_id: c.str("lock_id") })
    }
}

impl Remote for Memory {
    fn get(&self, ws: &str) -> Res<Option<Vec<u8>>> {
        Ok(crate::core::lock(&MEMORY).get(ws).and_then(|e| e.0.clone()))
    }

    fn put(&self, ws: &str, data: &[u8], _: Option<&str>) -> Res<()> {
        crate::core::lock(&MEMORY).entry(ws.into()).or_default().0 = Some(data.into());
        Ok(())
    }

    fn lock(&self, ws: &str, info: &LockInfo) -> Res<Option<String>> {
        if let Some(id) = &self.lock_id {
            return Err(locked("state locked", Some(&info.json(id, ws, "test lock").compact()), None));
        }
        let mut m = crate::core::lock(&MEMORY);
        let e = m.entry(ws.into()).or_default();
        if let Some(h) = &e.1 {
            return Err(locked("state locked", Some(h), None));
        }
        e.1 = Some(info.text(ws));
        Ok(Some(info.id.clone()))
    }

    fn unlock(&self, ws: &str, id: &str) -> Res<()> {
        let mut m = crate::core::lock(&MEMORY);
        let e = m.entry(ws.into()).or_default();
        same_lock(e.1.as_deref().ok_or("state not locked")?, id)?;
        e.1 = None;
        Ok(())
    }

    fn list(&self) -> Res<Option<Vec<String>>> {
        Ok(Some(crate::core::lock(&MEMORY).keys().cloned().collect()))
    }

    fn delete(&self, ws: &str) -> Res<()> {
        crate::core::lock(&MEMORY).remove(ws);
        Ok(())
    }
}
