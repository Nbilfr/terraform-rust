//! The services of the RPC API.

use super::bundle::Bundle;
use super::{Send, Status};
use crate::diag::Diag;
use crate::json::Json;
use crate::plugin::Plugin;
use crate::registry::{self, Http, Lock, Locks, ProviderAddr};
use crate::version::Version;
use crate::wire::{field, Fields, Msg};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

#[derive(Clone)]
pub enum Object {
    Config(Arc<super::stacks::StackConfig>),
    Bundle(Arc<Bundle>),
    Locks(Arc<Locks>),
    Cache(Arc<Cache>),
    State(Arc<crate::stack::data::StackState>),
    /// The records of a saved plan.
    Plan(Arc<crate::stack::apply::Loaded>),
    Inspector(Arc<super::stacks::Inspector>),
    /// The state of an ordinary configuration.
    /// There may be none at all.
    TerraformState(Option<Arc<crate::state::State>>),
}

pub struct Cache {
    dir: PathBuf,
    platform: (String, String),
}

#[derive(Default)]
pub struct Services {
    /// Set once the setup handshake has happened.
    ready: Mutex<bool>,
    handles: Mutex<(i64, BTreeMap<i64, Object>)>,
    /// How many operations that can be stopped are under way.
    running: Mutex<usize>,
}

impl Services {
    /// Services that need no handshake first.
    pub fn active() -> Services {
        Services { ready: Mutex::new(true), ..Default::default() }
    }
}

/// Marks an operation as one to be interrupted by `Stop`.
pub(super) struct Running<'a>(&'a Mutex<usize>);

impl Drop for Running<'_> {
    fn drop(&mut self) {
        *lock(self.0) -= 1;
    }
}

fn lock<T>(m: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

pub fn text(msg: &[u8], n: u32) -> String {
    field(msg, n).map_or(String::new(), |f| f.str().to_string())
}

pub fn int(msg: &[u8], n: u32) -> i64 {
    field(msg, n).map_or(0, |f| f.int())
}

fn all(msg: &[u8], n: u32) -> impl Iterator<Item = &[u8]> {
    Fields(msg).filter(move |(i, _)| *i == n).map(|(_, f)| f.bytes())
}

fn strings(msg: &[u8], n: u32) -> Vec<String> {
    all(msg, n).map(|b| String::from_utf8_lossy(b).into_owned()).collect()
}

/// A protocol diagnostic.
pub fn diagnostic(error: bool, summary: &str, detail: &str) -> Msg {
    Msg::new().int(1, if error { 1 } else { 2 }).str(2, summary).str(3, detail)
}

pub fn diagnostics(mut out: Msg, at: u32, diags: &[Diag]) -> Msg {
    for d in diags {
        let mut m = diagnostic(d.error, &d.summary, &d.detail);
        let place = |r: crate::hcl::Range| {
            let src = crate::hcl::source(r.file)?;
            if src.name.is_empty() && src.text.is_empty() {
                return Some(Msg::new().msg(2, &[]).msg(3, &[]));
            }
            let pos = |at: u32| {
                let (line, column) = crate::hcl::line_col(&src.text, at);
                Msg::new().int(1, i64::from(at)).int(2, line as i64).int(3, column as i64)
            };
            // What is missing from a block is pointed out just before its brace.
            let end = if src.text.get(r.start as usize..r.end as usize) == Some("{") { r.start } else { r.end };
            Some(Msg::new().str(1, &src.name).msg(2, &pos(r.start).0).msg(3, &pos(end).0))
        };
        if let Some(p) = d.range.and_then(place) {
            m = m.msg(4, &p.0);
        }
        if let Some(p) = d.around.and_then(place) {
            m = m.msg(5, &p.0);
        }
        out = out.msg(at, &m.0);
    }
    out
}

fn package_msg(source: &str, version: &str, hashes: &[String]) -> Msg {
    hashes.iter().fold(Msg::new().str(1, source).str(2, version), |m, h| m.str(3, h))
}

/// A single exact version, with the messages go-versions gives for anything else.
fn exact_version(s: &str) -> Result<Version, String> {
    let t = s.trim();
    if t.is_empty() {
        return Err("empty specification".into());
    }
    let op: String = s.chars().take_while(|c| "<>=!~^".contains(*c)).collect();
    if matches!(&*op, ">" | ">=" | "<" | "<=" | "!" | "!=" | "~>" | "^" | "~") {
        return Err(format!("can't use constraint operator {}; an exact version is required", crate::value::go_quote(&op)));
    }
    if !op.is_empty() {
        return Err(format!("invalid sequence {} at start of specification", crate::value::go_quote(&op)));
    }
    if s.starts_with(char::is_whitespace) {
        return Err("extraneous spaces at start of specification".into());
    }
    if s.ends_with(char::is_whitespace) {
        return Err("extraneous spaces at end of specification".into());
    }
    if s.starts_with('v') {
        return Err("a \"v\" prefix should not be used".into());
    }
    let core = &s[..s.find(['-', '+']).unwrap_or(s.len())];
    let parts: Vec<&str> = core.split('.').collect();
    for (i, p) in parts.iter().enumerate() {
        if matches!(*p, "*" | "x" | "X") {
            let which = ["major", "minor", "patch"].get(i).copied().unwrap_or("patch");
            return Err(format!("can't use wildcard for {which} number; an exact version is required"));
        }
    }
    if parts.len() > 3 {
        return Err("too many numbered portions; only three are allowed (major, minor, patch)".into());
    }
    Version::parse(s).ok_or_else(|| "invalid specification; required format is three positive integers separated by periods".into())
}

fn platform(s: &str) -> Result<(String, String), String> {
    let mut parts = s.split('_');
    match (parts.next(), parts.next(), parts.next()) {
        (Some(os), Some(arch), None) if !os.is_empty() && !arch.is_empty() => Ok((os.into(), arch.into())),
        _ => Err("must be two words separated by an underscore".into()),
    }
}

fn host_platform() -> (String, String) {
    let (os, arch) = registry::platform();
    (os.into(), arch.into())
}

impl Cache {
    pub(super) fn package(&self, a: &ProviderAddr, v: &Version) -> PathBuf {
        registry::package_dir_for(&self.dir, a, v, (&self.platform.0, &self.platform.1))
    }

    /// Every provider package in the directory, for this platform.
    fn available(&self) -> Vec<(ProviderAddr, Version, PathBuf)> {
        let mut out = Vec::new();
        let names = |p: &Path| -> Vec<String> {
            let mut all: Vec<String> = std::fs::read_dir(p).into_iter().flatten().flatten().map(|e| e.file_name().to_string_lossy().into_owned()).collect();
            all.sort();
            all
        };
        for host in names(&self.dir) {
            for namespace in names(&self.dir.join(&host)) {
                for name in names(&self.dir.join(&host).join(&namespace)) {
                    for v in names(&self.dir.join(&host).join(&namespace).join(&name)) {
                        let Some(version) = Version::parse(&v) else { continue };
                        let a = ProviderAddr { host: host.clone(), namespace: namespace.clone(), name: name.clone() };
                        let dir = self.package(&a, &version);
                        if dir.is_dir() {
                            out.push((a, version, dir));
                        }
                    }
                }
            }
        }
        out
    }
}

impl Services {
    pub fn object(&self, handle: i64) -> Option<Object> {
        lock(&self.handles).1.get(&handle).cloned()
    }

    pub fn keep(&self, o: Object) -> i64 {
        let mut h = lock(&self.handles);
        h.0 += 1;
        let n = h.0;
        h.1.insert(n, o);
        n
    }

    pub fn bundle(&self, h: i64) -> Result<Arc<Bundle>, Status> {
        match lock(&self.handles).1.get(&h) {
            Some(Object::Bundle(b)) => Ok(b.clone()),
            _ => Err(Status::invalid("invalid source bundle handle")),
        }
    }

    pub(super) fn locks(&self, h: i64) -> Result<Arc<Locks>, Status> {
        match lock(&self.handles).1.get(&h) {
            Some(Object::Locks(l)) => Ok(l.clone()),
            _ => Err(Status::invalid("invalid dependency locks handle")),
        }
    }

    pub(super) fn long(&self) -> Running<'_> {
        let mut n = lock(&self.running);
        if *n == 0 {
            crate::core::STOP.store(false, std::sync::atomic::Ordering::Relaxed);
        }
        *n += 1;
        Running(&self.running)
    }

    pub(super) fn cache(&self, h: i64) -> Option<Arc<Cache>> {
        match lock(&self.handles).1.get(&h) {
            Some(Object::Cache(c)) => Some(c.clone()),
            _ => None,
        }
    }

    pub fn close(&self, h: i64, kind: fn(&Object) -> bool, wrong: &str) -> Result<Msg, Status> {
        let mut t = lock(&self.handles);
        if !t.1.get(&h).is_some_and(kind) {
            return Err(Status::invalid(wrong));
        }
        if t.1.values().any(|o| matches!(o, Object::Config(c) if c.bundle == h)) {
            return Err(Status::invalid("handle is in use by another open handle"));
        }
        t.1.remove(&h);
        Ok(Msg::new())
    }

    pub fn call(&self, service: &str, method: &str, msg: &[u8], send: &mut Send) -> Result<(), Status> {
        let unknown = || Status { code: 12, message: format!("unknown method {method} for service {service}") };
        let reply = match service {
            "grpc.health.v1.Health" if method == "Check" => Msg::new().int(1, 1),
            "plugin.GRPCController" if method == "Shutdown" => Msg::new(),
            "terraform1.setup.Setup" => self.setup(method, msg).ok_or_else(unknown)??,
            "terraform1.dependencies.Dependencies" | "terraform1.packages.Packages" | "terraform1.stacks.Stacks" if !*lock(&self.ready) => {
                return Err(Status { code: 14, message: "must call Setup.Handshake first".into() });
            }
            "terraform1.dependencies.Dependencies" => {
                if method == "BuildProviderPluginCache" {
                    return self.build_cache(msg, send);
                }
                self.dependencies(method, msg).ok_or_else(unknown)??
            }
            "terraform1.stacks.Stacks" => return self.stacks(method, msg, send),
            "terraform1.packages.Packages" => self.packages(method, msg).ok_or_else(unknown)??,
            _ => return Err(Status { code: 12, message: format!("unknown service {service}") }),
        };
        send(reply);
        Ok(())
    }

    fn setup(&self, method: &str, msg: &[u8]) -> Option<Result<Msg, Status>> {
        Some(match method {
            "Handshake" => {
                let mut ready = lock(&self.ready);
                if *ready {
                    return Some(Err(Status::precondition("handshake already completed")));
                }
                // Credentials given here count like ones from the environment.
                for entry in field(msg, 2).into_iter().flat_map(|c| all(c.bytes(), 1)) {
                    let host = text(entry, 1);
                    let token = field(entry, 2).map_or(String::new(), |c| text(c.bytes(), 1));
                    if !host.is_empty() && !host.contains(['=', '\0']) && !token.contains('\0') {
                        std::env::set_var(format!("TF_TOKEN_{}", host.replace('-', "__").replace('.', "_")), token);
                    }
                }
                *ready = true;
                Ok(Msg::new().msg(2, &[]))
            }
            "Stop" => {
                if *lock(&self.running) > 0 {
                    crate::core::STOP.store(true, std::sync::atomic::Ordering::Relaxed);
                }
                Ok(Msg::new())
            }
            _ => return None,
        })
    }

    fn dependencies(&self, method: &str, msg: &[u8]) -> Option<Result<Msg, Status>> {
        Some(match method {
            "OpenSourceBundle" => {
                let local = text(msg, 1);
                let local = if local.is_empty() { ".".into() } else { local };
                Bundle::open(Path::new(&local)).map(|b| Msg::new().int(1, self.keep(Object::Bundle(Arc::new(b))))).map_err(Status::unknown)
            }
            "CloseSourceBundle" => self.close(int(msg, 1), |o| matches!(o, Object::Bundle(_)), "unknown handle"),
            "OpenDependencyLockFile" => self.open_lock_file(msg),
            "CreateDependencyLocks" => self.create_locks(msg),
            "CloseDependencyLocks" => self.close(int(msg, 1), |o| matches!(o, Object::Locks(_)), "invalid dependency locks handle"),
            "GetLockedProviderDependencies" => self.locks(int(msg, 1)).map(|locks| {
                let mut all: Vec<(String, &Lock)> = locks.iter().map(|(a, l)| (a.to_string(), l)).collect();
                all.sort_by(|a, b| a.0.cmp(&b.0));
                all.into_iter().fold(Msg::new(), |m, (a, l)| {
                    let hashes: Vec<String> = l.hashes.iter().filter(|h| h.starts_with("h1:") || h.starts_with("zh:")).cloned().collect();
                    m.msg(1, &package_msg(&a, &l.version.to_string(), &hashes).0)
                })
            }),
            "OpenProviderPluginCache" => self.cache_at(&text(msg, 1), &text(msg, 2)).map(|c| Msg::new().int(1, self.keep(Object::Cache(Arc::new(c))))),
            "CloseProviderPluginCache" => self.close(int(msg, 1), |o| matches!(o, Object::Cache(_)), "invalid provider plugin cache handle"),
            "GetCachedProviders" => self.cache(int(msg, 1)).ok_or_else(|| Status::invalid("invalid provider plugin cache handle")).map(|c| {
                c.available().into_iter().fold(Msg::new(), |m, (a, v, dir)| {
                    let hashes: Vec<String> = registry::hash_dir(&dir).ok().into_iter().collect();
                    m.msg(1, &package_msg(&a.to_string(), &v.to_string(), &hashes).0)
                })
            }),
            "GetBuiltInProviders" => Ok(Msg::new().msg(1, &package_msg("terraform.io/builtin/terraform", "", &[]).0)),
            "GetProviderSchema" => self.provider_schema(msg),
            _ => return None,
        })
    }

    fn cache_at(&self, dir: &str, target: &str) -> Result<Cache, Status> {
        let platform = match target {
            "" => host_platform(),
            p => platform(p).map_err(|e| Status::invalid(format!("invalid overridden platform name {}: {e}", crate::value::go_quote(p))))?,
        };
        Ok(Cache { dir: std::path::absolute(dir).unwrap_or_else(|_| dir.into()), platform })
    }

    fn open_lock_file(&self, msg: &[u8]) -> Result<Msg, Status> {
        let bundle = self.bundle(int(msg, 1))?;
        let address = field(msg, 2).map(|f| f.bytes()).unwrap_or(&[]);
        let path = bundle.locate(&text(address, 1), &text(address, 2)).map_err(|e| Status::invalid(format!("specified lock file is not available: {e}")))?;
        let content = std::fs::read_to_string(&path).map_err(|_| format!("The configuration file {} could not be read.", crate::value::go_quote(&path.display().to_string())));
        match content {
            Ok(t) => {
                let (locks, diags) = registry::parse_locks(&t);
                if diags.iter().any(|d| d.error) {
                    return Ok(diagnostics(Msg::new(), 2, &diags));
                }
                Ok(diagnostics(Msg::new().int(1, self.keep(Object::Locks(Arc::new(locks)))), 2, &diags))
            }
            Err(e) => Ok(Msg::new().msg(2, &diagnostic(true, "Failed to read file", &e).0)),
        }
    }

    fn create_locks(&self, msg: &[u8]) -> Result<Msg, Status> {
        let mut locks = Locks::new();
        let quote = crate::value::go_quote;
        for p in all(msg, 1) {
            let (source, version, hashes) = (text(p, 1), text(p, 2), strings(p, 3));
            let addr = ProviderAddr::source(&source).map_err(|_| Status::invalid(format!("invalid provider source string {}", quote(&source))))?;
            let name = addr.display();
            let parsed = exact_version(&version).map_err(|e| Status::invalid(format!("invalid version {} for {}: {e}", quote(&version), quote(&name))))?;
            if let Some(bad) = hashes.iter().find(|h| !h.contains(':')) {
                return Err(Status::invalid(format!("invalid hash {} for {}: hash string must start with a scheme keyword followed by a colon", quote(bad), quote(&name))));
            }
            if locks.contains_key(&addr) {
                return Err(Status::invalid(format!("duplicate entry for provider {}", quote(&name))));
            }
            if addr.is_builtin() || addr.is_legacy() {
                return Err(Status::invalid(format!("provider {} does not support dependency locking", quote(&name))));
            }
            locks.insert(addr, Lock { version: parsed, constraints: String::new(), hashes: hashes.into_iter().collect() });
        }
        Ok(Msg::new().int(1, self.keep(Object::Locks(Arc::new(locks)))))
    }

    /// Installs the locked providers into a directory, reporting as it goes.
    fn build_cache(&self, msg: &[u8], send: &mut Send) -> Result<(), Status> {
        let locks = self.locks(int(msg, 2))?;
        // Methods are tried in the order given.
        let mut methods: Vec<(u32, String)> = Vec::new();
        for m in all(msg, 3) {
            let Some((n, f)) = Fields(m).find(|(n, _)| matches!(n, 1..=3)) else {
                return Err(Status::internal("unsupported installation method source type <nil>"));
            };
            if field(m, 4).is_some() || field(m, 5).is_some() {
                return Err(Status::invalid("include/exclude for installation methods is not yet implemented"));
            }
            methods.push((n, if n == 1 { String::new() } else { f.str().to_string() }));
        }
        let cache = self.cache_at(&text(msg, 1), &text(msg, 4))?;
        let target = (cache.platform.0.clone(), cache.platform.1.clone());
        let pair = |a: &str, b: &str| Msg::new().str(1, a).str(2, b);
        let pending = locks.keys().fold(Msg::new(), |m, a| m.msg(1, &pair(&a.display(), "").0));
        send(Msg::new().msg(1, &pending.0));
        let http = Http::new();
        for (addr, l) in locks.iter() {
            let (name, version) = (addr.display(), l.version.to_string());
            let dest = cache.package(addr, &l.version);
            let matches = |dir: &Path| registry::hash_dir(dir).is_ok_and(|h| l.hashes.is_empty() || l.hashes.contains(&h));
            if !l.hashes.is_empty() && dest.is_dir() && matches(&dest) {
                send(Msg::new().msg(2, &pair(&name, &version).0));
                continue;
            }
            send(Msg::new().msg(4, &pair(&name, "").0));
            let mut found = Err("no installation method is available".to_string());
            for (kind, place) in &methods {
                found = match kind {
                    1 => registry::package(&http, addr, &l.version, (&target.0, &target.1)),
                    2 => {
                        let zip = Path::new(place).join(&addr.host).join(&addr.namespace).join(&addr.name).join(registry::packed_name(addr, &l.version, (&target.0, &target.1)));
                        let dir = std::path::absolute(registry::package_dir_for(Path::new(place), addr, &l.version, (&target.0, &target.1))).unwrap_or_default();
                        let none = registry::Installed { auth: String::new(), hashes: BTreeSet::new() };
                        if let Ok(data) = std::fs::read(&zip) {
                            Ok((registry::Package::Zip(data), none))
                        } else if dir.is_dir() {
                            Ok((registry::Package::Dir(dir), none))
                        } else {
                            Err(format!("the previously-selected version {version} is no longer available"))
                        }
                    }
                    _ => network_package(&http, place, addr, &l.version, (&target.0, &target.1)),
                };
                if found.is_ok() {
                    break;
                }
            }
            let failed = |summary: &str, detail: String| Msg::new().msg(9, &diagnostic(true, summary, &detail).0);
            let (package, info) = match found {
                Ok(p) => p,
                Err(e) => {
                    send(failed("Provider is unavailable", format!("Failed to query for provider {name}: {e}.")));
                    continue;
                }
            };
            send(Msg::new().msg(5, &pair(&name, &version).0));
            let location = match &package {
                registry::Package::Dir(d) => d.display().to_string(),
                registry::Package::Zip(_) => registry::packed_name(addr, &l.version, (&target.0, &target.1)),
            };
            send(Msg::new().msg(7, &Msg::new().msg(1, &pair(&name, &version).0).str(2, &location).0));
            let installed = match &package {
                registry::Package::Zip(z) => registry::install_locked(&dest, |d| registry::unzip(z, d)),
                registry::Package::Dir(d) => registry::link_package(d, &dest),
            };
            let installed = installed.and_then(|()| if matches(&dest) { Ok(()) } else { Err(format!("the local package for {name} {version} doesn't match any of the checksums previously recorded in the dependency lock file")) });
            if let Err(e) = installed {
                let _ = std::fs::remove_dir_all(&dest);
                send(failed("Failed to fetch provider package", format!("Failed to fetch provider {name} v{version}: {e}.")));
                continue;
            }
            // "signed by HashiCorp, key ID …" is how a signature is described.
            let key = info.auth.split_once(", key ID ").map_or("", |a| a.1);
            let official = info.auth.starts_with("signed by HashiCorp");
            let done = Msg::new().msg(1, &pair(&name, &version).0).int(2, if official { 2 } else { 0 }).str(3, key);
            send(Msg::new().msg(8, &done.0));
        }
        Ok(())
    }

    fn provider_schema(&self, msg: &[u8]) -> Result<Msg, Status> {
        let (source, version, handle) = (text(msg, 1), text(msg, 2), int(msg, 3));
        let cache = if handle != 0 { Some(self.cache(handle).ok_or_else(|| Status::invalid("invalid provider cache handle"))?) } else { None };
        let addr = ProviderAddr::source(&source).map_err(|_| Status::invalid("invalid provider source address syntax"))?;
        let version = match version.as_str() {
            "" => None,
            _ if addr.is_builtin() => return Err(Status::invalid("can't specify version for built-in provider")),
            v => Some(exact_version(v).map_err(|e| Status::invalid(format!("invalid provider version string: {e}")))?),
        };
        let raw = if addr.is_builtin() {
            if addr.name != "terraform" {
                return Err(Status::internal(format!("this version of Terraform does not support provider {addr}")));
            }
            return Ok(Msg::new().msg(1, &builtin_schema().0));
        } else {
            let cache = cache.ok_or_else(|| Status::invalid("provider cache handle is required for non-builtin provider"))?;
            let missing = || Status::internal(format!("provider cache does not include {addr} v{}", version.as_ref().map_or("0.0.0".into(), |v| v.to_string())));
            let v = version.as_ref().ok_or_else(missing)?;
            let exe = registry::executable(&cache.package(&addr, v), &addr).ok_or_else(missing)?;
            let launch = |e: String| Status::internal(format!("failed to launch provider plugin: {e}"));
            let plugin = Plugin::launch(&exe).map_err(launch)?;
            plugin.call("GetSchema", &[]).or_else(|_| plugin.call("GetProviderSchema", &[])).map_err(Status::internal)?
        };
        Ok(Msg::new().msg(1, &provider_schema_msg(&raw).0))
    }

    fn packages(&self, method: &str, msg: &[u8]) -> Option<Result<Msg, Status>> {
        let http = Http::new();
        Some(Ok(match method {
            "ProviderPackageVersions" => {
                let addr = match ProviderAddr::source(&text(msg, 1)) {
                    Ok(a) => a,
                    Err((summary, detail)) => return Some(Ok(Msg::new().msg(2, &diagnostic(true, &summary, &detail).0))),
                };
                match registry::versions(&http, &addr) {
                    Ok(all) => all.iter().fold(Msg::new(), |m, v| m.str(1, &v.to_string())),
                    Err(e) => {
                        let detail = format!("Could not retrieve the list of available versions for provider {}: {}.", addr.display(), e.text(&addr));
                        Msg::new().msg(2, &diagnostic(true, "Failed to query available provider packages", &detail).0)
                    }
                }
            }
            "FetchProviderPackage" => fetch_provider(&http, msg),
            "ModulePackageVersions" | "ModulePackageSourceAddr" => module_registry(&http, method, msg),
            "FetchModulePackage" => {
                let (dir, url) = (text(msg, 1), text(msg, 2));
                match crate::getter::download(&http, &url, Path::new(&dir)) {
                    Ok(()) => Msg::new(),
                    Err(e) => {
                        let e = if e.starts_with("invalid source address") { format!("invalid source string: {url}") } else { e };
                        Msg::new().msg(1, &diagnostic(true, "Failed to download module package", &format!("Could not download provider from {url}: {e}.")).0)
                    }
                }
            }
            _ => return None,
        }))
    }
}

/// A package from a network mirror.
fn network_package(http: &Http, base: &str, addr: &ProviderAddr, v: &Version, (os, arch): (&str, &str)) -> Result<(registry::Package, registry::Installed), String> {
    let base = format!("{}/{}/{}/{}/", base.trim_end_matches('/'), addr.host, addr.namespace, addr.name);
    let list = http.json(&format!("{base}{v}.json"))?;
    let entry = list.get("archives").and_then(|a| a.get(&format!("{os}_{arch}"))).ok_or_else(|| format!("the mirror does not have {os}_{arch}"))?;
    let url = entry.get("url").and_then(Json::as_str).ok_or("the mirror names no download location")?;
    let data = http.get(&registry::absolute(url, &format!("{base}{v}.json")), 1 << 30)?;
    let hashes = entry.get("hashes").map(Json::as_arr).unwrap_or(&[]).iter().filter_map(|h| h.as_str().map(String::from)).collect();
    Ok((registry::Package::Zip(data), registry::Installed { auth: String::new(), hashes }))
}

fn fetch_provider(http: &Http, msg: &[u8]) -> Msg {
    let (cache, source, version, platforms, hashes) = (text(msg, 1), text(msg, 2), text(msg, 3), strings(msg, 4), strings(msg, 5));
    let v = match exact_version(&version) {
        Ok(v) => v,
        Err(e) => return Msg::new().msg(2, &diagnostic(true, "Invalid platform", &format!("The requested version {version} is invalid: {e}.")).0),
    };
    let addr = match ProviderAddr::source(&source) {
        Ok(a) => a,
        Err((summary, detail)) => return Msg::new().msg(2, &diagnostic(true, &summary, &detail).0),
    };
    let mut out = Msg::new();
    let allowed: BTreeSet<String> = hashes.into_iter().collect();
    for wanted in platforms {
        let failed = |summary: &str, detail: String| Msg::new().msg(2, &diagnostic(true, summary, &detail).0);
        let result = (|| -> Result<Msg, Msg> {
            let target = platform(&wanted).map_err(|e| failed("Invalid platform", format!("The requested platform {wanted} is invalid: {e}.")))?;
            let name = addr.display();
            let (package, info) = registry::package(http, &addr, &v, (&target.0, &target.1))
                .map_err(|e| {
                    let e = if e.ends_with("HTTP status 404.") || e.ends_with("HTTP status 404") { format!("provider {addr} {v} is not available for {wanted}") } else { e };
                    failed("Failed to query provider package metadata", format!("Could not retrieve package metadata for provider {name}@{v} for {wanted}: {e}."))
                })?;
            let download = |e: String| failed("Failed to download provider package", format!("Could not download provider {name}@{v} for {wanted}: {e}."));
            let dest = registry::package_dir_for(Path::new(&cache), &addr, &v, (&target.0, &target.1));
            let zip_hash = match &package {
                registry::Package::Zip(z) => {
                    registry::install_locked(&dest, |d| registry::unzip(z, d)).map_err(download)?;
                    Some(format!("zh:{}", registry::hex(&<sha2::Sha256 as sha2::Digest>::digest(z))))
                }
                registry::Package::Dir(d) => {
                    registry::link_package(d, &dest).map_err(download)?;
                    None
                }
            };
            let h1 = registry::hash_dir(&dest).map_err(|e| failed("Failed to hash provider package", format!("Could not hash provider {name}@{v} for {wanted}: {e}.")))?;
            if !allowed.is_empty() && !allowed.contains(&h1) && !zip_hash.as_ref().is_some_and(|z| allowed.contains(z)) {
                let _ = std::fs::remove_dir_all(&dest);
                return Err(download("the package does not match any of the given checksums".into()));
            }
            // Only a signature vouches for the publisher's other checksums.
            let mut all: Vec<String> = if info.auth.contains(", key ID ") { info.hashes.into_iter().chain(zip_hash).collect::<BTreeSet<_>>().into_iter().collect() } else { Vec::new() };
            all.push(h1);
            Ok(Msg::new().msg(1, &package_msg(&source, &version, &all).0))
        })();
        out = out.msg(1, &result.unwrap_or_else(|e| e).0);
    }
    out
}

/// Whether a registry answered that it has no such thing.
fn missing(error: &str) -> bool {
    error.trim_end_matches('.').ends_with("404")
}

fn module_registry(http: &Http, method: &str, msg: &[u8]) -> Msg {
    let source = text(msg, if method == "ModulePackageVersions" { 2 } else { 1 });
    let at = 2;
    let Some((host, id)) = crate::modules::registry_address(&source) else {
        return Msg::new().msg(at, &diagnostic(true, "Invalid module source", &format!("Module source {source} is invalid: not a valid registry module source.")).0);
    };
    let shown = if host == crate::registry::DEFAULT_HOST { id.clone() } else { format!("{host}/{id}") };
    let base = http.service(&host, "modules.v1");
    if method == "ModulePackageVersions" {
        match base.and_then(|b| http.json(&format!("{b}{id}/versions"))) {
            Ok(j) => {
                let modules = j.get("modules").map(Json::as_arr).unwrap_or(&[]);
                modules.iter().flat_map(|m| m.get("versions").map(Json::as_arr).unwrap_or(&[])).filter_map(|v| v.get("version").and_then(Json::as_str)).fold(Msg::new(), |m, v| m.str(1, v))
            }
            Err(e) => {
                let e = if missing(&e) { format!("module {shown} not found") } else { e };
                Msg::new().msg(2, &diagnostic(true, "Failed to query available module packages", &format!("Could not retrieve the list of available modules for module {shown}: {e}.")).0)
            }
        }
    } else {
        let version = text(msg, 2);
        let place = base.and_then(|b| {
            let url = format!("{b}{id}/{version}/download");
            http.header(&url, "X-Terraform-Get").and_then(|h| h.ok_or(format!("{url}: the registry named no download location"))).map(|p| registry::absolute(&p, &url))
        });
        match place {
            Ok(p) => Msg::new().str(1, &p),
            Err(e) => {
                let e = if missing(&e) { format!("module {} version {} not found", crate::value::go_quote(&shown), crate::value::go_quote(&version)) } else { e };
                Msg::new().msg(2, &diagnostic(true, "Failed to query module package metadata", &format!("Could not retrieve package metadata for provider {shown} at {version}: {e}.")).0)
            }
        }
    }
}

// ---- Provider schemas ----

/// Re-encodes a documentation string, if there is any.
fn docs(out: Msg, at: u32, text: &str, kind: i64) -> Msg {
    if text.is_empty() {
        return out;
    }
    let m = Msg::new().str(1, text);
    out.msg(at, &if kind == 0 { m.0 } else { m.int(2, kind).0 })
}

fn flag(out: Msg, at: u32, on: bool) -> Msg {
    if on { out.int(at, 1) } else { out }
}

/// Entries of a repeated field, sorted by the name in their first field.
fn by_name(msg: &[u8], n: u32) -> Vec<&[u8]> {
    let mut out: Vec<&[u8]> = all(msg, n).collect();
    out.sort_by_key(|e| field(e, 1).map_or("", |f| f.str()));
    out
}

fn attribute(a: &[u8]) -> Msg {
    let mut out = Msg::new().str(1, &text(a, 1));
    let nested = field(a, 10).map(|f| f.bytes()).filter(|_| field(a, 2).is_none());
    if nested.is_none() {
        out = out.bytes(2, field(a, 2).map_or(&[], |f| f.bytes()));
    }
    out = docs(out, 3, &text(a, 3), int(a, 8));
    for (n, at) in [(4, 4), (5, 5), (6, 6), (7, 7), (9, 8)] {
        out = flag(out, at, int(a, n) != 0);
    }
    if let Some(o) = nested {
        let object = by_name(o, 1).into_iter().fold(Msg::new(), |m, a| m.msg(1, &attribute(a).0));
        out = out.msg(10, &object.int(3, int(o, 3)).0);
    }
    out
}

fn block(b: &[u8]) -> Msg {
    let mut out = by_name(b, 2).into_iter().fold(Msg::new(), |m, a| m.msg(1, &attribute(a).0));
    for n in by_name(b, 3) {
        let inner = block(field(n, 2).map_or(&[], |f| f.bytes()));
        out = out.msg(2, &Msg::new().str(1, &text(n, 1)).msg(2, &inner.0).int(3, int(n, 3)).0);
    }
    flag(docs(out, 3, &text(b, 4), int(b, 5)), 4, int(b, 6) != 0)
}

/// `dependencies.Schema` from a `tfplugin` one.
fn element(schema: &[u8]) -> Msg {
    Msg::new().msg(1, &block(field(schema, 2).map_or(&[], |f| f.bytes())).0)
}

/// `dependencies.ProviderSchema` from a `GetProviderSchema` response.
fn provider_schema_msg(raw: &[u8]) -> Msg {
    let mut out = Msg::new().msg(1, &element(field(raw, 1).map_or(&[], |f| f.bytes())).0);
    let value = |e: &[u8]| field(e, 2).map_or(&[][..], |f| f.bytes()).to_vec();
    for (from, to) in [(2, 2), (3, 3), (11, 4)] {
        for e in by_name(raw, from) {
            let v = value(e);
            let v = if from == 11 { Msg::new().msg(1, &element(field(&v, 1).map_or(&[], |f| f.bytes())).0) } else { element(&v) };
            out = out.msg(to, &Msg::new().str(1, &text(e, 1)).msg(2, &v.0).0);
        }
    }
    out
}

fn builtin_block(data: bool, kind: &str) -> Option<Msg> {
    let schema = crate::provider::builtin_schema(&(data, kind.into()))?;
    Some(Msg::new().msg(1, &schema_block(&schema, kind == "terraform_remote_state").0))
}

fn schema_attribute(name: &str, a: &crate::schema::Attr, documented: bool) -> Msg {
    let mut out = Msg::new().str(1, name).bytes(2, a.ty.to_json().compact().as_bytes());
    let doc = match name {
        "backend" => "The remote backend to use, e.g. `remote` or `http`.",
        "config" => "The configuration of the remote backend. Although this is optional, most backends require some configuration.\n\nThe object can use any arguments that would be valid in the equivalent `terraform { backend \"<TYPE>\" { ... } }` block.",
        "defaults" => "Default values for outputs, in case the state file is empty or lacks a required output.",
        "outputs" => "An object containing every root-level output in the remote state.",
        "workspace" => "The Terraform workspace to use, if the backend supports workspaces.",
        _ => "",
    };
    if documented {
        out = docs(out, 3, doc, 1);
    }
    for (at, on) in [(4, a.required), (5, a.optional), (6, a.computed), (7, a.sensitive), (8, a.deprecated.is_some())] {
        out = flag(out, at, on);
    }
    out
}

fn schema_block(b: &crate::schema::Block, documented: bool) -> Msg {
    let mut out = b.attrs.iter().fold(Msg::new(), |m, (n, a)| m.msg(1, &schema_attribute(n, a, documented).0));
    for (name, n) in &b.blocks {
        // Only single nested blocks occur in the built-in provider.
        out = out.msg(2, &Msg::new().str(1, name).msg(2, &schema_block(&n.block, documented).0).int(3, 1).0);
    }
    out
}

fn builtin_schema() -> Msg {
    let entry = |name: &str, s: Msg| Msg::new().str(1, name).msg(2, &s.0);
    let mut out = Msg::new().msg(1, &Msg::new().msg(1, &[]).0);
    for (field, data, kind) in [(2, false, "terraform_data"), (3, true, "terraform_remote_state")] {
        if let Some(s) = builtin_block(data, kind) {
            out = out.msg(field, &entry(kind, s).0);
        }
    }
    out
}
