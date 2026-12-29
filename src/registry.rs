//! Provider addresses, registry downloads, installation and the lock file.

use crate::diag::{Diag, Diags};
use crate::cliconf::{self, Method, Via};
use crate::hcl::{self, Ek};
use crate::json::Json;
use crate::pgp;
use crate::value::go_quote;
use crate::version::{Constraint, Version};
use base64::Engine;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::Duration;

pub const DEFAULT_HOST: &str = "registry.terraform.io";
/// C874 011F 0AB4 0511 0D02 1055 3436 5D94 72D7 468F
const HASHICORP_KEY: [u8; 20] = [
    0xc8, 0x74, 0x01, 0x1f, 0x0a, 0xb4, 0x05, 0x11, 0x0d, 0x02, 0x10, 0x55, 0x34, 0x36, 0x5d, 0x94,
    0x72, 0xd7, 0x46, 0x8f,
];

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProviderAddr {
    pub host: String,
    pub namespace: String,
    pub name: String,
}

/// The normal form of a provider's name.
pub fn provider_part(s: &str) -> Result<String, &'static str> {
    address_part(s, false).ok_or(match s {
        "" => "must have at least one character",
        _ if s.contains('.') => "dots are not allowed",
        _ if s.contains("--") => "cannot use multiple consecutive dashes",
        _ => "must contain only letters, digits, and dashes, and may not use leading or trailing dashes",
    })
}

fn namespace_part(s: &str) -> Result<String, &'static str> {
    address_part(s, true).ok_or(match s {
        "" => "must have at least one character",
        _ if s.contains('.') => "dots are not allowed",
        _ if s.contains("--") => "cannot use multiple consecutive dashes",
        _ => "must contain only letters, digits, dashes, and underscores, and may not use leading or trailing dashes or underscores",
    })
}

fn address_part(s: &str, underscores: bool) -> Option<String> {
    let edge = |c: char| c.is_alphanumeric();
    let ok = s.chars().all(|c| c.is_alphanumeric() || c == '-' || (underscores && c == '_'));
    (ok && !s.contains("--") && s.starts_with(edge) && s.ends_with(edge)).then(|| s.to_lowercase())
}

impl ProviderAddr {
    /// Reads the source address of a requirement. An error consists of its
    /// title and details.
    pub fn source(s: &str) -> Result<ProviderAddr, (String, String)> {
        let bad = |what: &str, d: String| Err((format!("Invalid provider {what}"), d));
        let mut parts: Vec<&str> = s.split('/').collect();
        if parts.len() > 3 || parts.contains(&"") {
            return bad("source string", "The \"source\" attribute must be in the format \"[hostname/][namespace/]name\"".into());
        }
        let given = parts.pop().unwrap_or("");
        let name = match provider_part(given) {
            Ok(n) => n,
            Err(m) => return bad("type", format!("Invalid provider type {} in source {}: {m}\"", go_quote(given), go_quote(s))),
        };
        let namespace = match parts.pop() {
            None => "hashicorp".into(),
            Some("-") if parts.first().is_some_and(|h| *h != DEFAULT_HOST) => return bad("namespace", format!("The legacy provider namespace \"-\" can be used only with hostname {DEFAULT_HOST}.")),
            Some("-") => "-".into(),
            Some(n) => match namespace_part(n) {
                Ok(n) => n,
                Err(m) => return bad("namespace", format!("Invalid provider namespace \"\" in source {}: {m}\"", go_quote(s))),
            },
        };
        let host = parts.pop().unwrap_or(DEFAULT_HOST).to_lowercase();
        let host_ok = !host.starts_with(['.', '-']) && !host.contains("..") && host.chars().all(|c| c.is_alphanumeric() || matches!(c, '-' | '.' | ':'));
        if !host_ok {
            return bad("source hostname", format!("Invalid provider source hostname namespace \"\" in source {}: idna: disallowed rune\"", go_quote(s)));
        }
        let addr = ProviderAddr { host, namespace, name };
        if let (Some(rest), true) = (addr.name.strip_prefix("terraform-provider-"), s.contains('/')) {
            if provider_part(rest).is_ok() {
                let better = ProviderAddr { name: rest.into(), ..addr.clone() };
                return bad("type", format!("Provider source {} has a type with the prefix \"terraform-provider-\", which isn't valid. Although that prefix is often used in the names of version control repositories for Terraform providers, provider source strings should not include it.\n\nDid you mean {}?", go_quote(&addr.display()), go_quote(&better.display())));
            }
        }
        if addr.name.starts_with("terraform-") && s.contains('/') {
            return bad("type", format!("Provider source {} has a type with the prefix \"terraform-\", which isn't allowed because it would be redundant to name a Terraform provider with that prefix. If you are the author of this provider, rename it to not include the prefix.", go_quote(&addr.to_string())));
        }
        Ok(addr)
    }

    pub fn parse(s: &str) -> Result<ProviderAddr, String> {
        let parts: Vec<&str> = s.split('/').collect();
        let (host, ns, name) = match parts[..] {
            [n] => (DEFAULT_HOST, "hashicorp", n),
            [ns, n] => (DEFAULT_HOST, ns, n),
            [h, ns, n] => (h, ns, n),
            _ => return Err("The \"source\" attribute must be in the format \"[hostname/][namespace/]name\"".into()),
        };
        // Every part becomes a path segment, so nothing unusual may get in.
        let label = |p: &str| !p.is_empty() && !p.starts_with(['-', '.']) && p.chars().all(|c| c.is_alphanumeric() || matches!(c, '-' | '_'));
        let host_ok = !host.is_empty() && !host.starts_with('.') && !host.contains("..")
            && host.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '.' | ':'));
        // The namespace that state files older than 0.13 used.
        let old = ns == "-" && host.eq_ignore_ascii_case(DEFAULT_HOST);
        if !(label(ns) || old) || !label(name) || !host_ok {
            return Err(format!("Invalid provider source {}", go_quote(s)));
        }
        Ok(ProviderAddr { host: host.to_lowercase(), namespace: ns.to_lowercase(), name: name.to_lowercase() })
    }

    /// Recorded before providers had namespaces, so nobody knows which it is.
    pub fn is_legacy(&self) -> bool {
        self.namespace == "-"
    }

    pub fn is_builtin(&self) -> bool {
        self.host == "terraform.io" && self.namespace == "builtin"
    }

    /// Short form used in messages, without the default registry host.
    pub fn display(&self) -> String {
        if self.host == DEFAULT_HOST { format!("{}/{}", self.namespace, self.name) } else { self.to_string() }
    }
}

impl fmt::Display for ProviderAddr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}/{}", self.host, self.namespace, self.name)
    }
}

pub fn platform() -> (&'static str, &'static str) {
    let os = if cfg!(target_os = "macos") { "darwin" } else { std::env::consts::OS };
    let arch = match std::env::consts::ARCH {
        "x86_64" => "amd64",
        "aarch64" => "arm64",
        "x86" => "386",
        a => a,
    };
    (os, arch)
}

// ---- HTTP ----

const MAX_JSON: u64 = 32 << 20;
const MAX_PACKAGE: u64 = 2 << 30;

pub struct Http {
    agent: ureq::Agent,
    pub methods: Vec<Method>,
    /// Hosts that offer services for another host, whose token they accept.
    owners: Mutex<HashMap<String, String>>,
}

fn url_host(url: &str) -> &str {
    url.split_once("://").map_or("", |(_, r)| r.split(['/', '?', '#']).next().unwrap_or(""))
}

/// A whole number from the environment.
fn setting(k: &str) -> Option<u64> {
    std::env::var(k).ok()?.trim().parse().ok()
}

pub fn user_agent() -> String {
    let more = std::env::var("TF_APPEND_USER_AGENT").ok().map(|v| v.trim().to_string()).filter(|v| !v.is_empty() && v.chars().all(|c| !c.is_control()));
    format!("terraform-rs{}", more.map_or(String::new(), |m| format!(" {m}")))
}

impl Http {
    pub fn new() -> Http {
        let mut b = ureq::AgentBuilder::new()
            .timeout_connect(Duration::from_secs(10))
            .timeout_read(setting("TF_REGISTRY_CLIENT_TIMEOUT").filter(|n| *n > 0).map_or(Duration::from_secs(60), Duration::from_secs))
            .https_only(true)
            .user_agent(&user_agent());
        let proxy = ["HTTPS_PROXY", "https_proxy"].iter().find_map(|k| std::env::var(k).ok().filter(|v| !v.is_empty()));
        if let Some(p) = proxy.and_then(|p| ureq::Proxy::new(p).ok()) {
            b = b.proxy(p);
        }
        Http { agent: b.build(), methods: cliconf::get().methods.clone(), owners: Mutex::default() }
    }

    /// Adds the token configured for the host, if any. The client drops it
    /// again when redirected to another host.
    fn request(&self, method: &str, url: &str) -> ureq::Request {
        let r = self.agent.request(method, url);
        let host = url_host(url);
        let owner = self.owners.lock().ok().and_then(|o| o.get(host).cloned());
        match cliconf::get().token(owner.as_deref().unwrap_or(host)) {
            Some(t) => r.set("Authorization", &format!("Bearer {t}")),
            None => r,
        }
    }

    /// Fetches a URL, retrying transient failures with increasing delays.
    pub fn get(&self, url: &str, limit: u64) -> Result<Vec<u8>, String> {
        let mut delay = Duration::from_millis(500);
        let tries = setting("TF_REGISTRY_DISCOVERY_RETRY").map_or(6, |n| n.min(100) + 1);
        for attempt in 1.. {
            crate::log::event(crate::log::Level::Debug, || format!("GET {}", url.split('?').next().unwrap_or(url)));
            let failure = match self.request("GET", url).call() {
                Ok(r) => {
                    let mut out = Vec::new();
                    match r.into_reader().take(limit + 1).read_to_end(&mut out) {
                        Ok(_) if out.len() as u64 > limit => return Err(format!("{url}: response is too large")),
                        Ok(_) => return Ok(out),
                        Err(e) => e.to_string(),
                    }
                }
                Err(ureq::Error::Status(c, _)) if c < 500 && c != 429 => return Err(format!("{url}: HTTP status {c}")),
                Err(e) => e.to_string(),
            };
            if attempt >= tries {
                return Err(format!("{url}: {failure} (after {attempt} attempts)"));
            }
            std::thread::sleep(delay);
            delay = (delay * 2).min(Duration::from_secs(8));
        }
        unreachable!()
    }

    /// Reads one response header without retrying.
    pub fn header(&self, url: &str, name: &str) -> Result<Option<String>, String> {
        let r = self.request("GET", url).call().map_err(|e| format!("{url}: {e}"))?;
        Ok(r.header(name).map(String::from))
    }

    /// Fetches a page along with one of its response headers.
    pub fn page(&self, url: &str, name: &str) -> Result<(Option<String>, Vec<u8>), String> {
        let r = self.request("GET", url).call().map_err(|e| match e {
            ureq::Error::Status(c, _) => format!("bad response code: {c}"),
            e => e.to_string(),
        })?;
        let h = r.header(name).map(String::from);
        let mut out = Vec::new();
        r.into_reader().take(MAX_JSON).read_to_end(&mut out).map_err(|e| e.to_string())?;
        Ok((h, out))
    }

    pub fn json(&self, url: &str) -> Result<Json, String> {
        let b = self.get(url, MAX_JSON)?;
        Json::parse(std::str::from_utf8(&b).map_err(|e| e.to_string())?).map_err(|e| format!("{url}: {e}"))
    }

    /// Base URL of a registry service, found through service discovery.
    pub fn service(&self, host: &str, id: &str) -> Result<String, String> {
        let own = cliconf::get().hosts.get(&host.to_lowercase());
        if host == DEFAULT_HOST && id == "providers.v1" && own.is_none() {
            return Ok(format!("https://{host}/v1/providers/"));
        }
        let base = format!("https://{host}");
        let path = match own {
            Some(s) => s.get(id).cloned(),
            None => {
                let (svc, version) = id.split_once('.').unwrap_or((id, ""));
                let found = self.json(&format!("{base}/.well-known/terraform.json")).map_err(|e| match e.ends_with("HTTP status 404") {
                    true => format!("host does not provide a {svc} service"),
                    false => e,
                })?;
                if found.get(id).and_then(Json::as_str).is_none() && found.as_obj().iter().any(|(k, _)| k.split_once('.').is_some_and(|(s, _)| s == svc)) {
                    return Err(format!("host {host} does not support {svc} version {version}"));
                }
                found.get(id).and_then(Json::as_str).map(String::from)
            }
        };
        let Some(path) = path else {
            let (svc, version) = id.split_once('.').unwrap_or((id, ""));
            return Err(match own.is_some_and(|s| s.keys().any(|k| k.split_once('.').is_some_and(|(s, _)| s == svc))) {
                true => format!("host {host} does not support {svc} version {version}"),
                false => format!("host {host} does not provide a {svc} service"),
            });
        };
        let url = absolute(&path, &base);
        if url_host(&url) != host {
            if let Ok(mut o) = self.owners.lock() {
                o.insert(url_host(&url).into(), host.into());
            }
        }
        Ok(if url.ends_with('/') { url } else { url + "/" })
    }
}

pub fn absolute(url: &str, base: &str) -> String {
    if url.contains("://") {
        return url.into();
    }
    let root = base.find("://").and_then(|i| base[i + 3..].find('/').map(|j| i + 3 + j)).map_or(base, |i| &base[..i]);
    match url.strip_prefix('/') {
        Some(_) => format!("{root}{url}"),
        None => format!("{}/{url}", base.rsplit_once('/').filter(|(b, _)| b.len() > 8).map_or(base, |(b, _)| b)),
    }
}

// ---- Lock file ----

#[derive(Clone, Debug, PartialEq)]
pub struct Lock {
    pub version: Version,
    pub constraints: String,
    pub hashes: BTreeSet<String>,
}

pub type Locks = BTreeMap<ProviderAddr, Lock>;

pub const LOCK_FILE: &str = ".terraform.lock.hcl";

/// The dependency locks, for commands that cannot go on without them.
pub fn read_locks(dir: &Path) -> Result<Locks, Diags> {
    let (locks, diags) = load_locks(dir);
    let bad: Vec<String> = diags.iter().filter(|d| d.error).map(|d| format!("{}: {}", d.summary, d.detail)).collect();
    let text = match &bad[..] {
        [] => return Ok(locks),
        [one] => one.clone(),
        all => format!("{} problems:\n\n- {}", all.len(), all.join("\n- ")),
    };
    Err(Diag::error(format!("failed to read dependency lock file: {text}"), "").into())
}

/// The dependency locks and everything that is wrong with the file.
pub fn load_locks(dir: &Path) -> (Locks, Diags) {
    match fs::read_to_string(dir.join(LOCK_FILE)) {
        Ok(t) => parse_locks(&t),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Default::default(),
        Err(e) => (Locks::new(), Diag::error("Failed to read file", format!("The file {} could not be read: {}.", go_quote(LOCK_FILE), plain(&e))).into()),
    }
}

pub fn parse_locks(text: &str) -> (Locks, Diags) {
    let id = hcl::add_source(LOCK_FILE, text);
    if let Some(s) = hcl::source(id) {
        s.hidden.store(true, std::sync::atomic::Ordering::Relaxed);
    }
    let (body, errs) = hcl::parse_loose(id);
    let mut diags: Diags = errs.into_iter().map(Into::into).collect();
    let mut out = Locks::new();
    let mut seen: BTreeMap<ProviderAddr, hcl::Range> = BTreeMap::new();
    crate::loader::Loader::new(Default::default(), &mut diags).only(&body, &[], &["provider", "module"]);
    let mut modules = false;
    for b in &body.blocks {
        let kind = match &*b.ty {
            "provider" => "source_addr",
            "module" => "path",
            _ => continue,
        };
        if b.labels.len() != 1 {
            crate::loader::Loader::new(Default::default(), &mut diags).labels(b, &[kind]);
            continue;
        }
        if kind == "path" {
            if !modules {
                diags.push(Diag::warning("Dependency locks for modules are not yet supported", format!("Terraform v{} only supports dependency locks for providers, not for modules. This configuration may be intended for a later version of Terraform that also supports dependency locks for modules.", crate::config::VERSION)).at(b.ty_r));
            }
            modules = true;
            continue;
        }
        let Some((addr, lock)) = parse_lock(b, &mut diags) else { continue };
        if let Some(p) = seen.get(&addr) {
            diags.push(Diag::error("Duplicate provider lock", format!("This lockfile already declared a lock for provider {addr} at {}.", crate::diag::span(*p))).at(b.ty_r));
            continue;
        }
        seen.insert(addr.clone(), b.header());
        out.insert(addr, lock);
    }
    (out, diags)
}

fn parse_lock(b: &hcl::Block, diags: &mut Diags) -> Option<(ProviderAddr, Lock)> {
    let (raw, at) = &b.labels[0];
    let mut wrong = |s: &str, d: String, r: hcl::Range| diags.push(Diag::error(s, d).at(r));
    let Ok(addr) = typed(raw) else {
        wrong("Invalid provider source address", "The provider source address for a provider lock must be a valid, fully-qualified address of the form \"hostname/namespace/type\".".into(), *at);
        return None;
    };
    if addr.is_builtin() {
        wrong("Invalid provider source address", format!("Cannot lock a version for built-in provider {addr}. Built-in providers are bundled inside Terraform itself, so you can't select a version for them independently of the Terraform release you are currently running."), *at);
        return None;
    }
    if addr.to_string() != **raw {
        wrong("Non-normalized provider source address", format!("The provider source address for this provider lock must be written as {}, the fully-qualified and normalized form.", go_quote(&addr.to_string())), *at);
        return None;
    }
    crate::loader::Loader::new(Default::default(), diags).only(&b.body, &["version", "constraints", "hashes"], &[]);
    let mut lock = Lock { version: Version { nums: [0; 3], pre: String::new(), meta: String::new() }, constraints: String::new(), hashes: BTreeSet::new() };
    // Outer None: not a string, which has been reported. Inner None: null.
    let text = |e: &hcl::Expr, diags: &mut Diags| -> Option<Option<String>> {
        match crate::eval::eval(e, &crate::config::Static).map_err(Diag::from) {
            Ok(v) if v.is_null() => Some(None),
            Ok(v) => match v.convert(&crate::value::Type::Str).ok().and_then(|v| v.as_str().map(String::from)) {
                Some(s) => Some(Some(s)),
                None => {
                    diags.push(Diag::error("Unsuitable value type", "Unsuitable value: string required").at(e.r));
                    None
                }
            },
            Err(d) => {
                diags.push(d);
                None
            }
        }
    };
    match b.body.attr("version") {
        None => diags.push(Diag::error("Missing required argument", "The argument \"version\" is required, but no definition was found.").at(hcl::Range { end: b.body.open.start, ..b.body.open })),
        Some(a) => match text(&a.expr, diags) {
            None => {}
            Some(None) => diags.push(Diag::error("Missing required argument", "A provider lock block must contain a \"version\" argument.").at(a.expr.r)),
            Some(Some(v)) => {
                match Version::parse(&v) {
                    Some(p) => lock.version = p,
                    None => diags.push(Diag::error("Invalid provider version number", format!("The selected version number for provider {addr} is invalid: invalid specification; required format is three positive integers separated by periods.")).at(a.expr.r)),
                }
                if lock.version.to_string() != v {
                    diags.push(Diag::error("Invalid provider version number", format!("The selected version number for provider {addr} must be written in normalized form: {}.", go_quote(&lock.version.to_string()))).at(a.expr.r));
                }
            }
        },
    }
    if let Some(a) = b.body.attr("constraints") {
        if let Some(raw) = text(&a.expr, diags) {
            let raw = raw.unwrap_or_default();
            if !raw.is_empty() {
                match Constraint::parse(&raw) {
                    Ok(c) => lock.constraints = c.to_string(),
                    Err(e) => diags.push(Diag::error("Invalid provider version constraints", format!("The recorded version constraints for provider {addr} are invalid: {e}.")).at(a.expr.r)),
                }
            }
            if lock.constraints != raw {
                diags.push(Diag::error("Invalid provider version constraints", format!("The recorded version constraints for provider {addr} must be written in normalized form: {}.", go_quote(&lock.constraints))).at(a.expr.r));
            }
        }
    }
    if let Some(a) = b.body.attr("hashes") {
        match &a.expr.k {
            Ek::Tuple(items) if items.is_empty() => diags.push(Diag::error("Invalid provider hash set", "The \"hashes\" argument must either be omitted or contain at least one hash value.").at(a.expr.r)),
            Ek::Tuple(items) => {
                for i in items {
                    let Some(h) = text(i, diags) else { continue };
                    let h = h.unwrap_or_default();
                    if h.find(':').is_none_or(|n| n == 0) {
                        diags.push(Diag::error("Invalid provider hash string", format!("Cannot interpret {} as a provider hash: hash string must start with a scheme keyword followed by a colon.", go_quote(&h))).at(a.expr.r));
                    } else {
                        lock.hashes.insert(h);
                    }
                }
            }
            _ => diags.push(Diag::error("Invalid expression", "A static list expression is required.").at(a.expr.r)),
        }
    }
    Some((addr, lock))
}

pub fn format_locks(locks: &Locks) -> String {
    let mut out = String::from("# This file is maintained automatically by \"terraform init\".\n# Manual edits may be lost in future updates.\n");
    for (addr, l) in locks {
        let pad = if l.constraints.is_empty() { "" } else { "    " };
        out += &format!("\nprovider \"{addr}\" {{\n  version{pad} = \"{}\"\n", l.version);
        if !l.constraints.is_empty() {
            out += &format!("  constraints = \"{}\"\n", l.constraints);
        }
        if !l.hashes.is_empty() {
            out += "  hashes = [\n";
            for h in &l.hashes {
                out += &format!("    \"{h}\",\n");
            }
            out += "  ]\n";
        }
        out += "}\n";
    }
    out
}

/// Replaces a file so that readers never see it half-written.
pub fn write_atomic(path: &Path, data: &[u8]) -> std::io::Result<()> {
    let mut name = path.file_name().unwrap_or_default().to_os_string();
    name.push(format!(".tmp{}", std::process::id()));
    let tmp = path.with_file_name(name);
    let result = (|| {
        let mut f = fs::File::create(&tmp)?;
        f.write_all(data)?;
        f.sync_all()?;
        drop(f);
        fs::rename(&tmp, path)
    })();
    if result.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    result
}

// ---- Packages ----

/// The `h1:` hash of an unpacked provider, compatible with Go's dirhash.
pub fn hash_dir(dir: &Path) -> std::io::Result<String> {
    fn walk(dir: &Path, prefix: &str, out: &mut Vec<(String, PathBuf)>) -> std::io::Result<()> {
        for e in fs::read_dir(dir)? {
            let e = e?;
            let name = format!("{prefix}{}", e.file_name().to_string_lossy());
            if fs::metadata(e.path())?.is_dir() {
                walk(&e.path(), &(name + "/"), out)?;
            } else {
                out.push((name, e.path()));
            }
        }
        Ok(())
    }
    let mut files = Vec::new();
    walk(dir, "", &mut files)?;
    files.sort();
    let mut all = Sha256::new();
    for (name, path) in files {
        let mut h = Sha256::new();
        std::io::copy(&mut fs::File::open(path)?, &mut h)?;
        all.update(format!("{}  {name}\n", hex(&h.finalize())));
    }
    Ok(format!("h1:{}", base64::engine::general_purpose::STANDARD.encode(all.finalize())))
}

/// The same hash as `hash_dir`, for a package that is still an archive.
pub fn hash_zip(data: &[u8]) -> Result<String, String> {
    let bad = |e: String| format!("invalid package archive: {e}");
    let mut z = zip::ZipArchive::new(std::io::Cursor::new(data)).map_err(|e| bad(e.to_string()))?;
    let mut files = BTreeMap::new();
    for i in 0..z.len() {
        let mut f = z.by_index(i).map_err(|e| bad(e.to_string()))?;
        if !f.is_dir() {
            let mut h = Sha256::new();
            std::io::copy(&mut f, &mut h).map_err(|e| bad(e.to_string()))?;
            files.insert(f.name().to_string(), hex(&h.finalize()));
        }
    }
    let mut all = Sha256::new();
    files.iter().for_each(|(name, h)| all.update(format!("{h}  {name}\n")));
    Ok(format!("h1:{}", base64::engine::general_purpose::STANDARD.encode(all.finalize())))
}

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

pub fn package_dir(root: &Path, addr: &ProviderAddr, v: &Version) -> PathBuf {
    package_dir_for(root, addr, v, platform())
}

pub fn package_dir_for(root: &Path, addr: &ProviderAddr, v: &Version, (os, arch): (&str, &str)) -> PathBuf {
    let host = addr.host.replace(':', "_");
    root.join(host).join(&addr.namespace).join(&addr.name).join(v.to_string()).join(format!("{os}_{arch}"))
}

pub fn executable(dir: &Path, addr: &ProviderAddr) -> Option<PathBuf> {
    let prefix = format!("terraform-provider-{}", addr.name);
    let mut found: Vec<PathBuf> = fs::read_dir(dir).ok()?.flatten().filter(|e| {
        let n = e.file_name().to_string_lossy().to_lowercase();
        let rest = n.strip_prefix(&prefix);
        rest.is_some_and(|r| r.is_empty() || r.starts_with(['_', '.'])) && (!cfg!(windows) || n.ends_with(".exe"))
    }).map(|e| e.path()).collect();
    found.sort();
    found.into_iter().next()
}

pub struct Installed {
    pub hashes: BTreeSet<String>,
    /// How the package was authenticated, such as "signed by HashiCorp".
    pub auth: String,
}

/// Name of a packed provider inside a mirror directory.
pub fn packed_name(addr: &ProviderAddr, v: &Version, (os, arch): (&str, &str)) -> String {
    format!("terraform-provider-{}_{v}_{os}_{arch}.zip", addr.name)
}

/// Every provider found in a mirror directory.
pub fn mirrored(dir: &Path) -> Vec<ProviderAddr> {
    let subdirs = |d: &Path| -> Vec<(String, PathBuf)> {
        fs::read_dir(d).into_iter().flatten().flatten().filter(|e| e.path().is_dir()).map(|e| (e.file_name().to_string_lossy().into_owned(), e.path())).collect()
    };
    let mut out = Vec::new();
    for (h, hd) in subdirs(dir) {
        for (n, nd) in subdirs(&hd) {
            for (t, _) in subdirs(&nd) {
                out.extend(ProviderAddr::parse(&format!("{}/{n}/{t}", h.replace('_', ":"))));
            }
        }
    }
    out
}

/// Versions available in a mirror directory for one platform, packed or not.
fn mirror_versions(dir: &Path, addr: &ProviderAddr, target: (&str, &str)) -> Vec<Version> {
    let base = dir.join(addr.host.replace(':', "_")).join(&addr.namespace).join(&addr.name);
    let prefix = format!("terraform-provider-{}_", addr.name);
    let suffix = format!("_{}_{}.zip", target.0, target.1);
    fs::read_dir(&base).into_iter().flatten().flatten().filter_map(|e| {
        let n = e.file_name().to_string_lossy().into_owned();
        if let Some(v) = n.strip_prefix(&prefix).and_then(|r| r.strip_suffix(&suffix)) {
            return Version::parse(v);
        }
        let v = Version::parse(&n)?;
        e.path().join(format!("{}_{}", target.0, target.1)).is_dir().then_some(v)
    }).collect()
}

/// Why no versions of a provider could be listed.
pub enum Missing {
    /// None of these places has the provider.
    Nowhere(Vec<PathBuf>),
    /// Its registry does not know the provider.
    Unknown,
    /// The host is not a registry of providers.
    NoRegistry,
    Other(String),
}

impl Missing {
    pub fn text(&self, p: &ProviderAddr) -> String {
        match self {
            Missing::Nowhere(_) => format!("provider {p} was not found in any of the search locations"),
            Missing::Unknown => format!("provider registry {} does not have a provider named {p}", p.host),
            Missing::NoRegistry => format!("host {} does not offer a Terraform provider registry", p.host),
            Missing::Other(e) => e.clone(),
        }
    }

    /// The report for `init`, with advice on what to change.
    pub fn diag<'p>(&self, http: &Http, p: &ProviderAddr, mut others: impl Iterator<Item = &'p ProviderAddr>) -> Diag {
        let name = p.display();
        let list = "run the following command:\n    terraform providers";
        let failed = |more: String| Diag::error("Failed to query available provider packages", format!("Could not retrieve the list of available versions for provider {name}: {}{more}", self.text(p)));
        match self {
            Missing::Nowhere(places) => failed(format!("\n\n{}", places.iter().map(|d| format!("  - {}", d.display())).collect::<Vec<_>>().join("\n"))),
            Missing::NoRegistry if p.host == "github.com" => Diag::error("Invalid provider registry host", format!("The given source address {} specifies a GitHub repository rather than a Terraform provider. Refer to the documentation of the provider to find the correct source address to use.", go_quote(&p.to_string()))),
            Missing::NoRegistry => Diag::error("Invalid provider registry host", format!("The host {} given in provider source address {} does not offer a Terraform provider registry.", go_quote(&p.host), go_quote(&p.to_string()))),
            Missing::Unknown => {
                let default = p.host == DEFAULT_HOST && p.namespace == "hashicorp";
                let alike = others.find(|o| *o != p && o.name == p.name).map(ProviderAddr::display);
                match alike.or_else(|| former_name(http, p)).filter(|a| default && *a != name) {
                    Some(a) => failed(format!("\n\nDid you intend to use {a}? If so, you must specify that source address in each module which requires that provider. To see which modules are currently depending on {name}, {list}")),
                    None => failed(format!("\n\nAll modules should specify their required_providers so that external consumers will get the correct providers when using a module. To see which modules are currently depending on {name}, {list}")),
                }
            }
            Missing::Other(_) => failed(format!("\n\nTo see which modules are currently depending on {name} and what versions are specified, {list}")),
        }
    }
}

/// The address the registry gives for a provider that is known only by name.
fn former_name(http: &Http, p: &ProviderAddr) -> Option<String> {
    if !http.methods.iter().any(|m| matches!(m.via, Via::Direct) && m.offers(p)) {
        return None;
    }
    let j = http.json(&format!("{}-/{}/versions", http.service(&p.host, "providers.v1").ok()?, p.name)).ok()?;
    let id = |k: &str| j.get(k).and_then(Json::as_str).filter(|s| !s.is_empty());
    Some(ProviderAddr::parse(id("moved_to").or_else(|| id("id"))?).ok()?.display())
}

/// Available versions from every installation method that covers a provider.
pub fn versions(http: &Http, addr: &ProviderAddr) -> Result<Vec<Version>, Missing> {
    // A `provider_installation` block without methods offers nothing at all.
    if http.methods.is_empty() {
        return Ok(Vec::new());
    }
    let methods: Vec<&Method> = http.methods.iter().filter(|m| m.offers(addr)).collect();
    if methods.is_empty() {
        return Err(Missing::Nowhere(Vec::new()));
    }
    let mut all = Vec::new();
    let mut failure = None;
    for m in &methods {
        let r = match &m.via {
            Via::Direct => direct_versions(http, addr),
            Via::Files(d) => match fs::metadata(d) {
                Err(e) if !d.as_os_str().is_empty() => Err(Missing::Other(format!("cannot search {}: {}", d.display(), stat_error(d, &e)))),
                _ => Ok(mirror_versions(d, addr, platform())),
            },
            Via::Network(u) => http.json(&format!("{u}{addr}/index.json")).map(|j| j.get("versions").map(Json::as_obj).unwrap_or(&[]).iter().filter_map(|(v, _)| Version::parse(v)).collect()).map_err(|e| {
                if e.ends_with("HTTP status 404") { Missing::Nowhere(Vec::new()) } else { Missing::Other(format!("failed to query provider mirror {u} for {addr}: {e}")) }
            }),
        };
        match r {
            Ok(v) => all.extend(v),
            Err(e @ (Missing::Other(_) | Missing::NoRegistry)) => return Err(e),
            Err(e) => failure = failure.or(Some(e)),
        }
    }
    if all.is_empty() {
        let places = methods.iter().filter_map(|m| match &m.via { Via::Files(d) => Some(d.clone()), _ => None }).collect();
        return Err(failure.unwrap_or(Missing::Nowhere(places)));
    }
    all.sort();
    all.dedup();
    Ok(all)
}

/// The system's own words for an error, without its number.
pub fn plain(e: &std::io::Error) -> String {
    let t = e.to_string();
    let t = t.split(" (os error").next().unwrap_or(&t);
    if cfg!(windows) { t.into() } else { t.to_lowercase() }
}

/// A provider address that somebody typed.
pub fn typed(s: &str) -> Result<ProviderAddr, String> {
    let parts: Vec<&str> = s.split('/').collect();
    if parts.iter().any(|p| p.is_empty()) || parts.len() > 3 {
        return Err("Invalid provider source string: The \"source\" attribute must be in the format \"[hostname/][namespace/]name\"".into());
    }
    let wrong = |p: &str| p.is_empty() || p.starts_with(['-', '_']) || p.ends_with(['-', '_']) || !p.chars().all(|c| c.is_alphanumeric() || matches!(c, '-' | '_'));
    let last = parts[parts.len() - 1];
    if wrong(last) {
        return Err(format!("Invalid provider type: Invalid provider type {} in source {}: must contain only letters, digits, and dashes, and may not use leading or trailing dashes\"", go_quote(last), go_quote(s)));
    }
    if parts.len().checked_sub(2).map(|i| parts[i]).filter(|p| wrong(p) && !(*p == "-" && (parts.len() == 2 || parts[0] == "registry.terraform.io"))).is_some() {
        // The original names nothing between these quotes.
        return Err(format!("Invalid provider namespace: Invalid provider namespace \"\" in source {}: must contain only letters, digits, dashes, and underscores, and may not use leading or trailing dashes or underscores\"", go_quote(s)));
    }
    ProviderAddr::parse(s)
}

/// An error about a path that could not be looked at.
pub fn stat_error(p: &Path, e: &std::io::Error) -> String {
    let t = e.to_string();
    let t = t.split(" (os error").next().unwrap_or(&t);
    if cfg!(windows) {
        let p = p.display().to_string().replace('\\', "/");
        let p = if p.as_bytes().get(1) == Some(&b':') && p.as_bytes()[0].is_ascii_alphabetic() { p[2..].to_string() } else { p };
        format!("GetFileAttributesEx {p}: {t}")
    } else {
        format!("stat {}: {}", p.display(), t.to_lowercase())
    }
}

fn direct_versions(http: &Http, addr: &ProviderAddr) -> Result<Vec<Version>, Missing> {
    let base = http.service(&addr.host, "providers.v1").map_err(|e| match () {
        () if e.contains("does not provide a ") || e.contains("does not support ") => Missing::NoRegistry,
        () => Missing::Other(format!("could not connect to {}: {e}", addr.host)),
    })?;
    let j = http.json(&format!("{base}{}/{}/versions", addr.namespace, addr.name)).map_err(|e| match () {
        () if e.ends_with("HTTP status 404") => Missing::Unknown,
        () if e.ends_with("HTTP status 401") || e.ends_with("HTTP status 403") => Missing::Other(match cliconf::get().token(&addr.host) {
            Some(_) => format!("host {} rejected the given authentication credentials", addr.host),
            None => format!("host {} requires authentication credentials", addr.host),
        }),
        () => Missing::Other(format!("could not query provider registry for {addr}: {e}")),
    })?;
    let list = j.get("versions").map(Json::as_arr).unwrap_or(&[]);
    let mut v: Vec<Version> = list.iter().filter_map(|v| Version::parse(v.get("version")?.as_str()?)).collect();
    v.sort();
    Ok(v)
}

pub fn newest(all: &[Version], c: &Constraint) -> Option<Version> {
    all.iter().rev().find(|v| c.allows(v)).cloned()
}

/// A provider package before it is unpacked.
pub enum Package {
    Zip(Vec<u8>),
    Dir(PathBuf),
}

/// Finds a package through the first installation method that has it.
pub fn package(http: &Http, addr: &ProviderAddr, v: &Version, target: (&str, &str)) -> Result<(Package, Installed), String> {
    let mut failure = None;
    for m in http.methods.iter().filter(|m| m.offers(addr)) {
        let r = match &m.via {
            Via::Direct => direct_package(http, addr, v, target).map(Some),
            Via::Files(d) => files_package(d, addr, v, target),
            Via::Network(u) => network_package(http, u, addr, v, target).map(Some),
        };
        match r {
            Ok(Some(p)) => return Ok(p),
            Ok(None) => {}
            Err(e) => failure = failure.or(Some(e)),
        }
    }
    Err(failure.unwrap_or(format!("provider {addr} {v} is not available for {}_{} in any of the search locations", target.0, target.1)))
}

fn files_package(dir: &Path, addr: &ProviderAddr, v: &Version, target: (&str, &str)) -> Result<Option<(Package, Installed)>, String> {
    let auth = || "unauthenticated".to_string();
    let open = package_dir_for(dir, addr, v, target);
    if open.is_dir() {
        return Ok(Some((Package::Dir(open), Installed { hashes: BTreeSet::new(), auth: auth() })));
    }
    let zip = dir.join(addr.host.replace(':', "_")).join(&addr.namespace).join(&addr.name).join(packed_name(addr, v, target));
    if !zip.is_file() {
        return Ok(None);
    }
    let data = fs::read(&zip).map_err(|e| format!("{}: {e}", zip.display()))?;
    let hashes = BTreeSet::from([format!("zh:{}", hex(&Sha256::digest(&data)))]);
    Ok(Some((Package::Zip(data), Installed { hashes, auth: auth() })))
}

fn network_package(http: &Http, base: &str, addr: &ProviderAddr, v: &Version, (os, arch): (&str, &str)) -> Result<(Package, Installed), String> {
    let index = format!("{base}{addr}/{v}.json");
    let j = http.json(&index)?;
    let a = j.get("archives").and_then(|a| a.get(&format!("{os}_{arch}"))).ok_or(format!("the mirror has no package of {addr} {v} for {os}_{arch}"))?;
    let url = absolute(a.get("url").and_then(Json::as_str).ok_or(format!("{index}: an archive has no URL"))?, &index);
    let data = http.get(&url, MAX_PACKAGE)?;
    let zh = format!("zh:{}", hex(&Sha256::digest(&data)));
    let listed: BTreeSet<String> = a.get("hashes").map(Json::as_arr).unwrap_or(&[]).iter().filter_map(|h| h.as_str().map(String::from)).collect();
    if listed.iter().any(|h| h.starts_with("zh:")) && !listed.contains(&zh) {
        return Err(format!("archive from {url} does not match the checksums given by the mirror"));
    }
    // "h1:" hashes are compared once the package is unpacked.
    let hashes = listed.into_iter().chain([zh]).collect();
    Ok((Package::Zip(data), Installed { hashes, auth: "verified checksum".into() }))
}

/// Downloads and authenticates a package, then unpacks it into `dest`.
/// `trusted` holds the hashes from the lock file, if the version is locked.
pub fn install(http: &Http, addr: &ProviderAddr, v: &Version, dest: &Path, trusted: &BTreeSet<String>) -> Result<Installed, String> {
    let (p, mut i) = package(http, addr, v, platform())?;
    let zh: Option<String> = match &p {
        Package::Zip(z) => Some(format!("zh:{}", hex(&Sha256::digest(z)))),
        Package::Dir(_) => None,
    };
    match &p {
        Package::Zip(z) => install_locked(dest, |dir| unzip(z, dir))?,
        Package::Dir(d) => link_package(d, dest)?,
    }
    let h1 = hash_dir(dest).map_err(|e| e.to_string())?;
    let promised = i.hashes.iter().any(|h| h.starts_with("h1:"));
    if (promised && !i.hashes.contains(&h1)) || (!trusted.is_empty() && !trusted.contains(&h1) && !zh.is_some_and(|z| trusted.contains(&z))) {
        let _ = fs::remove_dir_all(dest);
        return Err(format!("the local package for {addr} {v} doesn't match any of the checksums previously recorded in the dependency lock file (this might be because the available checksums are for packages targeting different platforms); for more information: https://developer.hashicorp.com/terraform/language/files/dependency-lock#checksum-verification"));
    }
    i.hashes.insert(h1);
    Ok(i)
}

fn direct_package(http: &Http, addr: &ProviderAddr, v: &Version, (os, arch): (&str, &str)) -> Result<(Package, Installed), String> {
    let base = http.service(&addr.host, "providers.v1")?;
    let meta_url = format!("{base}{}/{}/{v}/download/{os}/{arch}", addr.namespace, addr.name);
    let meta = http.json(&meta_url)?;
    let text = |k: &str| meta.get(k).and_then(Json::as_str).ok_or(format!("registry response is missing {k}"));
    let link = |k: &str| text(k).map(|u| absolute(u, &meta_url));
    let (filename, shasum) = (text("filename")?, text("shasum")?.to_lowercase());

    let sums = http.get(&link("shasums_url")?, MAX_JSON)?;
    let sig = http.get(&link("shasums_signature_url")?, MAX_JSON)?;
    let keys = meta.get("signing_keys").and_then(|k| k.get("gpg_public_keys")).map(Json::as_arr).unwrap_or(&[]);
    let mut auth = None;
    for k in keys {
        let parsed = pgp::keys(k.get("ascii_armor").and_then(Json::as_str).unwrap_or(""));
        if let Some(signer) = pgp::verify(&parsed, &sums, &sig) {
            let partner = k.get("trust_signature").and_then(Json::as_str).is_some_and(|t| !t.is_empty());
            auth = Some(if parsed.first().is_some_and(|p| p.fingerprint == HASHICORP_KEY) {
                "signed by HashiCorp".to_string()
            } else if partner {
                // The partner signature chain itself is not checked here.
                format!("signed by a HashiCorp partner, key ID {}", signer.id())
            } else {
                format!("self-signed, key ID {}", signer.id())
            });
            break;
        }
    }
    let auth = auth.ok_or("error checking signature: authentication signature from unknown issuer")?;

    let sums = String::from_utf8_lossy(&sums);
    let listed: Vec<(&str, &str)> = sums.lines().filter_map(|l| l.split_once("  ")).map(|(h, f)| (h.trim(), f.trim())).collect();
    if !listed.iter().any(|(h, f)| *f == filename && h.eq_ignore_ascii_case(&shasum)) {
        return Err(format!("checksum list has no matching SHA-256 hash for {}", go_quote(filename)));
    }
    let hashes: BTreeSet<String> = listed.iter().map(|(h, _)| format!("zh:{h}")).collect();

    let zip = http.get(&link("download_url")?, MAX_PACKAGE)?;
    let got = hex(&Sha256::digest(&zip));
    if got != shasum {
        return Err(format!("archive has incorrect checksum zh:{got} (expected zh:{shasum})"));
    }
    Ok((Package::Zip(zip), Installed { hashes, auth }))
}

/// Fills `dest` through a temporary directory while holding a file lock, so
/// several processes can share one plugin cache safely.
pub fn install_locked(dest: &Path, fill: impl FnOnce(&Path) -> Result<(), String>) -> Result<(), String> {
    let io = |e: std::io::Error| format!("installing into {}: {e}", dest.display());
    let parent = dest.parent().ok_or("invalid package directory")?;
    fs::create_dir_all(parent).map_err(io)?;
    let name = dest.file_name().unwrap_or_default().to_string_lossy().into_owned();
    let lock_path = parent.join(format!(".{name}.lock"));
    let lock = fs::File::create(&lock_path).map_err(io)?;
    lock.lock().map_err(io)?;
    let tmp = parent.join(format!(".{name}.tmp"));
    // Only a crashed installer can have left this behind: we hold the lock.
    if tmp.exists() {
        fs::remove_dir_all(&tmp).map_err(io)?;
    }
    fs::create_dir_all(&tmp).map_err(io)?;
    let result = fill(&tmp).and_then(|()| {
        if dest.exists() {
            // Another process may be running this very executable, in which
            // case an identical package is simply kept.
            let same = matches!((hash_dir(dest), hash_dir(&tmp)), (Ok(a), Ok(b)) if a == b);
            if same {
                return Ok(());
            }
            fs::remove_dir_all(dest).map_err(io)?;
        }
        fs::rename(&tmp, dest).map_err(io)
    });
    let _ = fs::remove_dir_all(&tmp);
    // The lock file stays: removing it would let a later installer lock a new
    // file while one that was already waiting still holds the old one.
    drop(lock);
    result
}

pub fn unzip(data: &[u8], dir: &Path) -> Result<(), String> {
    let mut z = zip::ZipArchive::new(std::io::Cursor::new(data)).map_err(|e| format!("invalid package archive: {e}"))?;
    for i in 0..z.len() {
        let mut f = z.by_index(i).map_err(|e| format!("invalid package archive: {e}"))?;
        // Refuses absolute paths and any that climb out of the directory.
        let rel = f.enclosed_name().ok_or(format!("package archive contains an unsafe path {:?}", f.name()))?;
        let path = dir.join(rel);
        let io = |e: std::io::Error| format!("unpacking {}: {e}", path.display());
        if f.is_dir() {
            fs::create_dir_all(&path).map_err(io)?;
            continue;
        }
        if let Some(p) = path.parent() {
            fs::create_dir_all(p).map_err(io)?;
        }
        let mut out = fs::File::create(&path).map_err(io)?;
        std::io::copy(&mut f, &mut out).map_err(io)?;
        #[cfg(unix)]
        if let Some(mode) = f.unix_mode() {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&path, fs::Permissions::from_mode(mode & 0o755)).map_err(io)?;
        }
    }
    Ok(())
}

/// Makes `src` available at `dest`, sharing disk space where possible.
pub fn link_package(src: &Path, dest: &Path) -> Result<(), String> {
    fn link(src: &Path, dest: &Path) -> std::io::Result<()> {
        for e in fs::read_dir(src)? {
            let e = e?;
            let to = dest.join(e.file_name());
            if e.file_type()?.is_dir() {
                fs::create_dir_all(&to)?;
                link(&e.path(), &to)?;
            } else if fs::hard_link(e.path(), &to).is_err() {
                fs::copy(e.path(), &to)?;
            }
        }
        Ok(())
    }
    install_locked(dest, |tmp| link(src, tmp).map_err(|e| format!("linking {}: {e}", src.display())))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scratch(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("tfrs-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        d
    }

    #[test]
    fn addresses_are_normalized_and_path_safe() {
        assert_eq!(ProviderAddr::parse("Null").unwrap().to_string(), "registry.terraform.io/hashicorp/null");
        assert_eq!(ProviderAddr::parse("a/b").unwrap().display(), "a/b");
        for bad in ["example.com/-/x", "", "a/b/c/d", "../x", "a/..", "a//b", "h/../x", "..\\x"] {
            assert!(ProviderAddr::parse(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn relative_registry_links_resolve() {
        assert_eq!(absolute("/v1/p/", "https://h.example"), "https://h.example/v1/p/");
        assert_eq!(absolute("/x", "https://h.example/a/b"), "https://h.example/x");
        assert_eq!(absolute("f.zip", "https://h.example/a/b"), "https://h.example/a/f.zip");
        assert_eq!(absolute("https://o/x", "https://h"), "https://o/x");
    }

    #[test]
    fn lock_file_round_trips() {
        let text = "# This file is maintained automatically by \"terraform init\".\n# Manual edits may be lost in future updates.\n\nprovider \"registry.terraform.io/hashicorp/null\" {\n  version     = \"3.2.4\"\n  constraints = \"~> 3.2\"\n  hashes = [\n    \"h1:abc=\",\n    \"zh:00\",\n  ]\n}\n";
        assert_eq!(format_locks(&parse_locks(text).0), text);
        assert_eq!(parse_locks("provider \"a\" {}").1.len(), 1);
    }

    #[test]
    fn concurrent_installs_into_one_cache_do_not_corrupt_it() {
        let dir = scratch("cache");
        let dest = dir.join("pkg");
        std::thread::scope(|s| {
            for _ in 0..8 {
                s.spawn(|| {
                    install_locked(&dest, |t| {
                        fs::write(t.join("a"), vec![7u8; 100_000]).map_err(|e| e.to_string())
                    }).unwrap()
                });
            }
        });
        assert_eq!(fs::read(dest.join("a")).unwrap().len(), 100_000);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn archives_cannot_escape_their_directory() {
        let mut w = zip::ZipWriter::new(std::io::Cursor::new(Vec::new()));
        w.start_file("../evil", zip::write::SimpleFileOptions::default()).unwrap();
        w.write_all(b"x").unwrap();
        let data = w.finish().unwrap().into_inner();
        let dir = scratch("zip");
        let inner = dir.join("in");
        fs::create_dir_all(&inner).unwrap();
        assert!(unzip(&data, &inner).is_err());
        assert!(!dir.join("evil").exists());
        fs::remove_dir_all(dir).unwrap();
    }

    /// Exercises the real registry; needs network, so it is opt-in.
    #[test]
    fn installs_from_the_public_registry() {
        if std::env::var("TFRS_TEST_NETWORK").is_err() {
            return;
        }
        let http = Http::new();
        let addr = ProviderAddr::parse("null").unwrap();
        let v = newest(&versions(&http, &addr).unwrap_or_default(), &Constraint::parse("3.2.4").unwrap()).unwrap();
        let root = scratch("net");
        let dest = package_dir(&root, &addr, &v);
        let got = install(&http, &addr, &v, &dest, &BTreeSet::new()).unwrap();
        eprintln!("{} {v}: {}, {} hashes: {:?}", addr.display(), got.auth, got.hashes.len(), got.hashes.first());
        assert_eq!(got.auth, "signed by HashiCorp");
        assert!(executable(&dest, &addr).is_some());
        let wrong = BTreeSet::from(["h1:wrong".to_string()]);
        assert!(install(&http, &addr, &v, &dest, &wrong).is_err());
        fs::remove_dir_all(root).unwrap();
    }
}
