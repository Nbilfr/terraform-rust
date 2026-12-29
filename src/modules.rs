//! Finds and installs the modules a configuration calls.

use crate::config::ModuleSource;
use crate::getter::{copy, download, normalize as locate, pick, split_subdir, with_subdir, Bad};
use crate::diag::{Diag, Diags};
use crate::hcl::Range;
use crate::json::Json;
use crate::registry::{hex, install_locked, newest, write_atomic, Http, DEFAULT_HOST};
use crate::value::{go_quote, Str};
use crate::version::{Constraint, Version};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::{Component, Path, PathBuf};

#[derive(Clone, Debug)]
struct Entry {
    source: String,
    version: Option<String>,
    dir: PathBuf,
}

/// The record of installed modules in the data directory.
pub struct Manifest {
    dir: PathBuf,
    entries: BTreeMap<String, Entry>,
}

fn key(path: &[Str]) -> String {
    path.iter().map(|p| &**p).collect::<Vec<_>>().join(".")
}

pub fn is_local(source: &str) -> bool {
    ["./", "../", ".\\", "..\\"].iter().any(|p| source.starts_with(p)) || source == "." || source == ".."
}

/// Joins paths without touching the disk, dropping `.` and `..` steps.
pub fn join(base: &Path, rel: &str) -> PathBuf {
    let mut out = PathBuf::new();
    for c in base.join(rel).components() {
        match c {
            Component::CurDir => {}
            Component::ParentDir if matches!(out.components().next_back(), Some(Component::Normal(_))) => {
                out.pop();
            }
            c => out.push(c),
        }
    }
    if out.as_os_str().is_empty() { ".".into() } else { out }
}

/// Explains why an address is not one of a registry, although it has to be.
fn foreign(source: &str) -> Diag {
    let pkg = split_subdir(source).0;
    let p: Vec<&str> = pkg.split('/').collect();
    let why = match p[..] {
        _ if is_local(source) => format!("can't use local directory {} as a module registry address", go_quote(source)),
        [h, _, _, _] if !h.contains('.') || h.contains(':') => format!("invalid module registry hostname {}", go_quote(h)),
        [h, _, _, _] if matches!(h, "github.com" | "bitbucket.org" | "gitlab.com") => format!("can't use {} as a module registry host, because it's reserved for installing directly from version control repositories", go_quote(h)),
        [_, _, _] | [_, _, _, _] => "module names may only contain letters, digits, dashes and underscores".into(),
        _ => "a module registry source address must have either three or four slash-separated components".into(),
    };
    Diag::error("Invalid registry module source address", format!("Failed to parse module registry address: {why}.\n\nTerraform assumed that you intended a module registry source address because you also set the argument \"version\", which applies only to registry modules."))
}

/// Explains why an address cannot be a module source.
fn misplaced(source: &str, e: Bad) -> Diag {
    match e {
        Bad::Relative(_) => Diag::error("Invalid module source address", format!("Terraform failed to determine your intended installation method for remote module package {}.\n\nIf you intended this as a path relative to the current module, use \"./{source}\" instead. The \"./\" prefix indicates that the address is a relative filesystem path.", go_quote(source))),
        Bad::Other(e) => Diag::error("Invalid module source address", format!("Failed to parse module source address: {e}.")),
    }
}

/// What is wrong with the source of a module that a test run is pointed at.
pub fn test_source(source: &str, versioned: bool) -> Option<Diag> {
    let registry = !is_local(source) && registry_address(&split_subdir(source).0).is_some();
    if versioned {
        return (!registry).then(|| foreign(source));
    }
    if registry || is_local(source) {
        return None;
    }
    Some(match locate(source) {
        Err(e) => misplaced(source, e),
        Ok(_) => Diag::error("Invalid module source address", "Only local or registry module sources are currently supported from within test run blocks."),
    })
}

/// `file:line` for use inside messages.
fn line(r: Range) -> String {
    let p = crate::core::place(r);
    p.split_once(',').map_or(p.clone(), |(a, _)| a.into())
}

fn slash(p: &Path) -> String {
    p.display().to_string().replace('\\', "/")
}

impl Manifest {
    pub fn read(data: &Path) -> Manifest {
        let dir = data.join("modules");
        // A saved plan carries the record of its own modules.
        if let Some(snap) = crate::snapshot::active() {
            let entries = snap.into_iter().map(|(k, m)| (k, Entry { source: m.source, version: m.version, dir: m.dir.into() })).collect();
            return Manifest { dir, entries };
        }
        let text = std::fs::read_to_string(dir.join("modules.json")).unwrap_or_default();
        let mut entries = BTreeMap::new();
        if let Ok(j) = Json::parse(&text) {
            for m in j.get("Modules").map(Json::as_arr).unwrap_or(&[]) {
                let s = |k: &str| m.get(k).and_then(Json::as_str).unwrap_or("").to_string();
                entries.insert(s("Key"), Entry { source: s("Source"), version: Some(s("Version")).filter(|v| !v.is_empty()), dir: s("Dir").into() });
            }
        }
        Manifest { dir, entries }
    }

    /// The source and version a module path was installed from.
    pub fn entry(&self, key: &str) -> Option<(&str, Option<&str>)> {
        self.entries.get(key).map(|e| (e.source.as_str(), e.version.as_deref()))
    }

    /// The version recorded for an installed registry module.
    pub fn version(&self, path: &[Str]) -> Option<String> {
        self.entries.get(&key(path))?.version.clone()
    }

    fn write(&self) -> Result<(), String> {
        let io = |e: std::io::Error| format!("writing the module manifest: {e}");
        std::fs::create_dir_all(&self.dir).map_err(io)?;
        let items = self.entries.iter().map(|(k, e)| {
            let mut o = vec![("Key".to_string(), Json::str(k)), ("Source".to_string(), Json::str(&e.source))];
            if let Some(v) = &e.version {
                o.push(("Version".into(), Json::str(v)));
            }
            o.push(("Dir".into(), Json::str(slash(&e.dir))));
            Json::Obj(o)
        });
        let j = Json::Obj(vec![("Modules".into(), Json::Arr(items.collect()))]);
        write_atomic(&self.dir.join("modules.json"), j.compact().as_bytes()).map_err(io)
    }
}

const MISSING: &str = "This module is not yet installed. Run \"terraform init\" to install all modules required by this configuration.";

impl ModuleSource for Manifest {
    fn locate(&mut self, path: &[Str], source: &str, version: Option<&str>, _: &Path, at: Range) -> Result<PathBuf, Diag> {
        if is_local(source) {
            // They need no download, but do have to be recorded.
            if version.is_some() {
                return Err(foreign(source).at(at));
            }
        } else if registry_address(&split_subdir(source).0).is_none() {
            if version.is_some() {
                return Err(foreign(source).at(at));
            }
            locate(source).map_err(|e| misplaced(source, e).at(at))?;
        }
        match self.entries.get(&key(path)) {
            Some(e) if e.source == normalize(source) && (crate::snapshot::active().is_some() || e.dir.is_dir()) => Ok(e.dir.clone()),
            Some(e) if e.source != normalize(source) => Err(Diag::error("Module source has changed", "The source address was changed since this module was installed. Run \"terraform init\" to install all modules required by this configuration.").at(at)),
            _ => Err(Diag::error("Module not installed", MISSING).at(at)),
        }
    }
}

/// Installs whatever is missing while the configuration loads.
pub struct Installer<'a> {
    pub http: &'a Http,
    pub upgrade: bool,
    pub any: bool,
    old: Manifest,
    new: Manifest,
    say: &'a dyn Fn(&str),
    /// Packages that hold installed modules, by the name of the module.
    packages: BTreeMap<String, PathBuf>,
}

impl<'a> Installer<'a> {
    pub fn new(data: &Path, http: &'a Http, upgrade: bool, say: &'a dyn Fn(&str)) -> Installer<'a> {
        let old = Manifest::read(data);
        let mut new = Manifest { dir: old.dir.clone(), entries: BTreeMap::new() };
        new.entries.insert(String::new(), Entry { source: String::new(), version: None, dir: ".".into() });
        Installer { http, upgrade, any: false, old, new, say, packages: BTreeMap::new() }
    }

    pub fn save(&self) -> Result<(), String> {
        if self.any { self.new.write() } else { Ok(()) }
    }

    /// Explains why a local module is missing if its address leads out of the
    /// package it is part of.
    fn confined(&self, path: &[Str], dir: &Path, parent: &Path, at: Range) -> Result<(), Diag> {
        let Some((name, pkg)) = (1..path.len()).rev().find_map(|n| self.packages.get_key_value(&key(&path[..n]))) else { return Ok(()) };
        if dir.is_dir() || dir.starts_with(pkg) || !parent.starts_with(pkg) {
            return Ok(());
        }
        let source = self.new.entries.get(name).map(|e| split_subdir(&e.source).0).unwrap_or_default();
        Err(escapes(path, &source).at(at))
    }

    /// Downloads a package, by way of the shared cache if `TF_MODULE_CACHE_DIR`
    /// names one. `-upgrade` downloads it again. The original program has no
    /// such cache.
    fn obtain(&self, pkg: &str, dest: &Path) -> Result<(), String> {
        let cache = std::env::var_os("TF_MODULE_CACHE_DIR").filter(|d| !d.is_empty());
        // A directory on this machine needs no copy, and may change any time.
        let remote = (pkg.contains("://") || pkg.contains("::")) && !pkg.starts_with("file:") && !pkg.contains("file://");
        let Some(cache) = cache.filter(|_| remote) else { return download(self.http, pkg, dest) };
        let entry = Path::new(&cache).join(hex(&Sha256::digest(pkg.as_bytes())));
        if self.upgrade || !entry.is_dir() {
            install_locked(&entry, |tmp| download(self.http, pkg, tmp))?;
        }
        std::fs::create_dir_all(dest).and_then(|()| copy(&entry, dest)).map_err(|e| format!("copying from the module cache {}: {e}", entry.display()))
    }

    fn fetch(&self, path: &[Str], source: &str, version: Option<&str>, dest: &Path, at: Range) -> Result<(PathBuf, Option<String>), Diag> {
        let name = key(path);
        let call = path.last().map_or("", |p| &**p);
        let spot = line(at);
        let fail = |s: &str, d: String| Diag::error(s, d).at(at);
        let globs = |e: String| Diag::error("Failed to expand subdir globs", e);
        let (pkg, sub) = split_subdir(source);
        if let Some((host, id)) = registry_address(&pkg) {
            let name_of = if host == DEFAULT_HOST { id.clone() } else { format!("{host}/{id}") };
            let access = |e: String| fail("Error accessing remote module registry", format!("Failed to retrieve available versions for module {} ({spot}) from {host}: {e}.", go_quote(call)));
            let base = self.http.service(&host, "modules.v1").map_err(access)?;
            let list = self.http.json(&format!("{base}{id}/versions")).map_err(|e| {
                if e.ends_with("HTTP status 404") {
                    return fail("Module not found", format!("Module {} ({spot}) cannot be found in the module registry at {host}.", go_quote(call)));
                }
                access(e)
            })?;
            let list = list.get("modules").and_then(|m| m.as_arr().first()).and_then(|m| m.get("versions")).map(Json::as_arr).unwrap_or(&[]).to_vec();
            let mut all: Vec<Version> = list.iter().filter_map(|v| Version::parse(v.get("version")?.as_str()?)).collect();
            all.sort();
            let want = version.map(Constraint::parse).transpose().map_err(|e| fail("Invalid version constraint", e))?.unwrap_or_default();
            let v = newest(&all, &want).ok_or_else(|| match all.iter().filter(|v| v.pre.is_empty()).next_back().or(all.last()) {
                Some(top) => fail("Unresolvable module version constraint", format!("There is no available version of module {} ({spot}) which matches the given version constraint. The newest available version is {top}.", go_quote(&name_of))),
                None => fail("Module has no versions", format!("Module {} ({spot}) has no versions available on {host}.", go_quote(&name_of))),
            })?;
            (self.say)(&format!("Downloading {host}/{id} {v} for {name}..."));
            let url = format!("{base}{id}/{v}/download");
            let place = self.http.header(&url, "X-Terraform-Get").and_then(|h| h.ok_or(format!("{url}: the registry named no download location")));
            let place = place.map_err(|e| fail("Error accessing remote module registry", format!("Failed to retrieve a download URL for {name_of} {v} from {host}: {e}")))?;
            let place = crate::registry::absolute(&place, &url);
            let (inner, isub) = locate(&place).map_err(|e| fail("Invalid package location from module registry", format!("Module registry {host} returned invalid source location {} for {name_of} {v}: {e}.", go_quote(&place))))?;
            self.obtain(&inner, dest).map_err(|e| fail("Failed to download module", format!("Could not download module {} ({spot}) source code from {}: {e}.", go_quote(call), go_quote(&with_subdir(&inner, isub.as_deref())))))?;
            let mut dir = dest.to_path_buf();
            for s in [isub, sub].into_iter().flatten() {
                dir = pick(&dir, &s).map_err(globs)?;
            }
            return Ok((dir, Some(v.to_string())));
        }
        if version.is_some() {
            return Err(foreign(source).at(at));
        }
        let (pkg, sub) = locate(source).map_err(|e| misplaced(source, e).at(at))?;
        (self.say)(&format!("Downloading {pkg} for {name}..."));
        self.obtain(&pkg, dest).map_err(|e| fail("Failed to download module", format!("Could not download module {} ({spot}) source code from {}: {e}", go_quote(call), go_quote(&pkg))))?;
        Ok((sub.map_or(Ok(dest.to_path_buf()), |s| pick(dest, &s)).map_err(globs)?, None))
    }
}

impl ModuleSource for Installer<'_> {
    fn installing(&self) -> bool {
        true
    }

    fn locate(&mut self, path: &[Str], source: &str, version: Option<&str>, parent: &Path, at: Range) -> Result<PathBuf, Diag> {
        let name = key(path);
        self.any = true;
        if is_local(source) && version.is_some() {
            return Err(foreign(source).at(at));
        }
        let (dir, got) = if is_local(source) {
            let dir = join(parent, source);
            self.confined(path, &dir, parent, at)?;
            if self.upgrade || self.old.entries.get(&name).is_none_or(|e| e.dir != dir) {
                let shown = if dir.exists() { dir.display().to_string() } else { String::new() };
                (self.say)(format!("- {name} in {shown}").trim_end());
            }
            (dir, None)
        } else {
            let known = self.old.entries.get(&name).filter(|e| {
                let fits = match (version, &e.version) {
                    (Some(c), Some(v)) => Constraint::parse(c).is_ok_and(|c| Version::parse(v).is_some_and(|v| c.allows(&v))),
                    (None, _) => true,
                    _ => false,
                };
                !self.upgrade && fits && e.source == normalize(source) && e.dir.is_dir()
            });
            match known.cloned() {
                Some(e) => (e.dir, e.version),
                None => {
                    let dest = self.new.dir.join(&name);
                    if std::fs::symlink_metadata(&dest).is_ok() {
                        std::fs::remove_dir_all(&dest).map_err(|e| Diag::error("Failed to remove local module cache", format!("Terraform tried to remove {} in order to reinstall this module, but encountered an error: {e}", dest.display())).at(at))?;
                    }
                    // Keys of modules used by tests have directories in them.
                    std::fs::create_dir_all(dest.parent().unwrap_or(&self.new.dir)).map_err(|e| Diag::error("Failed to create module directory", e.to_string()).at(at))?;
                    let r = self.fetch(path, source, version, &dest, at)?;
                    (self.say)(&format!("- {name} in {}", r.0.display()));
                    r
                }
            }
        };
        if !is_local(source) {
            let sub = split_subdir(source).1.map_or(0, |s| Path::new(&s).components().count());
            let mut pkg = dir.clone();
            (0..sub).for_each(|_| { pkg.pop(); });
            self.packages.insert(name.clone(), pkg);
        }
        self.new.entries.insert(name, Entry { source: normalize(source), version: got, dir: dir.clone() });
        Ok(dir)
    }
}

fn escapes(path: &[Str], pkg: &str) -> Diag {
    let module: Vec<String> = path.iter().map(|p| format!("module.{p}")).collect();
    let more = if Path::new(pkg).has_root() { "\n\nTerraform treats absolute filesystem paths as external modules which establish a new module package. To treat this directory as part of the same package as its caller, use a local path starting with either \"./\" or \"../\"." } else { "" };
    Diag::error("Local module path escapes module package", format!("The given source directory for {} would be outside of its containing package {}. Local source addresses starting with \"../\" must stay within the same package that the calling module belongs to.{more}", module.join("."), go_quote(pkg)))
}

/// Finds the modules used by a copy of another configuration, which has not
/// been put in its place yet.
struct Moving<'a> {
    inner: Installer<'a>,
    root: PathBuf,
    package: (PathBuf, String),
    failed: bool,
    found: BTreeMap<String, (String, Option<String>, PathBuf)>,
}

impl ModuleSource for Moving<'_> {
    fn locate(&mut self, path: &[Str], source: &str, version: Option<&str>, parent: &Path, at: Range) -> Result<PathBuf, Diag> {
        let r = (|| {
            if is_local(source) {
                let dir = join(parent, source);
                if !dir.is_dir() && parent.starts_with(&self.package.0) && !dir.starts_with(&self.package.0) {
                    let full: Vec<Str> = std::iter::once("root".into()).chain(path.iter().cloned()).collect();
                    return Err(escapes(&full, &self.package.1));
                }
                self.inner.confined(path, &dir, parent, at)?;
                return Ok((dir, None));
            }
            let dest = self.inner.new.dir.join(format!("root.{}", key(path)));
            let (dir, got) = self.inner.fetch(path, source, version, &dest, at)?;
            self.inner.packages.insert(key(path), dest);
            Ok((dir, got))
        })();
        match r {
            Ok((dir, got)) => {
                let e = Entry { source: normalize(source), version: got.clone(), dir: dir.clone() };
                self.inner.new.entries.insert(key(path), e);
                self.found.insert(key(path), (source.into(), got, dir.clone()));
                Ok(dir)
            }
            Err(e) => {
                self.failed = true;
                Err(e)
            }
        }
    }
}

/// Fills the empty working directory with a copy of another configuration
/// and installs the modules that it uses.
pub fn copy_root(data: &Path, http: &Http, source: &str, say: &dyn Fn(&str), given: crate::early::Given) -> Result<Diags, Diags> {
    let io = |what: &str, p: &Path, e: std::io::Error| Diags::from(Diag::error(what, format!("{}: {e}.", p.display())));
    let here = Path::new(".");
    let own = data.components().next_back().map(|c| c.as_os_str().to_owned());
    let mut entries = std::fs::read_dir(here).map_err(|e| Diag::error("Failed to read target directory", format!("Error reading . to ensure it is empty: {e}.")))?.flatten();
    if entries.any(|e| Some(e.file_name()) != own) {
        return Err(Diag::error("Can't populate non-empty directory", "The target directory . is not empty, so it cannot be initialized with the -from-module=... option.").into());
    }
    let start = if is_local(source) {
        let cwd = std::env::current_dir().map_err(|e| io("Failed to read target directory", here, e))?;
        // Joined this way, the path has no steps to a parent left.
        join(&cwd, source).display().to_string()
    } else {
        source.to_string()
    };
    let temp = data.join("init-from-module");
    if temp.symlink_metadata().is_ok() {
        std::fs::remove_dir_all(&temp).map_err(|e| io("Failed to remove temporary directory", &temp, e))?;
    }
    std::fs::create_dir_all(&temp).map_err(|e| io("Failed to create temporary directory", &temp, e))?;
    let manifest = || Manifest { dir: temp.clone(), entries: BTreeMap::new() };
    let inner = Installer { http, upgrade: true, any: true, old: manifest(), new: manifest(), say, packages: BTreeMap::new() };
    let dest = temp.join("root");
    let name = [Str::from("root")];
    let quiet = Installer { http, upgrade: true, any: true, old: manifest(), new: manifest(), say: &|_| {}, packages: BTreeMap::new() };
    let nowhere = Range { file: crate::hcl::add_source("<main configuration>", ""), start: 0, end: 0 };
    let (dir, _) = quiet.fetch(&name, &start, None, &dest, nowhere)?;
    let pkg = split_subdir(&start).0;
    let mut m = Moving { inner, root: dir.clone(), package: (dest.clone(), pkg.clone()), failed: false, found: BTreeMap::new() };
    // Problems in what was copied come up again once it is in its place.
    let (calls, mut notes) = match crate::config::load(&dir, &mut m, given) {
        Ok(c) => (c.modules[0].calls.values().map(|c| c.source.clone()).collect::<Vec<_>>(), c.warnings),
        Err(d) if m.failed => return Err(d),
        Err(d) => (Vec::new(), d),
    };
    notes.iter_mut().for_each(|d| d.error = false);
    crate::getter::copy_visible(&m.root, here).map_err(|e| io("Failed to copy root module", &m.root, e))?;
    let mut out = Manifest { dir: data.join("modules"), entries: BTreeMap::new() };
    out.entries.insert(String::new(), Entry { source: String::new(), version: None, dir: here.into() });
    let mut bad = Diags::new();
    for source in calls.iter().map(|s| s.replace('\\', "/")).filter(|s| s.starts_with("../")) {
        let (_, sub) = split_subdir(&start);
        let to = slash(&join(Path::new(&sub.unwrap_or_default()), &source));
        if to.starts_with("../") || to == ".." {
            continue;
        }
        let new = if to == "." { pkg.clone() } else { format!("{pkg}//{to}") };
        bad.push(Diag::error("Root module references parent directory", format!("The requested module {} refers to a module via its parent directory. To use this as a new root module this source string must be rewritten as a remote source address, such as {}.", go_quote(&start), go_quote(&new))));
    }
    for (k, (source, version, dir)) in &m.found {
        let parent = k.rsplit_once('.').map_or("", |p| p.0);
        let above = out.entries.get(parent).map_or(here.into(), |e| e.dir.clone());
        let place = if is_local(source) {
            join(&above, source)
        } else {
            let from = temp.join(format!("root.{k}"));
            let to = out.dir.join(k);
            std::fs::create_dir_all(&to).map_err(|e| io("Failed to create module install directory", &to, e))?;
            crate::getter::copy_visible(&from, &to).map_err(|e| io("Failed to copy descendant module", &from, e))?;
            join(&to, &dir.strip_prefix(&from).map(slash).unwrap_or_default())
        };
        out.entries.insert(k.clone(), Entry { source: normalize(source), version: version.clone(), dir: place });
        say(&format!("- {k}"));
    }
    out.write().map_err(|e| Diag::error("Failed to write module manifest", e))?;
    if !bad.is_empty() {
        notes.extend(bad);
        return Err(notes);
    }
    std::fs::remove_dir_all(&temp).map_err(|e| io("Failed to remove temporary directory", &temp, e))?;
    Ok(notes)
}

/// Registry sources are recorded with their host, as Terraform does.
fn normalize(source: &str) -> String {
    let (pkg, sub) = split_subdir(source);
    match registry_address(&pkg) {
        Some((h, id)) => format!("{h}/{id}{}", sub.map_or(String::new(), |s| format!("//{s}"))),
        None if is_local(source) => source.into(),
        None => locate(source).map_or(source.into(), |(p, s)| with_subdir(&p, s.as_deref())),
    }
}

pub fn registry_address(s: &str) -> Option<(String, String)> {
    if s.contains(':') || s.contains('?') || is_local(s) {
        return None;
    }
    let p: Vec<&str> = s.split('/').collect();
    let ok = |p: &[&str]| p.iter().all(|x| !x.is_empty() && x.chars().all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_'));
    match p[..] {
        [a, b, c] if ok(&[a, b, c]) => Some((DEFAULT_HOST.into(), s.into())),
        [h, a, b, c] if h.contains('.') && ok(&[a, b, c]) && !matches!(h, "github.com" | "bitbucket.org" | "gitlab.com") => Some((h.into(), format!("{a}/{b}/{c}"))),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sources_are_classified() {
        assert_eq!(join(Path::new("."), "./mod"), Path::new("mod"));
        assert_eq!(join(Path::new("a/b"), "../c"), Path::new("a/c"));
        assert_eq!(join(Path::new("a"), "../../c"), Path::new("../c"));
        assert_eq!(normalize("hashicorp/consul/aws//m"), "registry.terraform.io/hashicorp/consul/aws//m");
        assert_eq!(registry_address("github.com/a/b/c"), None);
        assert_eq!(registry_address("reg.example.com/a/b/c"), Some(("reg.example.com".into(), "a/b/c".into())));
    }
}
