//! Source bundles: the directory of module packages that stack configurations
//! are read from, described by `terraform-sources.json`.

use crate::json::Json;
use crate::version::{Constraint, Version};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

const MANIFEST: &str = "terraform-sources.json";

pub struct Bundle {
    pub root: PathBuf,
    /// Remote package address to the directory that holds it.
    pub packages: BTreeMap<String, String>,
    /// Registry and component packages: version to remote source address.
    pub versions: BTreeMap<String, BTreeMap<Version, String>>,
}

impl Bundle {
    pub fn open(dir: &Path) -> Result<Bundle, String> {
        let root = std::path::absolute(dir).map_err(|e| format!("cannot resolve base directory: {e}"))?;
        if let Err(e) = std::fs::metadata(&root) {
            let at = root.display().to_string();
            return Err(format!("cannot open bundle root directory {}: open {at}: {}", crate::value::go_quote(&at), crate::registry::plain(&e)));
        }
        let path = root.join(MANIFEST);
        let text = std::fs::read_to_string(&path).map_err(|e| format!("cannot read manifest: openat {MANIFEST}: {}", crate::registry::plain(&e)))?;
        let j = Json::parse(&text).map_err(|e| format!("invalid manifest: {e}"))?;
        let format = j.get("terraform_source_bundle").and_then(Json::as_i64).unwrap_or(0);
        if format != 1 {
            return Err(format!("invalid manifest: unsupported format version {format}"));
        }
        let text = |j: &Json, k: &str| j.get(k).and_then(Json::as_str).unwrap_or("").to_string();
        let list = |k: &str| j.get(k).map(Json::as_arr).unwrap_or(&[]).to_vec();
        let mut packages = BTreeMap::new();
        for p in list("packages") {
            let local = text(&p, "local");
            if local.is_empty() || local == "." || local == ".." || local.contains(['/', '\\']) {
                return Err(format!("invalid package directory name {}", crate::value::go_quote(&local)));
            }
            packages.insert(text(&p, "source"), local);
        }
        let mut versions: BTreeMap<String, BTreeMap<Version, String>> = BTreeMap::new();
        for p in list("registry").iter().chain(&list("components")) {
            let all = versions.entry(text(p, "source")).or_default();
            for (v, m) in p.get("versions").map(Json::as_obj).unwrap_or(&[]) {
                let v = Version::parse(v).ok_or_else(|| format!("invalid registry package version {}", crate::value::go_quote(v)))?;
                all.insert(v, text(m, "source"));
            }
        }
        Ok(Bundle { root, packages, versions })
    }

    /// The directory of a remote source such as `git::https://host/r.git//sub?ref=v1`.
    fn remote(&self, source: &str) -> Result<PathBuf, String> {
        let (package, sub) = crate::getter::split_subdir(source);
        let local = self.packages.get(&package).ok_or_else(|| format!("source bundle does not include {package}"))?;
        let mut out = self.root.join(local);
        out.extend(sub.iter().flat_map(|s| s.split('/')).filter(|s| !s.is_empty()));
        Ok(out)
    }

    /// The directory or file an exact address stands for.
    pub fn path_of(&self, source: &crate::stack::source::Final) -> Result<PathBuf, String> {
        use crate::stack::source::Final;
        let under = |mut out: PathBuf, sub: &str| {
            out.extend(sub.split('/').filter(|s| !s.is_empty()));
            out
        };
        match source {
            Final::Local(p) => Ok(PathBuf::from(p)),
            Final::Remote { package, sub } => {
                let local = self.packages.get(package).ok_or_else(|| format!("source bundle does not include {package}"))?;
                Ok(under(self.root.join(local), sub))
            }
            Final::Registry { package, version, sub } => {
                let (real, inner) = self.registry_source(package, version).ok_or_else(|| format!("source bundle does not include {package} v{version}"))?;
                let local = self.packages.get(&real).ok_or_else(|| format!("source bundle does not include {real}"))?;
                Ok(under(under(self.root.join(local), &inner), sub))
            }
        }
    }

    /// The package and sub-path a registry version was fetched from.
    pub fn registry_source(&self, package: &str, version: &Version) -> Option<(String, String)> {
        let source = self.versions.get(package)?.get(version)?;
        let (package, sub) = crate::getter::split_subdir(source);
        Some((package, sub.unwrap_or_default()))
    }

    pub fn registry_versions(&self, package: &str) -> Vec<Version> {
        self.versions.get(package).map(|v| v.keys().cloned().collect()).unwrap_or_default()
    }

    /// Where the source address of a file or directory is found. `versions`
    /// narrows the choice for registry sources.
    pub fn locate(&self, source: &str, versions: &str) -> Result<PathBuf, String> {
        if source.starts_with("./") || source.starts_with("../") {
            if !versions.is_empty() {
                return Err("invalid source address: can't use version constraints with this source type".into());
            }
            return Ok(PathBuf::from(source));
        }
        let (package, sub) = crate::getter::split_subdir(source);
        if !package.contains("::") && !package.contains("://") {
            let all = self.versions.get(&package).ok_or_else(|| format!("specified source is not available: source bundle does not include {package}"))?;
            let want = match versions {
                "" => Constraint::default(),
                v => Constraint::parse(v).map_err(|e| format!("invalid source address: invalid version constraints: {e}"))?,
            };
            let all_versions: Vec<Version> = all.keys().cloned().collect();
            let v = crate::registry::newest(&all_versions, &want).ok_or_else(|| format!("specified source is not available: source bundle does not include {package}"))?;
            let mut out = self.remote(&all[&v])?;
            out.extend(sub.iter().flat_map(|s| s.split('/')).filter(|s| !s.is_empty()));
            return Ok(out);
        }
        if !versions.is_empty() {
            return Err("invalid source address: can't use version constraints with this source type".into());
        }
        self.remote(source)
    }
}
