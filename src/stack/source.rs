//! Source addresses as source bundles write them.

use crate::value::go_quote;
use crate::version::Version;

const DEFAULT_HOST: &str = "registry.terraform.io";

/// Where a configuration says to find something.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Source {
    Local(String),
    /// A module registry package and a path in it; needs a version.
    Registry { package: String, sub: String },
    /// A package address, with its type if that is not the URL's scheme.
    Remote { package: String, sub: String },
}

/// An address that says exactly which code is meant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Final {
    Local(String),
    Registry { package: String, version: Version, sub: String },
    Remote { package: String, sub: String },
}

fn is_local(s: &str) -> bool {
    s.starts_with("./") || s.starts_with("../")
}

/// `path.Clean` for slash-separated relative paths.
fn clean(p: &str) -> String {
    let mut out: Vec<&str> = Vec::new();
    for c in p.split('/').filter(|c| !c.is_empty() && *c != ".") {
        match (c, out.last()) {
            ("..", Some(l)) if *l != ".." => drop(out.pop()),
            _ => out.push(c),
        }
    }
    if out.is_empty() { ".".into() } else { out.join("/") }
}

fn local_form(p: &str) -> String {
    match p {
        ".." => "../".into(),
        "." => "./".into(),
        p if is_local(p) => p.into(),
        p => format!("./{p}"),
    }
}

fn sub_path(given: &str) -> Result<String, String> {
    let bad = || "invalid sub-path: must be slash-separated relative path without any .. or . segments".to_string();
    if given.is_empty() {
        return Ok(String::new());
    }
    if given == "." || given.split('/').any(|p| matches!(p, "" | "." | "..")) {
        return Err(bad());
    }
    Ok(given.into())
}

/// The package and the sub-path of an address written with `//`.
fn split(s: &str) -> (String, &str, &str) {
    let stop = s.find('?').unwrap_or(s.len());
    let from = s[..stop].find("://").map_or(0, |i| i + 3);
    let Some(i) = s[from..stop].find("//").map(|i| i + from) else { return (s[..stop].into(), "", &s[stop..]) };
    (s[..i].into(), &s[i + 2..stop], &s[stop..])
}

/// A module registry package address, without the default host.
fn registry_package(s: &str) -> Option<String> {
    let (host, id) = crate::modules::registry_address(s)?;
    let id = id.strip_prefix(&format!("{host}/")).unwrap_or(&id);
    Some(if host == DEFAULT_HOST { id.to_string() } else { format!("{host}/{id}") })
}

fn parse_local(s: &str) -> Result<String, String> {
    if s.contains([':', '\\']) {
        return Err("must be a relative path using forward-slash separators between segments, like in a relative URL".into());
    }
    let canon = local_form(&clean(s));
    if canon != s {
        return Err(format!("relative path must be written in canonical form {}", go_quote(&canon)));
    }
    Ok(canon)
}

fn parse_remote(given: &str) -> Result<(String, String), String> {
    let mut s = given.to_string();
    for (prefix, site) in [("github.com/", "GitHub.com"), ("gitlab.com/", "GitLab.com")] {
        if !given.starts_with(prefix) {
            continue;
        }
        let (url, query) = given.split_once('?').map_or((given, String::new()), |(u, q)| (u, format!("?{q}")));
        let parts: Vec<&str> = url.split('/').collect();
        if parts.len() < 3 {
            return Err(format!("{site} shorthand addresses must start with {prefix}organization/repository"));
        }
        let mut full = format!("https://{}", parts[..3].join("/"));
        if !full.ends_with("git") {
            full.push_str(".git");
        }
        if parts.len() > 3 {
            full = format!("{full}//{}", parts[3..].join("/"));
        }
        s = format!("git::{full}{query}");
    }
    let (package, sub, query) = split(&s);
    let sub = sub_path(sub)?;
    let (kind, url) = match package.split_once("::") {
        Some((k, u)) if !k.is_empty() && k.chars().all(|c| c.is_ascii_alphanumeric()) => (k.to_lowercase(), u),
        _ => (String::new(), package.as_str()),
    };
    let Some((scheme, rest)) = url.split_once("://").filter(|(a, _)| !a.is_empty()) else {
        return Err("must contain an absolute URL with a scheme".into());
    };
    let scheme = scheme.to_lowercase();
    if rest.split(['/', '?']).next().is_some_and(|a| a.contains('@')) && !(scheme == "ssh" && !rest.split('/').next().unwrap_or("").contains(':')) {
        return Err("must not use username or password in URL portion".into());
    }
    if !kind.is_empty() && kind == scheme {
        return Err(format!("don't specify redundant {} source type for {} URL", go_quote(&kind), go_quote(&scheme)));
    }
    let kind = if kind.is_empty() { scheme.clone() } else { kind };
    match kind.as_str() {
        "git" if !matches!(scheme.as_str(), "https" | "ssh") => return Err("a Git repository URL must use either the https or ssh scheme".into()),
        "git" => {
            for (k, _) in query.trim_start_matches('?').split('&').filter(|p| !p.is_empty()).map(|p| p.split_once('=').unwrap_or((p, ""))) {
                if k != "ref" {
                    return Err(format!("a Git repository URL's query string may include only the argument 'ref', not {}", go_quote(k)));
                }
            }
        }
        "https" => {}
        "http" => return Err("source package addresses may not use unencrypted HTTP".into()),
        _ if kind == scheme => return Err(format!("unsupported URL scheme {}", go_quote(&scheme))),
        _ => return Err(format!("unsupported package source type {}", go_quote(&kind))),
    }
    let prefix = if kind == scheme { String::new() } else { format!("{kind}::") };
    Ok((format!("{prefix}{scheme}://{rest}{query}"), sub))
}

/// The package address with a sub-path put back before any query.
pub fn with_sub(package: &str, sub: &str) -> String {
    crate::getter::with_subdir(package, Some(sub).filter(|s| !s.is_empty()))
}

impl Source {
    pub fn parse(given: &str) -> Result<Source, String> {
        if given.trim() != given {
            return Err("source address must not have leading or trailing spaces".into());
        }
        if given.is_empty() {
            return Err("a valid source address is required".into());
        }
        if is_local(given) || given == "." || given == ".." {
            return parse_local(given).map(Source::Local).map_err(|e| format!("invalid local source address {}: {e}", go_quote(given)));
        }
        let (head, sub, query) = split(given);
        if let Some(package) = registry_package(&head).filter(|_| query.is_empty()) {
            return sub_path(sub).map(|sub| Source::Registry { package, sub }).map_err(|e| format!("invalid module registry source address {}: {e}", go_quote(given)));
        }
        parse_remote(given).map(|(package, sub)| Source::Remote { package, sub }).map_err(|e| format!("invalid remote source address {}: {e}", go_quote(given)))
    }

    pub fn takes_version(&self) -> bool {
        matches!(self, Source::Registry { .. })
    }
}

impl std::fmt::Display for Source {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Source::Local(p) => f.write_str(p),
            Source::Registry { package, sub } | Source::Remote { package, sub } => f.write_str(&with_sub(package, sub)),
        }
    }
}

fn join(base: &str, rel: &str) -> Result<String, String> {
    let joined = clean(&format!("{base}/{rel}"));
    match joined.as_str() {
        "." => Ok(String::new()),
        j if j == ".." || j.starts_with("../") => Err(format!("relative path {rel} traverses up too many levels from source path {base}")),
        j => Ok(j.into()),
    }
}

impl Final {
    /// Resolves a local path against this address.
    pub fn relative(&self, rel: &str) -> Result<Final, String> {
        let wrap = |e: String| format!("invalid traversal from {self}: {e}");
        Ok(match self {
            Final::Local(base) => Final::Local(local_form(&clean(&format!("{base}/{rel}")))),
            Final::Registry { package, version, sub } => Final::Registry { package: package.clone(), version: version.clone(), sub: join(sub, rel).map_err(wrap)? },
            Final::Remote { package, sub } => Final::Remote { package: package.clone(), sub: join(sub, rel).map_err(wrap)? },
        })
    }

    pub fn filename(&self) -> &str {
        let p = match self {
            Final::Local(p) => p,
            Final::Registry { sub, .. } | Final::Remote { sub, .. } => sub,
        };
        p.rsplit('/').next().unwrap_or(p)
    }
}

impl std::fmt::Display for Final {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Final::Local(p) => f.write_str(p),
            Final::Remote { package, sub } => f.write_str(&with_sub(package, sub)),
            Final::Registry { package, version, sub } if sub.is_empty() => write!(f, "{package}@{version}"),
            Final::Registry { package, version, sub } => write!(f, "{package}@{version}//{sub}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn addresses_read_and_print() {
        let s = |a: &str| Source::parse(a).map(|s| s.to_string());
        assert_eq!(s("./a/b"), Ok("./a/b".into()));
        assert!(s("./a/../b").is_err());
        assert_eq!(s("github.com/o/r/m?ref=v1"), Ok("git::https://github.com/o/r.git//m?ref=v1".into()));
        assert_eq!(s("registry.terraform.io/a/b/c//x"), Ok("a/b/c//x".into()));
        let base = Final::Remote { package: "git::https://example.test/x.git".into(), sub: "s".into() };
        assert_eq!(base.relative("./m").map(|a| a.to_string()), Ok("git::https://example.test/x.git//s/m".into()));
        assert!(base.relative("../../m").is_err());
    }
}
