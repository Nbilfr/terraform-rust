//! Module packages from outside a registry: git, Mercurial, HTTP, S3, GCS and
//! directories on this computer.

use crate::backend::web::{self, Client};
use crate::registry::{install_locked, unzip, Http};
use crate::value::go_quote;
use std::io::Read;
use std::path::{Component, Path, PathBuf};
use std::process::Command;

const MAX: u64 = 2 << 30;

/// Longer suffixes come first, since a name may end in several of them.
const ARCHIVES: [&str; 11] = ["tar.tbz2", "tar.bz2", "tar.gz", "tar.xz", "tbz2", "tgz", "txz", "zip", "bz2", "gz", "xz"];

/// Why an address cannot be turned into a package location.
#[derive(Debug, PartialEq)]
pub enum Bad {
    /// Looks like a local path that lacks its `./`.
    Relative(String),
    Other(String),
}

impl std::fmt::Display for Bad {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Bad::Relative(s) => write!(f, "Terraform cannot detect a supported external module source type for {s}"),
            Bad::Other(s) => f.write_str(s),
        }
    }
}

/// Separates a `//subdir` suffix, keeping any query with the package.
pub fn split_subdir(s: &str) -> (String, Option<String>) {
    let stop = s.find('?').unwrap_or(s.len());
    let from = s[..stop].find("://").map_or(0, |i| i + 3);
    let Some(i) = s[from..stop].find("//").map(|i| i + from) else { return (s.into(), None) };
    (format!("{}{}", &s[..i], &s[stop..]), Some(clean(&s[i + 2..stop])).filter(|s| !s.is_empty() && s != "."))
}

fn clean(p: &str) -> String {
    let mut out: Vec<&str> = Vec::new();
    for c in p.split('/').filter(|c| !c.is_empty() && *c != ".") {
        match (c, out.last()) {
            ("..", Some(l)) if *l != ".." => drop(out.pop()),
            _ => out.push(c),
        }
    }
    out.join("/")
}

/// Puts a subdirectory back where `split_subdir` found it.
pub fn with_subdir(pkg: &str, sub: Option<&str>) -> String {
    let Some(sub) = sub else { return pkg.into() };
    let (base, query) = pkg.split_at(pkg.find('?').unwrap_or(pkg.len()));
    format!("{base}//{sub}{query}")
}

fn forced(s: &str) -> (Option<&str>, &str) {
    match s.split_once("::") {
        Some((f, rest)) if !f.is_empty() && !rest.is_empty() && f.chars().all(|c| c.is_ascii_alphanumeric()) => (Some(f), rest),
        _ => (None, s),
    }
}

fn scheme(s: &str) -> Option<&str> {
    let (a, _) = s.split_once(':')?;
    (a.starts_with(|c: char| c.is_ascii_alphabetic()) && a.chars().all(|c| c.is_ascii_alphanumeric() || "+-.".contains(c))).then_some(a)
}

/// Turns any way to write a source into a URL with an explicit scheme, and
/// the directory to use within the package.
pub fn normalize(raw: &str) -> Result<(String, Option<String>), Bad> {
    let (pkg, sub) = split_subdir(raw);
    let up = |s: &Option<String>| s.as_deref().is_some_and(|s| s == ".." || s.starts_with("../"));
    if up(&sub) {
        return Err(Bad::Other(format!("subdirectory path {} leads outside of the module package", go_quote(sub.as_deref().unwrap_or("")))));
    }
    let (force, src) = forced(&pkg);
    // An address such as host.name:path is for SSH, although it could be read
    // as having a scheme with dots.
    if scheme(src).is_some() {
        return Ok((pkg, sub));
    }
    let (found, inner) = split_subdir(&detect(src)?);
    let (own, url) = forced(&found);
    let url = match force.or(own) {
        Some(f) => format!("{f}::{url}"),
        None => url.into(),
    };
    let sub = match (inner, sub) {
        (Some(a), Some(b)) => Some(clean(&format!("{a}/{b}"))),
        (a, b) => a.or(b),
    };
    if up(&sub) {
        return Err(Bad::Other(format!("detected subdirectory path {} of {} leads outside of the module package", go_quote(sub.as_deref().unwrap_or("")), go_quote(&url))));
    }
    Ok((url, sub))
}

fn detect(src: &str) -> Result<String, Bad> {
    let other = |s: &str| Err(Bad::Other(s.into()));
    let (path, query) = src.split_at(src.find('?').unwrap_or(src.len()));
    if src.starts_with("github.com/") {
        let p: Vec<&str> = path.split('/').collect();
        if p.len() < 3 {
            return other("GitHub URLs should be github.com/username/repo");
        }
        let repo = p[..3].join("/");
        let git = if repo.ends_with(".git") { "" } else { ".git" };
        let sub = if p.len() > 3 { format!("//{}", p[3..].join("/")) } else { String::new() };
        return Ok(format!("git::https://{repo}{git}{sub}{query}"));
    }
    if let Some((user, rest)) = src.split_once('@').filter(|(u, _)| !u.is_empty()) {
        if let Some((host, path)) = rest.split_once(':').filter(|(h, p)| !h.is_empty() && !p.trim_start_matches('/').is_empty()) {
            if user == "git" {
                return Ok(format!("git::ssh://git@{host}/{}", path.strip_prefix('/').unwrap_or(path)));
            }
        }
    }
    if src.starts_with("bitbucket.org/") {
        return Ok(format!("git::https://{path}{}{query}", if path.ends_with(".git") { "" } else { ".git" }));
    }
    if src.contains("googleapis.com/") {
        let p: Vec<&str> = src.split('/').collect();
        if p.len() < 5 {
            return other("URL is not a valid GCS URL");
        }
        return Ok(format!("gcs::https://www.googleapis.com/storage/{}/{}/{}", p[2], p[3], p[4..].join("/")));
    }
    if src.contains(".amazonaws.com/") {
        let (host, rest) = src.split_once('/').unwrap_or((src, ""));
        return match host.split('.').collect::<Vec<_>>()[..] {
            [region, _, _] => Ok(format!("s3::https://{region}.amazonaws.com/{rest}")),
            [bucket, region, _, _] => Ok(format!("s3::https://{region}.amazonaws.com/{bucket}/{rest}")),
            [bucket, "s3", region, _, _] => Ok(format!("s3::https://s3.{region}.amazonaws.com/{bucket}/{rest}")),
            _ => other("URL is not a valid S3 URL"),
        };
    }
    if !Path::new(src).is_absolute() {
        return Err(Bad::Relative(src.into()));
    }
    Ok(if cfg!(windows) { format!("file://{}", src.replace('\\', "/")) } else { format!("file://{src}") })
}

/// The parts of a URL that matter here.
#[derive(Clone)]
struct Url {
    scheme: String,
    /// Up to the path, without a trailing slash.
    base: String,
    path: String,
    query: Vec<(String, String)>,
    fragment: String,
}

impl Url {
    fn parse(s: &str) -> Result<Url, String> {
        let (s, fragment) = s.split_once('#').unwrap_or((s, ""));
        let (s, query) = s.split_once('?').unwrap_or((s, ""));
        let query = query.split('&').filter(|p| !p.is_empty()).map(|p| p.split_once('=').unwrap_or((p, ""))).map(|(k, v)| (k.into(), v.into())).collect();
        let fragment = fragment.to_string();
        // A drive letter is not a scheme.
        if cfg!(windows) && s.as_bytes().get(1) == Some(&b':') {
            return Ok(Url { scheme: "file".into(), base: "file://".into(), path: s.replace('\\', "/"), query, fragment });
        }
        let kind = scheme(s).ok_or_else(|| format!("invalid source address: {s}"))?;
        let rest = s[kind.len() + 1..].strip_prefix("//").ok_or_else(|| format!("invalid source address: {s}"))?;
        let at = if kind == "file" && cfg!(windows) && rest.as_bytes().get(1) == Some(&b':') { 0 } else { rest.find('/').unwrap_or(rest.len()) };
        Ok(Url { scheme: kind.to_ascii_lowercase(), base: format!("{kind}://{}", &rest[..at]), path: rest[at..].into(), query, fragment })
    }

    /// Removes a parameter and returns its decoded value.
    fn take(&mut self, k: &str) -> Option<String> {
        let v = self.query.iter().find(|q| q.0 == k).map(|q| web::unescape_url(&q.1.replace('+', "%20")));
        self.query.retain(|q| q.0 != k);
        v.filter(|v| !v.is_empty())
    }

    fn host(&self) -> &str {
        let h = &self.base[self.base.find("://").map_or(0, |i| i + 3)..];
        h.rsplit_once('@').map_or(h, |(_, h)| h)
    }

    /// The user information, and the URL without it.
    fn login(&self) -> (Option<(String, String)>, Url) {
        let Some((a, host)) = self.base.split_once("://").and_then(|(_, h)| h.rsplit_once('@')) else { return (None, self.clone()) };
        let (u, p) = a.split_once(':').unwrap_or((a, ""));
        (Some((web::unescape_url(u), web::unescape_url(p))), Url { base: format!("{}://{host}", self.scheme), ..self.clone() })
    }
}

impl std::fmt::Display for Url {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}{}", self.base, self.path)?;
        for (i, (k, v)) in self.query.iter().enumerate() {
            write!(f, "{}{k}={v}", if i == 0 { '?' } else { '&' })?;
        }
        Ok(())
    }
}

/// Fetches a package into a directory that does not exist yet.
pub fn download(http: &Http, addr: &str, dest: &Path) -> Result<(), String> {
    fetch(http, addr, dest, 0)
}

fn fetch(http: &Http, addr: &str, dest: &Path, hops: usize) -> Result<(), String> {
    let (pkg, sub) = split_subdir(addr);
    if let Some(sub) = sub {
        // Only part of the package is wanted, so the rest goes elsewhere.
        let name = dest.file_name().unwrap_or_default().to_string_lossy().into_owned();
        let whole = dest.with_file_name(format!(".{name}.pkg"));
        discard(&whole)?;
        let r = fetch(http, &pkg, &whole, hops).and_then(|()| {
            let from = pick(&whole, &sub)?;
            install_locked(dest, |d| copy(&from, d).map_err(|e| format!("copying {}: {e}", from.display())))
        });
        return r.and(discard(&whole));
    }
    let (force, src) = forced(&pkg);
    let mut u = Url::parse(src)?;
    let kind = force.map_or(u.scheme.clone(), String::from);
    let archive = match u.take("archive") {
        Some(a) if matches!(&*a, "0" | "f" | "F" | "false" | "FALSE" | "False") => None,
        Some(a) if ARCHIVES.contains(&&*a) => Some(a),
        Some(_) => None,
        None => ARCHIVES.iter().find(|a| u.path.strip_suffix(*a).is_some_and(|p| p.ends_with('.'))).map(|a| a.to_string()),
    };
    let sum = u.take("checksum");
    let Some(archive) = archive else {
        if sum.is_some() {
            return Err("checksum cannot be specified for directory download".into());
        }
        return directory(http, &kind, &u, dest, hops).map_err(|e| if e.starts_with("download not supported for scheme") { e } else { format!("error downloading '{}': {e}", hidden(&u)) });
    };
    let data = file(http, &kind, &u, dest)?;
    if let Some(s) = sum {
        verify(http, &s, &data, &u)?;
    }
    install_locked(dest, |d| unpack(&archive, &data, d))
}

/// A URL that is safe to show.
fn hidden(u: &Url) -> String {
    let mut u = u.clone();
    if let (Some((user, pass)), plain) = u.login() {
        let host = plain.host().to_string();
        u.base = format!("{}://{}{}@{host}", u.scheme, user, if pass.is_empty() { "" } else { ":redacted" });
    }
    for (k, v) in &mut u.query {
        if matches!(&**k, "sshkey" | "aws_access_key_id" | "aws_access_key_secret" | "aws_access_token") {
            *v = "redacted".into();
        }
    }
    u.path = u.path.replace(' ', "%20");
    if cfg!(windows) && u.scheme == "file" && u.path.as_bytes().get(2) == Some(&b':') {
        u.path.remove(0);
    }
    u.to_string()
}

fn discard(p: &Path) -> Result<(), String> {
    if std::fs::symlink_metadata(p).is_err() {
        return Ok(());
    }
    std::fs::remove_dir_all(p).map_err(|e| format!("cannot remove {}: {e}", p.display()))
}

/// Copies the contents of a directory into another one.
pub fn copy(from: &Path, to: &Path) -> std::io::Result<()> {
    copy_if(from, to, &|_| true)
}

/// Like `copy`, but leaves out everything whose name starts with a dot.
pub fn copy_visible(from: &Path, to: &Path) -> std::io::Result<()> {
    copy_if(from, to, &|n| !n.starts_with('.'))
}

fn copy_if(from: &Path, to: &Path, want: &dyn Fn(&str) -> bool) -> std::io::Result<()> {
    for e in std::fs::read_dir(from)? {
        let e = e?;
        if !want(&e.file_name().to_string_lossy()) {
            continue;
        }
        let (src, dst) = (e.path(), to.join(e.file_name()));
        if src.is_dir() {
            std::fs::create_dir_all(&dst)?;
            copy_if(&src, &dst, want)?;
        } else {
            std::fs::copy(&src, &dst)?;
        }
    }
    Ok(())
}

// ---- Getters ----

fn directory(http: &Http, kind: &str, u: &Url, dest: &Path, hops: usize) -> Result<(), String> {
    std::fs::create_dir_all(dest.parent().unwrap_or(Path::new("."))).map_err(|e| e.to_string())?;
    match kind {
        "git" => git(u, dest),
        "hg" => hg(u, dest),
        "s3" => tree(dest, &S3::new(u)?.all()?),
        "gcs" => tree(dest, &gcs(u)?.1),
        "file" => {
            let from = local(u);
            match std::fs::metadata(&from) {
                Err(e) => Err(format!("source path error: {}", crate::registry::stat_error(&from, &e))),
                Ok(m) if !m.is_dir() => Err("source path must be a directory".into()),
                Ok(_) => link(&from, dest),
            }
        }
        "http" | "https" => {
            // The server says where the package really is.
            if hops >= 10 {
                return Err(format!("too many X-Terraform-Get redirects: {}", hops + 1));
            }
            let mut ask = u.clone();
            ask.query.push(("terraform-get".into(), "1".into()));
            let (at, body) = request(http, &ask, Some("X-Terraform-Get"))?;
            let at = match at.filter(|a| !a.is_empty()) {
                Some(a) => a,
                None => {
                    let page = String::from_utf8_lossy(&body);
                    match meta(&page) {
                        Some(a) => a,
                        None => return Err(unreadable(&body).unwrap_or_else(|| "no source URL was returned".into())),
                    }
                }
            };
            // Upstream takes no path relative to the one that was asked.
            if at.starts_with("./") || at.starts_with("../") {
                // The subdirectory has been set aside by the time this is noticed.
                return Err(format!("invalid source string: {}", at.split_once("//").map_or(&*at, |p| p.0)));
            }
            let at = crate::registry::absolute(&at, &u.to_string());
            let (pkg, sub) = normalize(&at).map_err(|e| e.to_string())?;
            fetch(http, &with_subdir(&pkg, sub.as_deref()), dest, hops + 1)
        }
        _ => Err(format!("download not supported for scheme '{kind}'")),
    }
}

/// A single file, which is an archive to unpack.
fn file(http: &Http, kind: &str, u: &Url, dest: &Path) -> Result<Vec<u8>, String> {
    match kind {
        "http" | "https" => Ok(request(http, u, None)?.1),
        "file" => std::fs::read(local(u)).map_err(|e| format!("source path error: {}", crate::registry::stat_error(&local(u), &e))),
        "s3" => {
            let s = S3::new(u)?;
            s.get(&s.path, s.version.as_deref())
        }
        "gcs" => gcs_file(u),
        "git" | "hg" => {
            // The last part of the path is a file inside the repository.
            let (repo, name) = u.path.rsplit_once('/').ok_or("invalid source address")?;
            let base = dest.file_name().unwrap_or_default().to_string_lossy().into_owned();
            let tmp = dest.with_file_name(format!(".{base}.repo"));
            discard(&tmp)?;
            let r = directory(http, kind, &Url { path: repo.into(), ..u.clone() }, &tmp, 0).and_then(|()| std::fs::read(tmp.join(name)).map_err(|e| format!("{name}: {e}")));
            discard(&tmp)?;
            r
        }
        _ => Err(format!("download not supported for scheme '{kind}'")),
    }
}

fn local(u: &Url) -> PathBuf {
    PathBuf::from(web::unescape_url(&u.path))
}

/// Makes a local directory available without copying it, so that later changes
/// to it are seen.
fn link(from: &Path, dest: &Path) -> Result<(), String> {
    #[cfg(unix)]
    return std::os::unix::fs::symlink(from, dest).map_err(|e| format!("linking {}: {e}", from.display()));
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        // A junction needs no special rights, unlike a symbolic link. Quotes
        // cannot be part of a path, so quoting is all that is needed, except
        // for variables, which are expanded even then.
        let (a, b) = (dest.display().to_string().replace('/', "\\"), from.display().to_string().replace('/', "\\"));
        if !a.contains('%') && !b.contains('%') {
            let o = Command::new("cmd").raw_arg(format!("/d /c mklink /J \"{a}\" \"{b}\"")).output();
            if o.is_ok_and(|o| o.status.success()) {
                return Ok(());
            }
        }
        crate::registry::link_package(from, dest)
    }
}

/// Writes the files of a package.
fn tree(dest: &Path, files: &[(String, Vec<u8>)]) -> Result<(), String> {
    install_locked(dest, |d| {
        files.iter().try_for_each(|(name, data)| {
            let p = d.join(safe(name)?);
            let io = |e: std::io::Error| format!("writing {}: {e}", p.display());
            std::fs::create_dir_all(p.parent().unwrap_or(d)).map_err(io)?;
            std::fs::write(&p, data).map_err(io)
        })
    })
}

fn safe(name: &str) -> Result<&Path, String> {
    let p = Path::new(name);
    if p.components().any(|c| !matches!(c, Component::Normal(_) | Component::CurDir)) {
        return Err(format!("the package contains an unsafe path {}", go_quote(name)));
    }
    Ok(p)
}

// ---- HTTP ----

fn request(http: &Http, u: &Url, header: Option<&str>) -> Result<(Option<String>, Vec<u8>), String> {
    let (login, plain) = u.login();
    let login = login.or_else(|| netrc(plain.host()));
    let url = plain.to_string();
    if login.is_none() && u.scheme == "https" {
        return match header {
            Some(h) => http.page(&url, h),
            None => Ok((None, http.get(&url, MAX)?)),
        };
    }
    let h: Vec<(String, String)> = login.iter().map(|(u, p)| ("Authorization".into(), format!("Basic {}", web::b64(format!("{u}:{p}"))))).collect();
    let r = Client::plain().send("GET", &url, &h, None)?;
    if !r.ok() {
        return Err(format!("bad response code: {}", r.status));
    }
    Ok((header.and_then(|h| r.header(h)).map(String::from), r.body))
}

/// The credentials for a host in the user's netrc file.
fn netrc(host: &str) -> Option<(String, String)> {
    let home = || std::env::var_os(if cfg!(windows) { "USERPROFILE" } else { "HOME" }).map(PathBuf::from);
    let path = match std::env::var_os("NETRC").filter(|v| !v.is_empty()) {
        Some(p) => PathBuf::from(p),
        None => home()?.join(if cfg!(windows) { "_netrc" } else { ".netrc" }),
    };
    netrc_entry(&std::fs::read_to_string(path).ok()?, host.split(':').next().unwrap_or(host))
}

fn netrc_entry(text: &str, host: &str) -> Option<(String, String)> {
    let mut words = text.lines().filter(|l| !l.trim_start().starts_with('#')).flat_map(str::split_whitespace);
    let (mut ours, mut user, mut pass) = (false, None, None);
    while let Some(w) = words.next() {
        match w {
            "machine" | "default" => {
                if ours && user.is_some() {
                    break;
                }
                ours = w == "default" || words.next() == Some(host);
            }
            "login" if ours => user = words.next(),
            "password" if ours => pass = words.next(),
            "login" | "password" | "account" => drop(words.next()),
            _ => {}
        }
    }
    Some((user?.into(), pass.unwrap_or("").into()))
}

/// Why a page that is not text cannot be read for tags, as an XML reader puts it.
fn unreadable(body: &[u8]) -> Option<String> {
    // Characters are checked a run of text at a time, once it has all been read.
    let text = &body[..body.iter().position(|b| *b == b'<').unwrap_or(body.len())];
    let line = 1 + text.iter().filter(|b| **b == b'\n').count();
    let valid = std::str::from_utf8(text).map_or_else(|e| e.valid_up_to(), str::len);
    let odd = std::str::from_utf8(&text[..valid]).unwrap_or_default().chars().find(|c| !matches!(c, '\t' | '\n' | '\r' | ' '..='\u{d7ff}' | '\u{e000}'..='\u{fffd}' | '\u{10000}'..));
    let why = match odd {
        Some(c) => format!("illegal character code U+{:04X}", c as u32),
        None if valid < text.len() => "invalid UTF-8".into(),
        None => return None,
    };
    Some(format!("XML syntax error on line {line}: {why}"))
}

/// The location named by a `terraform-get` tag in the head of a page.
fn meta(page: &str) -> Option<String> {
    let tags = regex::Regex::new(r#"(?is)<(/?[a-z]+)((?:"[^"]*"|'[^']*'|[^>"'])*)>"#).ok()?;
    let attrs = regex::Regex::new(r#"(?is)([a-z-]+)\s*=\s*(?:"([^"]*)"|'([^']*)')"#).ok()?;
    for t in tags.captures_iter(page) {
        match &*t[1].to_ascii_lowercase() {
            "body" | "/head" => return None,
            "meta" => {
                let get = |n: &str| attrs.captures_iter(t.get(2).map_or("", |m| m.as_str())).find(|a| a[1].eq_ignore_ascii_case(n)).and_then(|a| a.get(2).or(a.get(3))).map(|m| m.as_str().to_string());
                if get("name").as_deref() == Some("terraform-get") {
                    if let Some(c) = get("content").filter(|c| !c.is_empty()) {
                        return Some(c.replace("&quot;", "\"").replace("&#39;", "'").replace("&lt;", "<").replace("&gt;", ">").replace("&amp;", "&"));
                    }
                }
            }
            _ => {}
        }
    }
    None
}

// ---- Checksums ----

fn verify(http: &Http, want: &str, data: &[u8], u: &Url) -> Result<(), String> {
    let (kind, mut value) = match want.split_once(':') {
        Some((k, v)) => (k.to_ascii_lowercase(), v.to_string()),
        None => (String::new(), want.to_string()),
    };
    if kind == "file" {
        let list = Url::parse(&value).and_then(|f| file(http, &f.scheme.clone(), &f, Path::new("checksum"))).map_err(|e| format!("invalid checksum: Error downloading checksum file: {e}"))?;
        let name = u.path.rsplit('/').next().unwrap_or("");
        value = listed(&String::from_utf8_lossy(&list), name).ok_or_else(|| format!("invalid checksum: no checksum found in: {value}"))?;
    }
    let value = value.to_ascii_lowercase();
    let by_size = match value.len() { 32 => "md5", 40 => "sha1", 64 => "sha256", 128 => "sha512", _ => "" };
    let kind = if kind.is_empty() || kind == "file" { by_size } else { &*kind };
    let got = web::hex(match kind {
        "md5" => web::md5(data),
        "sha1" => web::sha1(data),
        "sha256" => web::sha256(data),
        "sha512" => ring::digest::digest(&ring::digest::SHA512, data).as_ref().to_vec(),
        k => return Err(format!("invalid checksum: unsupported checksum type: {k}")),
    });
    // The last line names the type of the hash, as upstream's message does.
    let digest = if kind == "md5" { "digest" } else { "Digest" };
    if got == value { Ok(()) } else { Err(format!("Checksums did not match for {}.\nExpected: {value}\nGot: {got}\n*{kind}.{digest}", hidden(u))) }
}

/// Finds a file's digest in the output of a checksum tool.
fn listed(text: &str, name: &str) -> Option<String> {
    for l in text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')) {
        if let Some((a, sum)) = l.split_once(") = ") {
            if a.split_once('(').is_some_and(|(_, f)| f.rsplit('/').next() == Some(name)) {
                return Some(sum.into());
            }
            continue;
        }
        let mut w = l.split_whitespace();
        let sum = w.next()?;
        match w.next().map(|f| f.trim_start_matches('*')) {
            Some(f) if f.rsplit('/').next() != Some(name) => {}
            _ => return Some(sum.into()),
        }
    }
    None
}

// ---- Object storage ----

struct S3 {
    client: crate::backend::aws::S3,
    path: String,
    version: Option<String>,
}

impl S3 {
    fn new(u: &Url) -> Result<S3, String> {
        let bad = || "URL is not a valid S3 URL".to_string();
        let mut u = u.clone();
        let path = web::unescape_url(u.path.trim_start_matches('/'));
        let two = || path.split_once('/').map(|(a, b)| (a.to_string(), b.to_string()));
        let suffix = ["amazonaws.com", "amazonaws.com.cn", "c2s.ic.gov", "sc2s.sgov.gov"].into_iter().find(|s| u.host().ends_with(s));
        let own = |r: &str| r.strip_prefix("s3").map(|r| r.trim_start_matches('-').to_string()).unwrap_or(r.to_string());
        let mut set: Vec<(&str, String)> = vec![("use_path_style", "true".into())];
        let (region, bucket, key) = match suffix {
            Some(s) => {
                let host = u.host().strip_suffix(s).unwrap_or("").to_string();
                match host.split('.').collect::<Vec<_>>()[..] {
                    [r, _] => {
                        let (b, k) = two().ok_or_else(bad)?;
                        (Some(own(r)).filter(|r| !r.is_empty()).unwrap_or("us-east-1".into()), b, k)
                    }
                    // s3.region.amazonaws.com, or bucket.s3-region.amazonaws.com
                    ["s3", r, _] => {
                        let (b, k) = two().ok_or_else(bad)?;
                        (r.into(), b, k)
                    }
                    [b, r, _] => (Some(own(r)).filter(|r| !r.is_empty()).unwrap_or("us-east-1".into()), b.into(), path.clone()),
                    [b, _, r, _] => (r.into(), b.into(), path.clone()),
                    _ => return Err(bad()),
                }
            }
            None => {
                let (b, k) = two().ok_or("URL is not a valid S3 compliant URL")?;
                set.push(("endpoint", u.login().1.base));
                (u.take("region").unwrap_or("us-east-1".into()), b, k)
            }
        };
        for (from, to) in [("aws_access_key_id", "access_key"), ("aws_access_key_secret", "secret_key"), ("aws_access_token", "token"), ("aws_profile", "profile")] {
            set.extend(u.take(from).map(|v| (to, v)));
        }
        let version = u.take("version");
        set.extend([("region", region), ("bucket", bucket), ("key", "-".into())]);
        Ok(S3 { client: crate::backend::aws::S3::new(&crate::backend::plain("s3", set))?, path: key, version })
    }

    fn get(&self, key: &str, version: Option<&str>) -> Result<Vec<u8>, String> {
        self.client.read(key, &version.map_or(String::new(), |v| format!("?versionId={}", web::escape(v, false))))
    }

    fn all(&self) -> Result<Vec<(String, Vec<u8>)>, String> {
        let names = self.client.names(&self.path)?;
        under(&self.path, names)?.into_iter().map(|(rel, key)| Ok((rel, self.get(&key, None)?))).collect()
    }
}

/// Objects inside a directory, with their names relative to it.
fn under(dir: &str, names: Vec<String>) -> Result<Vec<(String, String)>, String> {
    let dir = dir.trim_end_matches('/');
    let lead = if dir.is_empty() { String::new() } else { format!("{dir}/") };
    let out: Vec<_> = names.into_iter().filter(|n| !n.ends_with('/')).filter_map(|n| Some((n.strip_prefix(&lead)?.to_string(), n))).collect();
    if out.is_empty() { Err(format!("there are no objects under {}", go_quote(dir))) } else { Ok(out) }
}

fn gcs_open(u: &Url) -> Result<(crate::backend::gcs::Gcs, String), String> {
    let p: Vec<&str> = u.path.splitn(5, '/').collect();
    if !u.host().ends_with(".googleapis.com") || u.host().split('.').count() != 3 || p.len() != 5 {
        return Err("URL is not a valid GCS URL".into());
    }
    let c = crate::backend::plain("gcs", vec![("bucket", web::unescape_url(p[3]))]);
    Ok((crate::backend::gcs::Gcs::new(&c)?, web::unescape_url(p[4])))
}

type Files = Vec<(String, Vec<u8>)>;

fn gcs(u: &Url) -> Result<(String, Files), String> {
    let (c, dir) = gcs_open(u)?;
    let files = under(&dir, c.names(&dir)?)?.into_iter().map(|(rel, n)| Ok((rel, c.read(&n, "")?))).collect::<Result<_, String>>()?;
    Ok((dir, files))
}

fn gcs_file(u: &Url) -> Result<Vec<u8>, String> {
    let (c, name) = gcs_open(u)?;
    if !u.fragment.is_empty() && u.fragment.parse::<i64>().is_err() {
        return Err(format!("the generation {} is not a number", go_quote(&u.fragment)));
    }
    c.read(&name, &u.fragment)
}

// ---- Version control ----

fn run(program: &str, args: &[&str], dir: Option<&Path>, key: Option<&Path>) -> Result<String, String> {
    let mut c = Command::new(program);
    c.args(args).stdin(std::process::Stdio::null());
    if program == "git" {
        c.env("GIT_TERMINAL_PROMPT", "0").env("GIT_ALLOW_PROTOCOL", "https:http:ssh:file:git");
    }
    if let Some(k) = key {
        let k = k.display().to_string().replace('\\', "/");
        let own = std::env::var("GIT_SSH_COMMAND").unwrap_or("ssh -o UserKnownHostsFile=/dev/null -o StrictHostKeyChecking=no".into());
        c.env("GIT_SSH_COMMAND", format!("{own} -i '{}'", k.replace('\'', "'\\''")));
    }
    if let Some(d) = dir {
        c.current_dir(d);
    }
    let o = c.output().map_err(|e| if e.kind() == std::io::ErrorKind::NotFound { format!("{program} must be available and on the PATH") } else { format!("{program}: {e}") })?;
    let text = String::from_utf8_lossy(&o.stdout).into_owned();
    if o.status.success() {
        return Ok(text);
    }
    let path = locate(program).map_or(program.to_string(), |p| p.display().to_string());
    Err(format!("{path} exited with {}: {}{}", o.status.code().unwrap_or(-1), text, String::from_utf8_lossy(&o.stderr)))
}

/// Where a program would be started from, for messages.
fn locate(program: &str) -> Option<PathBuf> {
    let name = format!("{program}{}", std::env::consts::EXE_SUFFIX);
    std::env::split_paths(&std::env::var_os("PATH")?).map(|d| d.join(&name)).find(|p| p.is_file())
}

/// Removes a file holding a secret once it is no longer needed.
struct Secret(PathBuf);

impl Drop for Secret {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

fn secret(data: &[u8], near: &Path) -> Result<Secret, String> {
    use std::io::Write;
    let name = near.file_name().unwrap_or_default().to_string_lossy().into_owned();
    let s = Secret(std::path::absolute(near.with_file_name(format!(".{name}.key"))).map_err(|e| e.to_string())?);
    let _ = std::fs::remove_file(&s.0);
    let mut o = std::fs::OpenOptions::new();
    o.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut o, 0o600);
    o.open(&s.0).and_then(|mut f| f.write_all(data)).map_err(|e| format!("cannot store the SSH key: {e}"))?;
    Ok(s)
}

fn option_like(s: &str) -> Result<(), String> {
    if s.starts_with('-') { Err(format!("refusing {}, which could be mistaken for an option", go_quote(s))) } else { Ok(()) }
}

fn git(u: &Url, dest: &Path) -> Result<(), String> {
    let mut u = u.clone();
    let port = u.host().rsplit_once(':').map(|(_, p)| p.to_string()).filter(|p| !p.is_empty() && !p.ends_with(']'));
    if let Some(p) = port.filter(|p| p.parse::<u16>().is_err()) {
        return Err(format!("invalid port number {}; if using the \"scp-like\" git address scheme where a colon introduces the path instead, remove the ssh:// portion and use just the git:: prefix", go_quote(&p)));
    }
    let (rev, key) = (u.take("ref"), u.take("sshkey"));
    let depth = u.take("depth").and_then(|d| d.parse::<u32>().ok()).filter(|d| *d > 0).map(|d| d.to_string());
    let key = key.map(|k| web::unb64(&k).and_then(|k| secret(&k, dest))).transpose()?;
    let key = key.as_ref().map(|k| &*k.0);
    if let Some(r) = &rev {
        option_like(r)?;
    }
    let url = u.to_string();
    let target = dest.to_str().ok_or("the module directory is not valid UTF-8")?;
    let mut args = vec!["clone"];
    let branch;
    if let Some(d) = &depth {
        branch = match &rev {
            Some(r) => r.clone(),
            None => default_branch(&url, key),
        };
        args.extend(["--depth", d, "--branch", &branch]);
    }
    args.extend(["--", &url, target]);
    run("git", &args, None, key).map_err(|e| {
        let commit = rev.as_ref().is_some_and(|r| (7..=40).contains(&r.len()) && r.chars().all(|c| c.is_ascii_hexdigit()));
        if depth.is_some() && commit { format!("{e} (note that setting 'depth' requires 'ref' to be a branch or tag name)") } else { e }
    })?;
    if let Some(r) = &rev {
        let found = [r.clone(), format!("refs/remotes/origin/{r}"), format!("refs/tags/{r}")].iter().find_map(|c| run("git", &["rev-parse", "--verify", "--quiet", "--end-of-options", &format!("{c}^{{commit}}")], Some(dest), None).ok());
        let done = found.ok_or(format!("invalid ref: {}", go_quote(r))).and_then(|c| run("git", &["checkout", c.trim()], Some(dest), None));
        if let Err(e) = done {
            let _ = discard(dest);
            return Err(e);
        }
    }
    if !dest.join(".gitmodules").exists() {
        return Ok(());
    }
    let mut args = vec!["submodule", "update", "--init", "--recursive"];
    if let Some(d) = &depth {
        args.extend(["--depth", d]);
    }
    run("git", &args, Some(dest), key).map(drop)
}

fn default_branch(url: &str, key: Option<&Path>) -> String {
    let text = run("git", &["ls-remote", "--symref", "--", url, "HEAD"], None, key).unwrap_or_default();
    text.lines().find_map(|l| l.strip_prefix("ref: refs/heads/")?.split_whitespace().next()).unwrap_or("master").into()
}

fn hg(u: &Url, dest: &Path) -> Result<(), String> {
    let mut u = u.clone();
    let rev = u.take("rev");
    if u.scheme == "file" && !u.path.starts_with('/') {
        u.path.insert(0, '/');
    }
    let target = dest.to_str().ok_or("the module directory is not valid UTF-8")?;
    run("hg", &["clone", "-U", "--", &u.to_string(), target], None, None)?;
    let mut args = vec!["update"];
    if let Some(r) = &rev {
        args.extend(["--", r]);
    }
    run("hg", &args, Some(dest), None).map(drop)
}

// ---- Archives ----

fn unpack(kind: &str, data: &[u8], dest: &Path) -> Result<(), String> {
    let single = |n: &str| Err(format!("{n}-compressed files can only unarchive to a single file"));
    match kind {
        "zip" => unzip(data, dest),
        "tar.gz" | "tgz" => untar(flate2::read::MultiGzDecoder::new(data), dest),
        "tar.bz2" | "tar.tbz2" | "tbz2" => untar(bzip2::read::MultiBzDecoder::new(data), dest),
        "tar.xz" | "txz" => {
            let mut out = Bounded(Vec::new());
            lzma_rs::xz_decompress(&mut &data[..], &mut out).map_err(|e| format!("invalid xz archive: {e:?}"))?;
            untar(&out.0[..], dest)
        }
        "gz" => single("gzip"),
        "bz2" => single("bzip2"),
        _ => single("xz"),
    }
}

/// Refuses to grow without end while decompressing.
struct Bounded(Vec<u8>);

impl std::io::Write for Bounded {
    fn write(&mut self, b: &[u8]) -> std::io::Result<usize> {
        if (self.0.len() + b.len()) as u64 > MAX {
            return Err(std::io::Error::other("the archive is too large"));
        }
        self.0.extend(b);
        Ok(b.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

fn untar(from: impl Read, dir: &Path) -> Result<(), String> {
    let mut t = Vec::new();
    from.take(MAX + 1).read_to_end(&mut t).map_err(|e| format!("invalid tar archive: {e}"))?;
    if t.len() as u64 > MAX {
        return Err("the archive is too large".into());
    }
    if t.len() < 512 {
        return Err("empty archive".into());
    }
    let (mut at, mut long) = (0, None::<String>);
    while at + 512 <= t.len() && t[at] != 0 {
        let h = &t[at..at + 512];
        let text = |r: std::ops::Range<usize>| String::from_utf8_lossy(&h[r]).split('\0').next().unwrap_or("").to_string();
        let size = usize::from_str_radix(text(124..136).trim(), 8).map_err(|_| "invalid tar header")?;
        let end = (at + 512).checked_add(size).ok_or("invalid tar header")?;
        let data = t.get(at + 512..end).ok_or("truncated tar archive")?;
        at += 512 + size.div_ceil(512) * 512;
        match h[156] {
            b'L' => long = Some(String::from_utf8_lossy(data).trim_end_matches('\0').into()),
            b'x' => {
                let text = String::from_utf8_lossy(data).into_owned();
                long = text.lines().find_map(|l| l.split_once(" path=").map(|(_, p)| p.to_string())).or(long);
            }
            k @ (b'0' | 0 | b'5') => {
                let prefix = if &h[257..262] == b"ustar" && h[262] == 0 { text(345..500) } else { String::new() };
                let name = long.take().unwrap_or_else(|| if prefix.is_empty() { text(0..100) } else { format!("{prefix}/{}", text(0..100)) });
                let p = dir.join(safe(&name)?);
                let io = |e: std::io::Error| format!("unpacking {}: {e}", p.display());
                if k == b'5' {
                    std::fs::create_dir_all(&p).map_err(io)?;
                    continue;
                }
                std::fs::create_dir_all(p.parent().unwrap_or(dir)).map_err(io)?;
                std::fs::write(&p, data).map_err(io)?;
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    let mode = u32::from_str_radix(text(100..108).trim(), 8).unwrap_or(0o644);
                    std::fs::set_permissions(&p, std::fs::Permissions::from_mode(mode & 0o755 | 0o600)).map_err(io)?;
                }
            }
            // Applies to all entries, but holds nothing of use here.
            b'g' => {}
            // Links could point outside the package, so they are left out.
            _ => long = None,
        }
    }
    Ok(())
}

// ---- Subdirectories ----

/// Finds a directory of a package. Parts of its path may be patterns.
pub fn pick(root: &Path, sub: &str) -> Result<PathBuf, String> {
    if Path::new(sub).components().any(|c| !matches!(c, Component::Normal(_) | Component::CurDir)) {
        return Err(format!("subdirectory path {} leads outside of the module package", go_quote(sub)));
    }
    let mut found = vec![root.to_path_buf()];
    for part in sub.split('/').filter(|p| !p.is_empty() && *p != ".") {
        found = match pattern(part) {
            None => found.into_iter().map(|d| d.join(part)).filter(|d| d.exists()).collect(),
            Some(re) => {
                let mut next: Vec<PathBuf> = found.iter().filter_map(|d| std::fs::read_dir(d).ok()).flat_map(|r| r.flatten()).filter(|e| re.is_match(&e.file_name().to_string_lossy())).map(|e| e.path()).collect();
                next.sort();
                next
            }
        };
    }
    match &found[..] {
        [] => Err(format!("subdir {} not found", go_quote(sub))),
        [one] => Ok(one.clone()),
        _ => Err(format!("subdir {} matches multiple paths", go_quote(sub))),
    }
}

fn pattern(p: &str) -> Option<regex::Regex> {
    if !p.contains(['*', '?', '[']) {
        return None;
    }
    let mut out = String::from("^");
    let mut class = false;
    for c in p.chars() {
        match c {
            '*' if !class => out += ".*",
            '?' if !class => out.push('.'),
            '[' if !class => (class, out) = (true, out + "["),
            ']' if class => (class, out) = (false, out + "]"),
            '^' | '-' if class => out.push(c),
            c => out += &regex::escape(&c.to_string()),
        }
    }
    regex::Regex::new(&(out + "$")).ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn norm(s: &str) -> String {
        match normalize(s) {
            Ok((p, s)) => with_subdir(&p, s.as_deref()),
            Err(e) => format!("! {e}"),
        }
    }

    #[test]
    fn addresses_gain_an_explicit_type() {
        for (from, to) in [
            ("github.com/hashicorp/foo", "git::https://github.com/hashicorp/foo.git"),
            ("github.com/hashicorp/foo.git//bar?ref=v1", "git::https://github.com/hashicorp/foo.git//bar?ref=v1"),
            ("github.com/hashicorp/foo/bar?ref=v1", "git::https://github.com/hashicorp/foo.git//bar?ref=v1"),
            ("github.com/hashicorp", "! GitHub URLs should be github.com/username/repo"),
            ("git@github.com:hashicorp/foo.git//sub?ref=a", "git::ssh://git@github.com/hashicorp/foo.git//sub?ref=a"),
            ("bitbucket.org/a/b//c", "git::https://bitbucket.org/a/b.git//c"),
            ("s3-eu-west-1.amazonaws.com/b/k.zip", "s3::https://s3-eu-west-1.amazonaws.com/b/k.zip"),
            ("b.s3-eu-west-1.amazonaws.com/k/m.zip", "s3::https://s3-eu-west-1.amazonaws.com/b/k/m.zip"),
            ("b.s3.eu-west-1.amazonaws.com/k", "s3::https://s3.eu-west-1.amazonaws.com/b/k"),
            ("www.googleapis.com/storage/v1/bucket/foo.zip", "gcs::https://www.googleapis.com/storage/v1/bucket/foo.zip"),
            ("git::https://x.y/r.git//sub/dir?ref=v1", "git::https://x.y/r.git//sub/dir?ref=v1"),
            ("https://x.y/a.zip//../up", "! subdirectory path \"../up\" leads outside of the module package"),
            ("mod", "! Terraform cannot detect a supported external module source type for mod"),
        ] {
            assert_eq!(norm(from), to, "{from}");
        }
    }

    #[test]
    fn logins_are_found_and_never_shown() {
        let t = "# c\nmachine a.b login u password p\nmachine c.d\n login v\n password q\ndefault login w password z";
        let pair = |a: &str, b: &str| Some((a.to_string(), b.to_string()));
        assert_eq!(netrc_entry(t, "a.b"), pair("u", "p"));
        assert_eq!(netrc_entry(t, "c.d"), pair("v", "q"));
        assert_eq!(netrc_entry(t, "x"), pair("w", "z"));
        let u = Url::parse("https://me:pw@h.i/p?sshkey=abc&x=1").unwrap();
        assert_eq!(u.login().0, pair("me", "pw"));
        assert_eq!(u.login().1.to_string(), "https://h.i/p?sshkey=abc&x=1");
        assert_eq!(hidden(&u), "https://me:redacted@h.i/p?sshkey=redacted&x=1");
    }

    #[test]
    fn pages_and_checksum_lists_are_read() {
        assert_eq!(meta("<html><head><meta charset=x><META name='terraform-get' content=\"a?b=1&amp;c=2\"></head>").as_deref(), Some("a?b=1&c=2"));
        assert_eq!(meta("<head></head><body><meta name=\"terraform-get\" content=\"a\">"), None);
        let list = "aa  other.zip\nbb *dir/m.zip\nSHA256 (n.zip) = cc\n";
        assert_eq!(listed(list, "m.zip").as_deref(), Some("bb"));
        assert_eq!(listed(list, "n.zip").as_deref(), Some("cc"));
        assert_eq!(listed("dd\n", "x").as_deref(), Some("dd"));
        assert_eq!(under("m", vec!["m/a.tf".into(), "mx/b.tf".into(), "m/s/".into()]).unwrap(), [("a.tf".to_string(), "m/a.tf".to_string())]);
    }

    #[test]
    fn archives_cannot_escape_their_directory() {
        use std::io::Write;
        let entry = |name: &str, data: &[u8]| {
            let mut h = [0u8; 512];
            h[..name.len()].copy_from_slice(name.as_bytes());
            h[124..135].copy_from_slice(format!("{:011o}", data.len()).as_bytes());
            h[156] = b'0';
            let mut v = h.to_vec();
            v.extend(data);
            v.resize(v.len().div_ceil(512) * 512, 0);
            v
        };
        let gz = |t: &[u8]| {
            let mut e = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::fast());
            e.write_all(t).unwrap();
            e.finish().unwrap()
        };
        let bz = |t: &[u8]| {
            let mut e = bzip2::write::BzEncoder::new(Vec::new(), bzip2::Compression::fast());
            e.write_all(t).unwrap();
            e.finish().unwrap()
        };
        let xz = |t: &[u8]| {
            let mut out = Vec::new();
            lzma_rs::xz_compress(&mut &t[..], &mut out).unwrap();
            out
        };
        let good = [entry("m-1/a.tf", b"x = 1"), entry("m-1/b", b"")].concat();
        for (kind, data) in [("tar.gz", gz(&good)), ("tbz2", bz(&good)), ("tar.xz", xz(&good))] {
            let d = std::env::temp_dir().join(format!("tfrs-{kind}-{}", std::process::id()));
            std::fs::create_dir_all(&d).unwrap();
            unpack(kind, &data, &d).unwrap();
            assert_eq!(std::fs::read(pick(&d, "m-*").unwrap().join("a.tf")).unwrap(), b"x = 1");
            assert!(pick(&d, "../x").is_err() && pick(&d, "no").is_err());
            std::fs::remove_dir_all(d).unwrap();
        }
        let d = std::env::temp_dir().join(format!("tfrs-evil-{}", std::process::id()));
        assert!(unpack("tgz", &gz(&entry("../evil", b"x")), &d).is_err());
        assert!(unpack("gz", b"", &d).is_err());
    }
}
