//! Provisioners that act on another machine: `file` and `remote-exec`.

mod ntlm;
mod ssh;
mod winrm;

#[cfg(test)]
mod tests;

use crate::core::STOP;
use crate::schema::{Attr, Block};
use crate::value::{Str, Type, Value};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;
use std::time::{Duration, Instant};

pub type Res<T> = Result<T, String>;

/// What a step cut short by an interruption fails with.
const CUT_SHORT: &str = "the connection attempt took too long";

const INTERRUPTED: &str = "interrupted";

const TIMEOUT: Duration = Duration::from_secs(300);

/// Receives one line of remote output at a time.
pub type Say<'a> = &'a dyn Fn(&str);

// ---- schemas ----

fn schema(attrs: &[(&str, Type, bool)]) -> Block {
    let attr = |ty: &Type, required| Attr { ty: ty.clone(), nested: None, required, optional: !required, computed: false, sensitive: false, write_only: false, deprecated: None };
    Block { attrs: attrs.iter().map(|(n, t, r)| (Str::from(*n), attr(t, *r))).collect(), ..Block::default() }
}

/// The arguments a provisioner takes, or nothing for an unknown type.
pub fn provisioner_schema(ty: &str) -> Option<Block> {
    let strings = || Type::list(Type::Str);
    Some(match ty {
        "file" => schema(&[("source", Type::Str, false), ("content", Type::Str, false), ("destination", Type::Str, true)]),
        "remote-exec" => schema(&[("inline", strings(), false), ("script", Type::Str, false), ("scripts", strings(), false)]),
        "local-exec" => schema(&[
            ("command", Type::Str, true), ("interpreter", strings(), false), ("working_dir", Type::Str, false),
            ("environment", Type::map(Type::Str), false), ("quiet", Type::Bool, false),
        ]),
        _ => return None,
    })
}

/// Every argument of a `connection` block, whatever its type.
pub fn connection_schema() -> Block {
    const TEXT: [&str; 22] = [
        "type", "user", "password", "timeout", "script_path", "target_platform", "private_key", "certificate", "host_key", "agent_identity",
        "proxy_scheme", "proxy_host", "proxy_user_name", "proxy_user_password", "bastion_host", "bastion_host_key", "bastion_user",
        "bastion_password", "bastion_private_key", "bastion_certificate", "cacert", "host",
    ];
    let mut a: Vec<(&str, Type, bool)> = TEXT.iter().map(|n| (*n, Type::Str, *n == "host")).collect();
    a.extend(["port", "proxy_port", "bastion_port"].map(|n| (n, Type::Num, false)));
    a.extend(["agent", "https", "insecure", "use_ntlm"].map(|n| (n, Type::Bool, false)));
    schema(&a)
}

/// Problems with a provisioner's own arguments, as a summary and detail.
pub fn check(ty: &str, v: &Value) -> Option<(String, String)> {
    let set = |n: &str| v.attr(n).is_some_and(|v| !v.is_null());
    match ty {
        "file" => match (set("source"), set("content")) {
            (true, true) => Some(("Cannot set both 'source' and 'content'".into(), String::new())),
            (false, false) => Some(("Must provide one of 'source' or 'content'".into(), String::new())),
            _ => None,
        },
        "remote-exec" if ["inline", "script", "scripts"].iter().filter(|n| set(n)).count() != 1 => {
            Some(("Invalid remote-exec provisioner configuration".into(), "Only one of \"inline\", \"script\", or \"scripts\" must be set".into()))
        }
        _ => None,
    }
}

// ---- connection arguments ----

/// Typed access to an evaluated `connection` block.
struct Args<'a>(&'a Value);

impl Args<'_> {
    fn text(&self, n: &str) -> String {
        self.0.attr(n).and_then(|v| v.as_str().map(String::from)).unwrap_or_default()
    }

    fn flag(&self, n: &str) -> Option<bool> {
        self.0.attr(n).and_then(|v| v.as_bool())
    }

    fn port(&self, n: &str) -> Res<u16> {
        let Some(v) = self.0.attr(n).filter(|v| !v.is_null()) else { return Ok(0) };
        let v = v.convert(&Type::Str)?;
        v.as_str().and_then(|t| t.parse().ok()).ok_or_else(|| format!("value must be a whole number, between 0 and 65535 inclusive (in {n})"))
    }

    fn timeout(&self) -> Duration {
        crate::funcs::parse_duration(&self.text("timeout")).ok().and_then(|n| u64::try_from(n).ok()).map_or(TIMEOUT, Duration::from_nanos)
    }
}

/// Brackets an IPv6 literal so that a port can follow it.
fn ip_format(h: &str) -> String {
    if h.parse::<std::net::Ipv6Addr>().is_ok() { format!("[{h}]") } else { h.into() }
}

fn script_path(template: &str) -> String {
    let mut b = [0u8; 4];
    // A predictable name would let another user plant the script first.
    getrandom::getrandom(&mut b).expect("no source of randomness");
    template.replace("%RAND%", &(u32::from_le_bytes(b) >> 1).to_string())
}

// ---- transports ----

/// Why a connection attempt failed, and whether trying again could help.
enum Failure {
    Retry(String),
    Fatal(String),
}

enum Link {
    Ssh(Box<ssh::Ssh>),
    Winrm(winrm::Winrm),
}

impl Link {
    fn new(conn: &Value) -> Res<Link> {
        let a = Args(conn);
        match &*a.text("type") {
            "ssh" | "" => Ok(Link::Ssh(Box::new(ssh::Ssh::new(&a)?))),
            "winrm" => Ok(Link::Winrm(winrm::Winrm::new(&a)?)),
            t => Err(format!("connection type '{t}' not supported")),
        }
    }

    fn timeout(&self) -> Duration {
        match self {
            Link::Ssh(s) => s.timeout,
            Link::Winrm(w) => w.timeout,
        }
    }

    /// Keeps trying to connect: a new machine is often still booting.
    fn connect(&mut self, say: Option<Say>) -> Res<()> {
        let end = Instant::now() + self.timeout();
        let mut delay = Duration::ZERO;
        let mut last = "<nil>".to_string();
        loop {
            let e = match match self {
                Link::Ssh(s) => s.connect(say, end),
                Link::Winrm(w) => w.connect(say),
            } {
                Ok(()) => return Ok(()),
                Err(Failure::Fatal(e)) if e == INTERRUPTED => return Err(format!("{INTERRUPTED} - last error: {last}")),
                Err(Failure::Fatal(e)) => return Err(e),
                // An attempt the deadline cut short says less than the one before it.
                Err(Failure::Retry(e)) if e == CUT_SHORT && last != "<nil>" => last.clone(),
                Err(Failure::Retry(e)) => e,
            };
            last.clone_from(&e);
            delay = (delay * 2).clamp(Duration::from_secs(1), Duration::from_secs(20));
            let next = Instant::now() + delay;
            while Instant::now() < next {
                if STOP.load(Ordering::Relaxed) {
                    return Err(format!("{INTERRUPTED} - last error: {e}"));
                }
                if Instant::now() >= end {
                    return Err(format!("timeout - last error: {e}"));
                }
                std::thread::sleep(Duration::from_millis(100).min(next.saturating_duration_since(Instant::now())));
            }
        }
    }

    fn script_path(&self) -> String {
        match self {
            Link::Ssh(s) => script_path(&s.script_path),
            Link::Winrm(w) => script_path(&w.script_path),
        }
    }

    fn upload(&mut self, dst: &str, src: &mut dyn Read, size: u64) -> Res<()> {
        match self {
            Link::Ssh(s) => s.upload(dst, src, size),
            Link::Winrm(w) => w.upload(dst, src),
        }
    }

    fn upload_script(&mut self, dst: &str, text: &[u8]) -> Res<()> {
        match self {
            Link::Ssh(s) => s.upload_script(dst, text),
            Link::Winrm(w) => w.upload(dst, &mut &*text),
        }
    }

    fn upload_dir(&mut self, dst: &str, src: &Path, contents: bool) -> Res<()> {
        match self {
            Link::Ssh(s) => s.upload_dir(dst, src, contents),
            Link::Winrm(w) => w.upload_dir(dst, src),
        }
    }

    fn run(&mut self, cmd: &str, say: Say) -> Res<()> {
        match self {
            Link::Ssh(s) => s.run(cmd, say),
            Link::Winrm(w) => w.run(cmd, say),
        }
    }
}

/// Splits a byte stream into lines, whatever pieces it arrives in.
#[derive(Default)]
struct Lines(Vec<u8>);

impl Lines {
    fn feed(&mut self, b: &[u8], say: Say) {
        for c in b {
            if *c == b'\n' { self.flush(say) } else { self.0.push(*c) }
        }
    }

    fn flush(&mut self, say: Say) {
        say(String::from_utf8_lossy(&self.0).trim_end_matches('\r'));
        self.0.clear();
    }

    fn finish(&mut self, say: Say) {
        if !self.0.is_empty() {
            self.flush(say);
        }
    }
}

// ---- provisioners ----

pub fn run(ty: &str, cfg: &Value, conn: Option<&Value>, say: Say) -> Res<()> {
    let conn = conn.ok_or("Missing connection configuration for provisioner.")?;
    let mut link = Link::new(conn)?;
    if ty == "file" { copy(cfg, &mut link) } else { execute(cfg, &mut link, say) }
}

/// Expands a leading `~` to the user's home directory.
fn home(p: &str) -> Res<PathBuf> {
    let Some(rest) = p.strip_prefix('~') else { return Ok(p.into()) };
    if !rest.is_empty() && !rest.starts_with(['/', '\\']) {
        return Err("cannot expand user-specific home dir".into());
    }
    let h = std::env::var_os("HOME").or_else(|| std::env::var_os("USERPROFILE")).ok_or("cannot find the home directory")?;
    Ok(Path::new(&h).join(rest.trim_start_matches(['/', '\\'])))
}

fn copy(cfg: &Value, link: &mut Link) -> Res<()> {
    let a = Args(cfg);
    let dst = a.text("destination");
    if cfg.attr("content").is_some_and(|v| !v.is_null()) {
        let text = a.text("content");
        link.connect(None)?;
        return link.upload(&dst, &mut text.as_bytes(), text.len() as u64).map_err(|e| format!("Upload failed: {e}"));
    }
    let given = a.text("source");
    let src = home(&given)?;
    link.connect(None)?;
    let info = std::fs::metadata(&src).map_err(|e| format!("{} {}: {}", if cfg!(windows) { "GetFileAttributesEx" } else { "stat" }, src.display(), os_error(&e)))?;
    let r = if info.is_dir() {
        link.upload_dir(&dst, &src, given.ends_with('/'))
    } else {
        let mut f = std::fs::File::open(&src).map_err(|e| format!("open {}: {}", src.display(), os_error(&e)))?;
        link.upload(&dst, &mut f, info.len())
    };
    r.map_err(|e| format!("Upload failed: {e}"))
}

/// The scripts to run, read before anything is sent.
fn scripts(cfg: &Value) -> Res<Vec<Vec<u8>>> {
    let list = |n: &str| cfg.attr(n).filter(|v| !v.is_null());
    if let Some(l) = list("inline") {
        let mut out = String::new();
        for l in l.seq() {
            let s = l.as_str().ok_or("invalid null string in 'scripts'")?;
            if s.is_empty() {
                return Err("invalid empty string in 'scripts'".into());
            }
            out.push_str(s);
            out.push('\n');
        }
        return Ok(vec![out.into_bytes()]);
    }
    let mut files = Vec::new();
    for s in list("script").into_iter().chain(list("scripts").iter().flat_map(|l| l.seq().to_vec())) {
        let s = s.as_str().ok_or("invalid null string in 'script'")?.to_string();
        if s.is_empty() {
            return Err("invalid empty string in 'script'".into());
        }
        files.push(std::fs::read(&s).map_err(|e| format!("Failed to open script '{s}': open {s}: {}", os_error(&e)))?);
    }
    Ok(files)
}

fn execute(cfg: &Value, link: &mut Link, say: Say) -> Res<()> {
    let scripts = scripts(cfg)?;
    link.connect(Some(say))?;
    for s in scripts {
        let path = link.script_path();
        link.upload_script(&path, &s).map_err(|e| format!("Failed to upload script: {e}"))?;
        let r = link.run(&path, say);
        // The script may hold secrets, so blank it even when it failed.
        let _ = link.upload(&path, &mut &b""[..], 0);
        r?;
    }
    Ok(())
}

/// An I/O error in the words the platform's C library uses.
fn os_error(e: &std::io::Error) -> String {
    match e.kind() {
        std::io::ErrorKind::NotFound if cfg!(windows) => "The system cannot find the file specified.".into(),
        std::io::ErrorKind::NotFound => "no such file or directory".into(),
        std::io::ErrorKind::PermissionDenied if cfg!(windows) => "Access is denied.".into(),
        std::io::ErrorKind::PermissionDenied => "permission denied".into(),
        _ => e.to_string(),
    }
}
