//! `terraform cloud` and `terraform stacks`: these commands are carried out by
//! plugins that HCP Terraform publishes, which are downloaded, authenticated
//! and run here.

use crate::diag::{Diag, Diags};
use crate::json::Json;
use crate::plugin::CommandError;
use crate::session::Session;
use crate::wire::{Field, Fields, Msg};
use std::io::Write;
use std::path::{Path, PathBuf};

/// One of the plugins.
struct Kind {
    /// What messages call it.
    name: &'static str,
    program: &'static str,
    cookie: (&'static str, &'static str),
    service: &'static str,
}

const CLOUD: Kind = Kind { name: "cloudplugin", program: "terraform-cloudplugin", cookie: CLOUD_COOKIE, service: "/cloudproto1.CommandService/Execute" };
const STACKS: Kind = Kind { name: "stacksplugin", program: "tfstacks", cookie: STACKS_COOKIE, service: "/stacksproto1.CommandService/Execute" };
const STACKS_COOKIE: (&str, &str) = ("TF_STACKS_MAGIC_COOKIE", "c9183f264a1db49ef2cbcc7b74f508a7bba9c3704c47cde3d130ae7f3b7a59c8f97a1e43d9e17ec0ac43a57fd250f373b2a8d991431d9fb1ea7bc48c8e7696fd");
const CLOUD_COOKIE: (&str, &str) = ("TF_CLOUDPLUGIN_MAGIC_COOKIE", "721fca41431b780ff3ad2623838faaa178d74c65e1cfdfe19537c31656496bf9f82d6c6707f71d81c8eed0db9043f79e56ab4582d013bc08ead14f57961461dc");
const KEY: &str = include_str!("data/hashicorp.asc");
/// The plugin could not be run or talked to.
const RPC_FAILED: i32 = 99;
/// The plugin could not be obtained.
const NO_PLUGIN: i32 = 98;

fn platform() -> (&'static str, &'static str) {
    let os = match std::env::consts::OS {
        "macos" => "darwin",
        os => os,
    };
    let arch = match std::env::consts::ARCH {
        "x86_64" => "amd64",
        "x86" => "386",
        "aarch64" => "arm64",
        a => a,
    };
    (os, arch)
}

struct Releases {
    kind: Kind,
    agent: ureq::Agent,
    /// The plugin service, ending in a slash.
    service: String,
}

impl Releases {
    fn new(kind: Kind, service: String) -> Releases {
        Releases { kind, agent: ureq::AgentBuilder::new().timeout(std::time::Duration::from_secs(60)).build(), service }
    }

    fn get(&self, url: &str, since: Option<&str>) -> Result<Option<Vec<u8>>, String> {
        let failed = |e: String| format!("failed to fetch plugin from HCP Terraform: {e}");
        let mut last = String::new();
        for attempt in 0..4 {
            if attempt > 0 {
                std::thread::sleep(std::time::Duration::from_secs(1 << (attempt - 1)));
            }
            let mut req = self.agent.get(url);
            if let Some(t) = since {
                req = req.set("If-Modified-Since", t);
            }
            match req.call() {
                Ok(r) if r.status() == 304 => return Ok(None),
                Ok(r) => {
                    let mut out = Vec::new();
                    std::io::Read::read_to_end(&mut std::io::Read::take(r.into_reader(), 500 << 20), &mut out).map_err(|e| failed(e.to_string()))?;
                    return Ok(Some(out));
                }
                Err(ureq::Error::Status(404, _)) => return Err("404".into()),
                // Only trouble on the server's side may be over a moment later.
                Err(ureq::Error::Status(c, r)) if c < 500 && c != 429 => return Err(failed(format!("{c} {}", r.status_text()))),
                Err(e) => last = e.to_string(),
            }
        }
        Err(failed(format!("GET {url} giving up after 4 attempt(s): {last}")))
    }

    /// Resolves a path or URL named by the manifest.
    fn url(&self, at: &str) -> String {
        if at.starts_with('/') {
            let after = self.service.find("://").map_or(0, |i| i + 3);
            let host_end = self.service[after..].find('/').map_or(self.service.len(), |i| after + i);
            format!("{}{at}", &self.service[..host_end])
        } else {
            at.to_string()
        }
    }

    fn download(&self, at: &str) -> Result<Vec<u8>, String> {
        match self.get(&self.url(at), None) {
            Ok(d) => Ok(d.unwrap_or_default()),
            Err(e) if e == "404" => Err("plugin download was not found in the location specified in the manifest".into()),
            Err(e) => Err(e),
        }
    }

    /// The latest manifest, kept on disk so that an unchanged one is not
    /// fetched again.
    fn manifest(&self, cache: &Path) -> Result<Json, String> {
        let name = self.kind.name;
        let kept = std::fs::read_to_string(cache).ok().and_then(|t| Json::parse(&t).ok());
        let since = kept.as_ref().and_then(|m| m.get("timestamp_updated")).and_then(Json::as_str).and_then(http_date);
        let url = format!("{}manifest.json", self.service);
        let fetched = self.get(&url, since.as_deref()).map_err(|e| {
            let e = if e == "404" { "plugin is not supported by the remote version of Terraform Enterprise".to_string() } else { e };
            format!("failed to fetch {name} manifest: {e}")
        })?;
        match fetched {
            None => kept.ok_or_else(|| format!("failed to fetch {name} manifest: nothing was returned")),
            Some(data) => {
                let manifest = Json::parse(&String::from_utf8_lossy(&data)).map_err(|e| format!("failed to fetch {name} manifest: failed to fetch plugin from HCP Terraform: failed to decode response body: {e}"))?;
                if let Some(dir) = cache.parent() {
                    std::fs::create_dir_all(dir).map_err(|e| format!("failed to create {name} manifest cache directory: {e}"))?;
                }
                std::fs::write(cache, manifest.compact()).map_err(|e| format!("failed to write {name} manifest cache: {e}"))?;
                Ok(manifest)
            }
        }
    }
}

/// Rewrites an RFC 3339 time as an HTTP date.
fn http_date(t: &str) -> Option<String> {
    let num = |a: usize, b: usize| t.get(a..b)?.parse::<i64>().ok();
    let (y, m, d) = (num(0, 4)?, num(5, 7)?, num(8, 10)?);
    let month = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"].get(usize::try_from(m - 1).ok()?)?;
    // Days since 1970-01-01, which was a Thursday.
    let (yy, mm) = if m <= 2 { (y - 1, m + 9) } else { (y, m - 3) };
    let days = yy * 365 + yy.div_euclid(4) - yy.div_euclid(100) + yy.div_euclid(400) + (mm * 153 + 2) / 5 + d - 1 - 719_468;
    let weekday = ["Thu", "Fri", "Sat", "Sun", "Mon", "Tue", "Wed"][days.rem_euclid(7) as usize];
    Some(format!("{weekday}, {d:02} {month} {y} {}:{}:{} GMT", t.get(11..13)?, t.get(14..16)?, t.get(17..19)?))
}

/// Finds the cached binary or downloads and authenticates the current one.
fn resolve(releases: &Releases, data: &Path) -> Result<PathBuf, String> {
    let name = releases.kind.name;
    let host = releases.service.split("://").nth(1).and_then(|r| r.split('/').next()).unwrap_or("");
    let manifest = releases.manifest(&data.join(host.replace(':', "_")).join("manifest.json")).map_err(|e| format!("could not resolve {name} version for host {}: {e}", crate::value::go_quote(host)))?;
    let text = |j: &Json, k: &str| j.get(k).and_then(Json::as_str).unwrap_or("").to_string();
    let (os, arch) = platform();
    let build = manifest.get("builds").map(Json::as_arr).unwrap_or(&[]).iter().rev().find(|b| text(b, "os") == os && text(b, "arch") == arch).ok_or("plugin is not supported by your computer architecture/operating system")?;
    let version = text(&manifest, "version");
    let dir = data.join("bin").join(format!("{os}_{arch}"));
    let binary = dir.join(format!("{}{}", releases.kind.program, std::env::consts::EXE_SUFFIX));
    if binary.is_file() && std::fs::read_to_string(dir.join(".version")).is_ok_and(|v| v.trim() == version) {
        return Ok(binary);
    }
    let url = text(build, "url");
    let archive = releases.download(&url)?;
    let verify = || -> Result<(), String> {
        let first = manifest.get("url_shasums_signatures").map(Json::as_arr).unwrap_or(&[]).first().and_then(Json::as_str).ok_or("no SHA256SUMS URLs were available")?;
        let signature = releases.download(first).map_err(|e| format!("failed to download {name} SHA256SUMS signature file: {e}"))?;
        let sums = releases.download(&text(&manifest, "url_shasums")).map_err(|e| format!("failed to download {name} SHA256SUMS file: {e}"))?;
        let file = url.rsplit('/').next().unwrap_or(&url);
        let want = String::from_utf8_lossy(&sums).lines().find_map(|l| l.split_once("  ").filter(|p| p.1 == file).map(|p| p.0.to_string())).ok_or_else(|| format!("could not find checksum for file {}", crate::value::go_quote(file)))?;
        let got: String = ring::digest::digest(&ring::digest::SHA256, &archive).as_ref().iter().map(|b| format!("{b:02x}")).collect();
        if got != want.to_lowercase() {
            return Err("archive checksum does not match the authenticated checksum".into());
        }
        let keys = crate::pgp::keys(KEY);
        crate::pgp::verify(&keys, &sums, &signature).ok_or("the archive is not signed by HashiCorp")?;
        Ok(())
    };
    verify().map_err(|e| format!("could not resolve {name} version {}: {e}", crate::value::go_quote(&version)))?;
    crate::registry::unzip(&archive, &dir).map_err(|e| format!("failed to decompress {name}: {e}"))?;
    let _ = std::fs::write(dir.join(".version"), &version);
    Ok(binary)
}

struct Found {
    binary: PathBuf,
    headers: Vec<(String, String)>,
}

/// Reads the `cloud` block and finds out what the plugin has to be told.
fn prepare(s: &Session) -> Result<Found, Diags> {
    let fail = |summary: &str, detail: String| -> Diags { Diag::error(summary, detail).into() };
    let none = || fail("No `cloud` block found", "Cloud command requires that a `cloud` block be configured in the working directory".into());
    let cfg = s.load(true)?;
    if cfg.modules[0].cloud.is_none() {
        return Err(none());
    }
    let (vars, _) = s.vars(&cfg, &Default::default())?;
    let backend = s.backend(Some(&cfg), &vars)?;
    let crate::backend::Backend::Remote(r) = &backend else { return Err(none()) };
    let cloud = r.cloud().ok_or_else(none)?;
    let set = &cloud.set;
    let http = crate::registry::Http::new();
    let service = http.service(&set.hostname, "cloudplugin.v1").map_err(|e| fail("Cloud plugin service not found", e))?;
    let api = http.service(&set.hostname, "tfe.v2").map_err(|e| fail("HCP Terraform API service not found", e))?;
    let path = api.find("://").and_then(|i| api[i + 3..].find('/').map(|j| api[i + 3 + j..].to_string())).unwrap_or_default();
    let data = s.data.join("cloudplugin");
    std::fs::create_dir_all(&data).map_err(|e| fail("Cloud plugin initialization error", format!("failed to initialize cloudplugin cache directory: {e}")))?;

    let binary = match std::env::var("TF_CLOUD_PLUGIN_DEV_OVERRIDE").ok().filter(|p| !p.is_empty()) {
        Some(p) => {
            s.show(vec![Diag::warning("Cloud plugin development overrides are in effect", format!("Instead of using the current released version, Terraform is loading the cloud plugin from the following location:\n\n - {p}\n\nOverriding the cloud plugin location can cause unexpected behavior, and is only intended for use when developing new versions of the plugin."))]);
            PathBuf::from(p)
        }
        None => {
            resolve(&Releases::new(CLOUD, service), &data).map_err(|e| fail("Cloud plugin download error", e))?
        }
    };

    let (mut name, mut tags) = (String::new(), Vec::new());
    match &set.mapping {
        crate::cloud::Mapping::Name(n) => name = n.clone(),
        crate::cloud::Mapping::Tags(t) => tags = t.iter().filter(|t| t.1.is_empty()).map(|t| t.0.clone()).collect(),
        _ => {}
    }
    let token = set.token.clone().or_else(|| crate::cliconf::get().token(&set.hostname)).unwrap_or_default();
    let mut headers: Vec<(String, String)> = [
        ("tfc-address", api.clone()),
        ("tfc-base-path", path),
        ("tfc-display-hostname", set.hostname.clone()),
        ("tfc-token", token),
        ("tfc-organization", set.organization.clone()),
        ("tfc-current-workspace", s.workspace()),
        ("tfc-workspace-name", name),
        ("tfc-default-project-name", set.project.clone()),
    ].into_iter().map(|(k, v)| (k.to_string(), v)).collect();
    headers.extend(tags.into_iter().map(|t| ("tfc-workspace-tags".to_string(), t)));
    Ok(Found { binary, headers })
}

/// Runs a command of `terraform cloud`.
pub fn run(s: &Session, args: &[String]) -> i32 {
    let found = match prepare(s) {
        Ok(f) => f,
        Err(d) => {
            s.show(d);
            return NO_PLUGIN;
        }
    };
    let request = args.iter().fold(Msg::new(), |m, a| m.msg(1, a.as_bytes()));
    execute(&CLOUD, "cloud plugin", &found, &request, &[], &mut std::io::stdout(), &mut std::io::stderr())
}

/// Sends the plugin its request and relays what it prints.
fn execute(kind: &Kind, title: &str, found: &Found, request: &Msg, offered: &[std::net::SocketAddr], out: &mut dyn Write, err: &mut dyn Write) -> i32 {
    let mut code = None;
    let done = crate::plugin::run_command(&found.binary, kind.cookie, kind.service, &found.headers, &request.0, offered, &mut |m| {
        match Fields(m).next() {
            Some((2, Field::Bytes(b))) if !b.is_empty() => {
                let _ = out.write_all(b).and_then(|()| out.flush());
            }
            Some((3, Field::Bytes(b))) if !b.is_empty() => {
                let _ = err.write_all(b);
            }
            // A missing field is an exit code of zero.
            other => code = Some(match other {
                Some((1, f)) => f.int(),
                _ => 0,
            }),
        }
        code.is_none()
    });
    let (said, code) = match (code, done) {
        (Some(c), _) => return i32::try_from(c).ok().filter(|c| (0..=255).contains(c)).unwrap_or(255),
        (None, Err(CommandError::Start(e))) => (format!("Failed to create {title} client: {e}"), RPC_FAILED),
        (None, Err(CommandError::Call(e))) => (format!("Failed to receive command response from {}: {e}", kind.name), 1),
        (None, Ok(())) => (format!("{} exited without responding with an error code", kind.name), 1),
    };
    let _ = err.write_all(said.as_bytes());
    code
}

/// The host that the stacks plugin works with, as named by the environment or
/// else the only one that there are credentials for.
fn stacks_host() -> Result<String, Diag> {
    for k in ["TF_STACKS_HOSTNAME", "TF_CLOUD_HOSTNAME"] {
        if let Some(h) = std::env::var(k).ok().map(|h| h.trim().to_string()).filter(|h| !h.is_empty()) {
            return Ok(h);
        }
    }
    let saved = crate::cliconf::credentials_file().and_then(|f| std::fs::read_to_string(f).ok()).and_then(|t| Json::parse(&t).ok());
    let mut hosts: Vec<String> = saved.iter().filter_map(|j| j.get("credentials")).flat_map(Json::as_obj).map(|(h, _)| h.to_lowercase()).filter(|h| crate::login::check_host(h).is_ok()).collect();
    hosts.sort();
    hosts.dedup();
    match &hosts[..] {
        [] => Ok("app.terraform.io".into()),
        [one] => Ok(one.clone()),
        all => Err(Diag::error("Multiple hostnames found in credentials file", format!("Multiple hostnames found in credentials file: {}. Cannot determine which to use. Set TF_STACKS_HOSTNAME or TF_CLOUD_HOSTNAME to specify the intended host.", all.iter().map(|h| crate::value::go_quote(h)).collect::<Vec<_>>().join(", ")))),
    }
}

/// Where the location of the plugin's directory is kept, once it was chosen.
fn stacks_dir_file(s: &Session) -> PathBuf {
    s.data.join(".stackspluginpath")
}

fn prepare_stacks(s: &Session) -> Result<Found, Diags> {
    let fail = |summary: &str, detail: String| -> Diags { Diag::error(summary, detail).into() };
    let binary = std::env::current_exe().map_err(|e| fail("Terraform binary path not found", format!("Terraform binary path not found: {e}")))?;
    let shown = stacks_host()?;
    crate::login::check_host(&shown).map_err(|why| fail("Hostname string cannot be parsed into a svc.Hostname", why.into()))?;
    let host = shown.to_lowercase();
    let http = crate::registry::Http::new();
    let service = |id: &str, title: &str| http.service(&host, id).map_err(|e| match e.contains("does not provide a ") || e.contains("does not support ") {
        true => fail(title, e),
        false => fail("Hostname discovery failed", format!("a network issue prevented cloud configuration; {e}\n\nSet TF_STACKS_HOSTNAME or TF_CLOUD_HOSTNAME to specify the intended host.")),
    });
    let releases = service("stacksplugin.v1", "Stacks plugin service not found")?;
    let api = service("tfe.v2", "HCP Terraform API service not found")?;
    let path = api.find("://").and_then(|i| api[i + 3..].find('/').map(|j| api[i + 3 + j..].to_string())).unwrap_or_default();
    let env = |k: &str| std::env::var(k).unwrap_or_default();
    let token = Some(env("TF_STACKS_TOKEN")).filter(|t| !t.trim().is_empty()).or_else(|| crate::cliconf::get().token(&host)).unwrap_or_default();

    let broken = |e: String| fail("Stacks plugin initialization error", e);
    let chosen = stacks_dir_file(s);
    let dir = match chosen.exists() {
        true => PathBuf::from(std::fs::read_to_string(&chosen).map_err(|e| broken(format!("failed to read stacks plugin stored path file: {e}")))?),
        false => crate::cliconf::dir().unwrap_or_default().join("stacksplugin"),
    };
    std::fs::create_dir_all(&dir).map_err(|e| broken(format!("failed to initialize stacksplugin cache directory: {e}")))?;
    let plugin = match Some(env("TF_STACKS_PLUGIN_DEV_OVERRIDE")).filter(|p| !p.is_empty()) {
        Some(p) => {
            s.show(vec![Diag::warning("Stacks plugin development overrides are in effect", format!("Instead of using the current released version, Terraform is loading the stacks plugin from the following location:\n\n - {p}\n\nOverriding the stacks plugin location can cause unexpected behavior, and is only intended for use when developing new versions of the plugin."))]);
            PathBuf::from(p)
        }
        None => resolve(&Releases::new(STACKS, releases), &dir).map_err(|e| fail("Stacks plugin download error", e))?,
    };
    let headers = [
        ("tfc-address", api.clone()),
        ("tfc-base-path", path),
        ("tfc-display-hostname", shown),
        ("tfc-token", token),
        ("terraform-binary-path", binary.to_string_lossy().into_owned()),
        ("tfc-organization", env("TF_STACKS_ORGANIZATION_NAME")),
        ("tfc-project", env("TF_STACKS_PROJECT_NAME")),
        ("tfc-stack", env("TF_STACKS_STACK_NAME")),
        ("terminal-width", crate::term::columns().unwrap_or(78).to_string()),
    ];
    Ok(Found { binary: plugin, headers: headers.into_iter().map(|(k, v)| (k.to_string(), v)).collect() })
}

/// Splits off the directory given for the plugin. Everything else is meant for
/// the plugin itself, so what cannot be read here is no mistake.
fn stacks_args(args: &[String]) -> (Option<String>, Vec<String>) {
    let mut dir = None;
    let mut given = args.iter();
    while let Some(a) = given.next() {
        let Some(flag) = a.strip_prefix("--").or(a.strip_prefix('-')) else { break };
        match flag.split_once('=') {
            Some(("plugin-cache-dir", d)) => dir = Some(d.to_string()),
            None if flag == "plugin-cache-dir" => dir = given.next().cloned(),
            _ => break,
        }
    }
    (dir.filter(|d| !d.is_empty()), args.iter().filter(|a| !a.starts_with("-plugin-cache-dir")).cloned().collect())
}

/// Runs a command of `terraform stacks`.
pub fn stacks(s: &Session, args: &[String], out: &mut dyn Write, err: &mut dyn Write) -> i32 {
    let (dir, args) = stacks_args(args);
    if let Some(d) = dir {
        let file = stacks_dir_file(s);
        let d = format!("{}/stacksplugin", d.trim_end_matches(['/', '\\']));
        let done = std::fs::create_dir_all(&s.data).and_then(|()| std::fs::write(&file, d));
        if let Err(e) = done {
            eprintln!("{}\n", crate::render::color(&format!("[red]Error storing cached stacks plugin path: failed to create stacks plugin stored path file: {e}[reset]"), s.color));
            return 1;
        }
    }
    let found = match prepare_stacks(s) {
        Ok(f) => f,
        Err(d) => {
            s.show(d);
            return NO_PLUGIN;
        }
    };
    let offered = match crate::rpcapi::offer(["terraform1.dependencies.Dependencies", "terraform1.packages.Packages", "terraform1.stacks.Stacks"]) {
        Ok(o) => o,
        Err(e) => {
            let _ = write!(err, "Failed to create stacks plugin client: {e}");
            return RPC_FAILED;
        }
    };
    let request = args.iter().fold(Msg::new(), |m, a| m.msg(1, a.as_bytes())).int(2, 1).int(3, 2).int(4, 3);
    execute(&STACKS, "stacks plugin", &found, &request, &offered, out, err)
}

/// What the stacks plugin has to say about its commands.
pub fn stacks_help(s: &Session, args: &[String]) -> String {
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let code = stacks(s, args, &mut out, &mut err);
    String::from_utf8_lossy(if code == 0 { &out } else { &err }).into_owned()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_the_directory_is_taken_from_the_plugin() {
        let split = |a: &[&str]| stacks_args(&a.iter().map(|a| a.to_string()).collect::<Vec<_>>());
        let own = |a: &[&str]| a.iter().map(|a| a.to_string()).collect::<Vec<_>>();
        assert_eq!(split(&["-plugin-cache-dir=/x", "init", "-json"]), (Some("/x".into()), own(&["init", "-json"])));
        assert_eq!(split(&["init", "-plugin-cache-dir=/x"]), (None, own(&["init"])));
        assert_eq!(split(&["-help"]), (None, own(&["-help"])));
    }

    #[test]
    fn times_are_written_as_http_dates() {
        assert_eq!(http_date("2024-03-01T05:06:07.5Z").as_deref(), Some("Fri, 01 Mar 2024 05:06:07 GMT"));
        assert_eq!(http_date("1970-01-01T00:00:00Z").as_deref(), Some("Thu, 01 Jan 1970 00:00:00 GMT"));
        assert!(!crate::pgp::keys(KEY).is_empty());
    }
}
