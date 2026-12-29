//! The CLI configuration file: credentials, provider installation methods
//! and other settings that belong to a user rather than to a project.

use crate::config::Static;
use crate::diag::{Diag, Diags};
use crate::hcl::{self, Body};
use crate::json::Json;
use crate::registry::{self, ProviderAddr};
use crate::value::{go_quote, Value};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// Where providers may be installed from.
#[derive(Clone, Debug, PartialEq)]
pub enum Via {
    Direct,
    Files(PathBuf),
    Network(String),
}

#[derive(Clone, Debug)]
pub struct Method {
    pub via: Via,
    /// Address patterns this method is limited to.
    pub include: Option<Vec<String>>,
    pub exclude: Vec<String>,
}

impl Method {
    pub fn all(via: Via) -> Method {
        Method { via, include: None, exclude: Vec::new() }
    }

    pub fn offers(&self, a: &ProviderAddr) -> bool {
        self.include.as_ref().is_none_or(|i| i.iter().any(|p| matches(p, a))) && !self.exclude.iter().any(|p| matches(p, a))
    }
}

fn matches(pattern: &str, a: &ProviderAddr) -> bool {
    let p: Vec<&str> = pattern.split('/').collect();
    let (host, ns, name) = match p[..] {
        [n] => (registry::DEFAULT_HOST, "hashicorp", n),
        [ns, n] => (registry::DEFAULT_HOST, ns, n),
        [h, ns, n] => (h, ns, n),
        _ => return false,
    };
    let is = |p: &str, v: &str| p == "*" || p.eq_ignore_ascii_case(v);
    // In "*/*" the host is still the default registry, as documented.
    is(host, &a.host) && is(ns, &a.namespace) && is(name, &a.name)
}

#[derive(Debug, Default)]
pub struct CliConfig {
    pub plugin_cache: Option<PathBuf>,
    pub methods: Vec<Method>,
    pub overrides: BTreeMap<ProviderAddr, PathBuf>,
    /// Lets the cache be used for providers without a lock file entry.
    pub cache_unlocked: bool,
    /// Providers something else runs, each with its protocol version.
    pub running: BTreeMap<ProviderAddr, (crate::plugin::Place, u32)>,
    /// Services given for hosts instead of asking the hosts themselves.
    pub hosts: BTreeMap<String, BTreeMap<String, String>>,
    tokens: BTreeMap<String, String>,
    /// Hosts whose credentials come from a hand-written configuration file.
    manual: Vec<String>,
    helper: Option<(String, Vec<String>)>,
    helpers: std::collections::BTreeSet<String>,
    installations: usize,
    /// Host blocks and credentials with names no host can have.
    bad_hosts: Vec<(bool, String)>,
    /// Installation methods that cannot be used.
    sources: Diags,
}

fn env_path(k: &str) -> Option<PathBuf> {
    std::env::var_os(k).filter(|v| !v.is_empty()).map(PathBuf::from)
}

/// The per-user directory for plugins and saved credentials.
pub fn dir() -> Option<PathBuf> {
    if cfg!(windows) { env_path("APPDATA").map(|d| d.join("terraform.d")) } else { env_path("HOME").map(|d| d.join(".terraform.d")) }
}

pub fn credentials_file() -> Option<PathBuf> {
    dir().map(|d| d.join("credentials.tfrc.json"))
}

/// `start` is the directory the program was started in, before `-chdir`.
fn config_file(start: &Path) -> Option<PathBuf> {
    env_path("TF_CLI_CONFIG_FILE").or_else(|| env_path("TERRAFORM_CONFIG")).map(|p| start.join(p)).or_else(|| {
        if cfg!(windows) { env_path("APPDATA").map(|d| d.join("terraform.rc")) } else { env_path("HOME").map(|d| d.join(".terraformrc")) }
    })
}

static CONFIG: OnceLock<CliConfig> = OnceLock::new();

/// The configuration, or defaults if `load` has not run.
pub fn get() -> &'static CliConfig {
    CONFIG.get_or_init(|| CliConfig { methods: default_methods(), ..CliConfig::default() })
}

/// Reads the configuration files once, at startup.
/// Returns the problems with the files, then those with what they ask of
/// provider installation.
pub fn load(start: &Path) -> (Diags, Diags) {
    let mut c = CliConfig::default();
    let mut diags = Diags::new();
    let mut given = false;
    let mut files: Vec<(PathBuf, bool)> = config_file(start).into_iter().map(|p| (p, true)).collect();
    if let Some(Ok(rd)) = dir().map(std::fs::read_dir) {
        let mut more: Vec<PathBuf> = rd.flatten().map(|e| e.path()).filter(|p| {
            let n = p.file_name().unwrap_or_default().to_string_lossy().into_owned();
            n.ends_with(".tfrc") || n.ends_with(".tfrc.json")
        }).collect();
        more.sort();
        files.extend(more.into_iter().map(|p| (p, false)));
    }
    for (p, main) in files {
        let text = match std::fs::read_to_string(&p) {
            Ok(t) => t,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                if main && (env_path("TF_CLI_CONFIG_FILE").is_some() || env_path("TERRAFORM_CONFIG").is_some()) {
                    diags.push(Diag::warning("Unable to open CLI configuration file", format!("The CLI configuration file at {} does not exist.", go_quote(&p.display().to_string()))));
                }
                continue;
            }
            Err(e) => {
                diags.push(Diag::error("Error reading CLI configuration file", format!("Error reading {}: {e}.", p.display())));
                continue;
            }
        };
        let saved = Some(&p) == credentials_file().as_ref();
        if p.extension().is_some_and(|e| e == "json") {
            match Json::parse(&text) {
                Ok(j) => {
                    for (h, v) in j.get("credentials").map(Json::as_obj).unwrap_or(&[]) {
                        if let Some(t) = v.get("token").and_then(Json::as_str) {
                            c.tokens.insert(h.to_lowercase(), t.into());
                            if !saved {
                                c.manual.push(h.to_lowercase());
                            }
                        }
                    }
                }
                Err(e) => diags.push(Diag::error("Invalid CLI configuration file", format!("{}: {e}.", p.display()))),
            }
            continue;
        }
        match hcl::parse_settings(hcl::add_source(&p.display().to_string(), &text)) {
            Ok(b) => given |= c.read(&b, &mut diags),
            Err(e) => {
                let e = Diag::from(e);
                diags.push(Diag::error(format!("Error parsing {}: {}; {}", p.display(), e.summary, e.detail), ""));
            }
        }
    }
    if let Some(d) = env_path("TF_PLUGIN_CACHE_DIR") {
        c.plugin_cache = Some(d);
    }
    c.cache_unlocked |= std::env::var("TF_PLUGIN_CACHE_MAY_BREAK_DEPENDENCY_LOCK_FILE").is_ok_and(|v| !v.is_empty() && v != "0");
    if let Ok(t) = std::env::var("TF_REATTACH_PROVIDERS") {
        match running(&t) {
            Ok(r) => c.running = r,
            Err(e) => diags.push(Diag::error("Invalid TF_REATTACH_PROVIDERS", e)),
        }
    }
    if !given {
        c.methods = default_methods();
    }
    diags.extend(c.check());
    let sources = std::mem::take(&mut c.sources);
    let _ = CONFIG.set(c);
    (diags, sources)
}

/// Without explicit settings, local plugin directories take precedence over
/// the registry for the providers they contain.
fn default_methods() -> Vec<Method> {
    let mut dirs: Vec<PathBuf> = vec!["terraform.d/plugins".into()];
    dirs.extend(dir().map(|d| d.join("plugins")));
    if cfg!(windows) {
        dirs.extend(env_path("APPDATA").map(|d| d.join("HashiCorp/Terraform/plugins")));
    } else {
        dirs.extend(env_path("HOME").map(|d| d.join(if cfg!(target_os = "macos") { "Library/Application Support/io.terraform/plugins" } else { ".local/share/terraform/plugins" })));
        dirs.extend(["/usr/local/share/terraform/plugins".into(), "/usr/share/terraform/plugins".into()]);
    }
    let mut out = Vec::new();
    let mut found = Vec::new();
    for d in dirs {
        let has = registry::mirrored(&d);
        if !has.is_empty() {
            found.extend(has.iter().map(|a| a.to_string()));
            out.push(Method::all(Via::Files(d)));
        }
    }
    out.push(Method { via: Via::Direct, include: None, exclude: found });
    out
}

fn expand(s: &str) -> PathBuf {
    let home = std::env::var(if cfg!(windows) { "USERPROFILE" } else { "HOME" }).unwrap_or_default();
    let s = match s.strip_prefix("~/") {
        Some(r) => format!("{home}/{r}"),
        None => s.replace("$HOME", &home),
    };
    s.into()
}

fn position(r: hcl::Range) -> String {
    let (line, col) = hcl::source(r.file).map_or((0, 0), |s| hcl::line_col(&s.text, r.start));
    format!("{line}:{col}")
}

/// `$NAME` and `${NAME}` taken from the environment.
fn from_env(s: &str, unset: &mut dyn FnMut(&str)) -> String {
    let (mut out, mut rest) = (String::new(), s);
    while let Some(i) = rest.find('$') {
        out += &rest[..i];
        rest = &rest[i + 1..];
        let (name, used) = match rest.strip_prefix('{').and_then(|r| r.split_once('}')) {
            Some((n, _)) => (n, n.len() + 2),
            None => {
                let n = rest.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).unwrap_or(rest.len());
                (&rest[..n], n)
            }
        };
        if name.is_empty() {
            out.push('$');
        } else {
            match std::env::var(name) {
                Ok(v) => out += &v,
                Err(_) => unset(name),
            }
        }
        rest = &rest[used..];
    }
    out + rest
}

/// What is wrong with a pattern of `include` or `exclude`, if anything.
fn pattern_problem(p: &str) -> Option<String> {
    let parts: Vec<&str> = p.split('/').collect();
    if !(2..=3).contains(&parts.len()) {
        return Some(format!("invalid provider matching pattern {}: must have either two or three slash-separated segments", go_quote(p)));
    }
    let n = parts.len();
    let (ns, ty) = (parts[n - 2], parts[n - 1]);
    let name = |s: &str| s == "*" || (!s.is_empty() && !s.starts_with('-') && !s.ends_with('-') && s.chars().all(|c| c.is_alphanumeric() || c == '-' || c == '_'));
    if !name(ty) {
        return Some(format!("invalid provider type {} in provider matching pattern {}: must either be the wildcard * or a provider type name", go_quote(ty), go_quote(p)));
    }
    if !name(ns) {
        return Some(format!("invalid registry namespace {} in provider matching pattern {}: must either be the wildcard * or a literal namespace", go_quote(ty), go_quote(p)));
    }
    if n == 3 && parts[0] == "*" && !(ns == "*" && ty == "*") {
        return Some(format!("invalid provider matching pattern {}: hostname can be a wildcard only if both namespace and provider type are also wildcards", go_quote(p)));
    }
    if ns == "*" && ty != "*" {
        return Some(format!("invalid provider matching pattern {}: namespace can be a wildcard only if the provider type is also a wildcard", go_quote(p)));
    }
    None
}

fn value(b: &Body, name: &str, diags: &mut Diags) -> Option<Value> {
    let a = b.attr(name)?;
    crate::eval::eval(&a.expr, &Static).map_err(|e| diags.push(e.into())).ok()
}

fn text(b: &Body, name: &str, diags: &mut Diags) -> Option<String> {
    value(b, name, diags)?.as_str().map(String::from)
}

fn list(b: &Body, name: &str, diags: &mut Diags) -> Option<Vec<String>> {
    Some(value(b, name, diags)?.seq().iter().filter_map(|v| v.as_str().map(String::from)).collect())
}

/// Providers that are already running, as their own tooling describes them.
fn running(t: &str) -> Result<BTreeMap<ProviderAddr, (crate::plugin::Place, u32)>, String> {
    let mut out = BTreeMap::new();
    if t.is_empty() {
        return Ok(out);
    }
    let j = Json::parse(t).map_err(|e| format!("Invalid format for TF_REATTACH_PROVIDERS: {e}"))?;
    for (name, v) in j.as_obj() {
        let addr = ProviderAddr::parse(name).map_err(|e| format!("Error parsing {} as a provider address: {e}", go_quote(name)))?;
        let get = |k: &str| v.get("Addr").and_then(|a| a.get(k)).and_then(Json::as_str).unwrap_or("");
        let place = crate::plugin::Place::parse(get("Network"), get("String")).map_err(|e| format!("{e} for {}", go_quote(name)))?;
        let version = match v.get("ProtocolVersion").and_then(Json::as_i64) {
            Some(6) => 6,
            Some(5) | None => 5,
            Some(n) => return Err(format!("unsupported protocol version {n} for {}", go_quote(name))),
        };
        out.insert(addr, (place, version));
    }
    Ok(out)
}

impl CliConfig {
    /// Whether a provider needs no installation.
    pub fn provided(&self, a: &ProviderAddr) -> bool {
        self.overrides.contains_key(a) || self.running.contains_key(a)
    }

    /// Adds one file; returns whether it sets installation methods.
    fn read(&mut self, b: &Body, diags: &mut Diags) -> bool {
        if let Some(d) = text(b, "plugin_cache_dir", diags).filter(|d| !d.is_empty()) {
            self.plugin_cache = Some(from_env(&d, &mut |_| {}).into());
        }
        self.cache_unlocked |= value(b, "plugin_cache_may_break_dependency_lock_file", diags).and_then(|v| v.as_bool()) == Some(true);
        for b in &b.blocks {
            let label = b.labels.first().map(|l| l.0.to_string());
            match (&*b.ty, label) {
                ("credentials", Some(h)) => {
                    self.hostname("credentials", &h);
                    if let Some(t) = text(&b.body, "token", diags) {
                        self.tokens.insert(h.to_lowercase(), t);
                        self.manual.push(h.to_lowercase());
                    }
                }
                ("credentials_helper", Some(n)) => {
                    self.helpers.insert(n.clone());
                    self.helper = Some((n, list(&b.body, "args", diags).unwrap_or_default()));
                }
                ("host", Some(h)) => {
                    self.hostname("host", &h);
                    let services = value(&b.body, "services", diags);
                    let m = services.iter().filter_map(|v| v.entries()).flatten().filter_map(|(k, v)| Some((k.to_string(), v.as_str()?.to_string())));
                    self.hosts.insert(h.to_lowercase(), m.collect());
                }
                _ => {}
            }
        }
        // Only the first block counts, but every one is checked.
        let mut given = false;
        for a in b.attrs.iter().filter(|a| &*a.name == "provider_installation") {
            diags.push(Diag::error("Invalid provider_installation block", format!("The provider_installation block at {} must not be introduced with an equals sign.", position(a.name_r))));
        }
        for b in b.blocks.iter().filter(|b| &*b.ty == "provider_installation") {
            self.installations += 1;
            given = true;
            self.installation(b, self.installations == 1, diags);
        }
        given
    }

    fn installation(&mut self, b: &hcl::Block, used: bool, diags: &mut Diags) {
        let at = position(b.ty_r);
        let block = "Invalid provider_installation block";
        let method = "Invalid provider_installation method block";
        if !b.labels.is_empty() {
            diags.push(Diag::error(block, format!("The provider_installation block at {at} must not have any labels.")));
        }
        enum Item<'a> {
            Attr,
            Block(&'a hcl::Block),
        }
        let mut items: Vec<(u32, Item)> = b.body.attrs.iter().map(|a| (a.name_r.start, Item::Attr)).chain(b.body.blocks.iter().map(|m| (m.ty_r.start, Item::Block(m)))).collect();
        items.sort_by_key(|i| i.0);
        let (mut methods, mut overrides) = (Vec::new(), BTreeMap::new());
        for (_, item) in items {
            let Item::Block(m) = item else {
                diags.push(Diag::error(method, format!("The items inside the provider_installation block at {at} must all be blocks.")));
                continue;
            };
            if !m.labels.is_empty() {
                diags.push(Diag::error(method, format!("The blocks inside the provider_installation block at {at} may not have any labels.")));
            }
            let kind = &*m.ty;
            let required = |name: &str, diags: &mut Diags| {
                let v = text(&m.body, name, diags).filter(|v| !v.is_empty());
                if v.is_none() {
                    diags.push(Diag::error(method, format!("Invalid {kind} block at {at}: \"{name}\" argument is required.")));
                }
                v
            };
            let via = match kind {
                "direct" => Some(Via::Direct),
                "filesystem_mirror" => required("path", diags).map(|p| Via::Files(expand(&p))),
                "network_mirror" => required("url", diags).map(Via::Network),
                "dev_overrides" => {
                    if !methods.is_empty() {
                        diags.push(Diag::error(method, format!("The dev_overrides block at {} must appear before all other installation methods, because development overrides always have the highest priority.", position(m.ty_r))));
                        continue;
                    }
                    for a in &m.body.attrs {
                        self.dev_one(&a.name, &a.expr, &at, &mut overrides, diags);
                    }
                    continue;
                }
                t => {
                    diags.push(Diag::error(method, format!("Unknown provider installation method {} at {}.", go_quote(t), position(m.ty_r))));
                    None
                }
            };
            if let Some(via) = via {
                methods.push(Method { via, include: list(&m.body, "include", diags), exclude: list(&m.body, "exclude", diags).unwrap_or_default() });
            }
        }
        if !used {
            return;
        }
        self.overrides.extend(overrides);
        for mut m in methods {
            if let Via::Network(u) = &mut m.via {
                if !u.strip_prefix("https://").is_some_and(|r| !r.is_empty() && !r.starts_with('/')) {
                    self.sources.push(Diag::error("Invalid URL for provider installation source", format!("Cannot use {} as a URL for a network provider mirror: the mirror must be at an https: URL.", go_quote(u))));
                    continue;
                }
                if !u.ends_with('/') {
                    u.push('/');
                }
            }
            let wrong = |what: &str, p: &[String]| p.iter().find_map(|p| pattern_problem(p)).map(|why| Diag::error(format!("Invalid provider source {what} patterns"), format!("CLI config specifies invalid provider {what} patterns: {why}.")));
            match wrong("inclusion", m.include.as_deref().unwrap_or(&[])).or_else(|| wrong("exclusion", &m.exclude)) {
                Some(d) => self.sources.push(d),
                None => self.methods.push(m),
            }
        }
    }

    fn hostname(&mut self, what: &str, h: &str) {
        let name = h.rsplit_once(':').filter(|(_, p)| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit())).map_or(h, |x| x.0);
        let why = if name.is_empty() || name.split('.').any(str::is_empty) {
            "hostname contains empty label (two consecutive periods)".to_string()
        } else if let Some(c) = name.chars().find(|c| c.is_ascii() && !(c.is_ascii_alphanumeric() || matches!(c, '-' | '.'))) {
            format!("idna: disallowed rune U+{:04X}", c as u32)
        } else {
            return;
        };
        self.bad_hosts.push((what != "host", format!("The {what} {} block has an invalid hostname: {why}", go_quote(h))));
    }

    fn dev_one(&mut self, name: &str, e: &hcl::Expr, at: &str, into: &mut BTreeMap<ProviderAddr, PathBuf>, diags: &mut Diags) {
        let Some(raw) = crate::eval::eval(e, &Static).ok().and_then(|v| v.as_str().map(String::from)) else {
            diags.push(Diag::error("Invalid provider_installation method block", format!("Invalid dev_overrides block at {at}: {name} must be a string.")));
            return;
        };
        let addr = match registry::typed(name) {
            Ok(a) => a,
            Err(why) => {
                diags.push(Diag::error("Invalid provider installation dev overrides", format!("The entry {} in {at} is not a valid provider source string.\n\n{why}", go_quote(name))));
                return;
            }
        };
        let mut unset = Vec::new();
        let dir = from_env(&raw, &mut |v| {
            if !unset.iter().any(|u| u == v) {
                unset.push(v.to_string());
                diags.push(Diag::error("Interpolated environment variable not set", format!("The environment variable {v} is not set or empty and can result in undesired behavior")));
            }
        });
        into.insert(addr, Path::new(&dir).components().collect());
    }

    /// Problems that only show once every file has been read.
    fn check(&self) -> Diags {
        let mut bad = self.bad_hosts.clone();
        bad.sort_by_key(|b| b.0);
        let mut out: Diags = bad.into_iter().map(|b| Diag::error(b.1, "")).collect();
        if self.helpers.len() > 1 {
            out.push(Diag::error("No more than one credentials_helper block may be specified", ""));
        }
        if self.installations > 1 {
            out.push(Diag::error("No more than one provider_installation block may be specified", ""));
        }
        if let Some(d) = &self.plugin_cache {
            if let Err(e) = std::fs::metadata(d) {
                let op = if cfg!(windows) { "GetFileAttributesEx" } else { "stat" };
                out.push(Diag::error(format!("The specified plugin cache dir {0} cannot be opened: {op} {0}: {1}", d.display(), registry::plain(&e)), ""));
            }
        }
        out
    }

    /// What `init` says about providers it will leave alone.
    pub fn init_warnings(&self) -> Diags {
        let mut out = Diags::new();
        if !self.overrides.is_empty() {
            let list: String = self.overrides.iter().map(|(a, d)| format!(" - {} in {}\n", a.display(), d.display())).collect();
            out.push(Diag::warning("Provider development overrides are in effect", format!("The following provider development overrides are set in the CLI configuration:\n{list}\nThese providers are not installed as part of init since they were overwritten. If this is unintentional please re-run without the development overrides set.")));
        }
        if !self.running.is_empty() {
            let list: String = self.running.keys().map(|a| format!(" - {}\n", a.display())).collect();
            out.push(Diag::warning("Unmanaged providers are in effect", format!("The following unmanaged providers are set via the TF_REATTACH_PROVIDERS environment variable:\n{list}\nThese providers will not be installed as part of init, nor init -upgrade. Their entries in the dependency lock file will be left unchanged, if present. If this is unintentional please re-run without TF_REATTACH_PROVIDERS set.")));
        }
        out
    }

    /// A warning for commands that run with overridden providers.
    pub fn override_warning(&self) -> Option<Diag> {
        if self.overrides.is_empty() {
            return None;
        }
        let list: String = self.overrides.iter().map(|(a, d)| format!(" - {} in {}\n", a.display(), d.display())).collect();
        Some(Diag::warning("Provider development overrides are in effect", format!("The following provider development overrides are set in the CLI configuration:\n{list}\nThe behavior may therefore not match any released version of the provider and applying changes may cause the state to become incompatible with published releases.")))
    }

    /// The API token for a host. Environment variables win over files, and
    /// files over a credentials helper.
    pub fn token(&self, host: &str) -> Option<String> {
        let host = host.to_lowercase();
        let name = |h: &str| format!("TF_TOKEN_{}", h.replace('-', "__").replace('.', "_"));
        for k in [name(&host), format!("TF_TOKEN_{}", host.replace('.', "_"))] {
            if let Some(t) = std::env::vars().find(|(n, _)| n.eq_ignore_ascii_case(&k)).map(|(_, v)| v).filter(|v| !v.is_empty()) {
                return Some(t);
            }
        }
        if let Some(t) = self.tokens.get(&host) {
            return Some(t.clone());
        }
        let out = self.helper("get", &host, None).ok()??;
        Json::parse(&out).ok()?.get("token")?.as_str().map(String::from)
    }

    pub fn is_manual(&self, host: &str) -> bool {
        self.manual.iter().any(|h| *h == host.to_lowercase())
    }

    /// Whether `logout` would have something to remove.
    pub fn has_saved(&self, host: &str) -> bool {
        match self.helper {
            Some(_) => matches!(self.helper("get", host, None), Ok(Some(t)) if Json::parse(&t).is_ok_and(|j| j.get("token").is_some())),
            None => self.tokens.contains_key(&host.to_lowercase()),
        }
    }

    pub fn helper_name(&self) -> Option<&str> {
        self.helper.as_ref().map(|h| &*h.0)
    }

    /// Runs the configured credentials helper, if there is one.
    fn helper(&self, verb: &str, host: &str, input: Option<&str>) -> Result<Option<String>, String> {
        use std::io::Write;
        let Some((name, args)) = &self.helper else { return Ok(None) };
        let exe = format!("terraform-credentials-{name}{}", std::env::consts::EXE_SUFFIX);
        let path = dir().map(|d| d.join("plugins").join(&exe)).filter(|p| p.is_file()).unwrap_or(exe.clone().into());
        let mut c = std::process::Command::new(&path);
        c.args(args).args([verb, host]).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped());
        c.stdin(if input.is_some() { std::process::Stdio::piped() } else { std::process::Stdio::null() });
        let mut p = c.spawn().map_err(|e| format!("cannot run {exe}: {e}"))?;
        if let (Some(t), Some(mut i)) = (input, p.stdin.take()) {
            i.write_all(t.as_bytes()).map_err(|e| e.to_string())?;
        }
        let o = p.wait_with_output().map_err(|e| e.to_string())?;
        if !o.status.success() {
            return Err(format!("{exe}: {}", String::from_utf8_lossy(&o.stderr).trim()));
        }
        Ok(Some(String::from_utf8_lossy(&o.stdout).into_owned()))
    }

    /// Saves a token, or removes it when `None`.
    pub fn store(&self, host: &str, token: Option<&str>) -> Result<(), String> {
        let host = host.to_lowercase();
        let body = token.map(|t| Json::Obj(vec![("token".into(), Json::str(t))]));
        if self.helper.is_some() {
            let verb = if token.is_some() { "store" } else { "forget" };
            return self.helper(verb, &host, body.map(|b| b.compact()).as_deref()).map(|_| ());
        }
        let path = credentials_file().ok_or("there is no home directory to keep credentials in")?;
        let old = match std::fs::read_to_string(&path) {
            Ok(t) => Json::parse(&t).map_err(|e| format!("{}: {e}", path.display()))?,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Json::Obj(Vec::new()),
            Err(e) => return Err(format!("{}: {e}", path.display())),
        };
        let mut creds: Vec<(String, Json)> = old.get("credentials").map(Json::as_obj).unwrap_or(&[]).iter().filter(|(h, _)| h.to_lowercase() != host).cloned().collect();
        creds.extend(body.map(|b| (host, b)));
        let mut all: Vec<(String, Json)> = old.as_obj().iter().filter(|(k, _)| k != "credentials").cloned().collect();
        all.push(("credentials".into(), Json::Obj(creds)));
        write_private(&path, (Json::Obj(all).pretty(2) + "\n").as_bytes()).map_err(|e| format!("{}: {e}", path.display()))
    }
}

/// Writes a file only the current user may read.
fn write_private(path: &Path, data: &[u8]) -> std::io::Result<()> {
    if let Some(d) = path.parent() {
        std::fs::create_dir_all(d)?;
    }
    #[cfg(unix)]
    {
        use std::io::Write;
        use std::os::unix::fs::OpenOptionsExt;
        let tmp = path.with_extension(format!("tmp{}", std::process::id()));
        let mut f = std::fs::OpenOptions::new().write(true).create_new(true).mode(0o600).open(&tmp)?;
        f.write_all(data).and_then(|()| f.sync_all())?;
        std::fs::rename(&tmp, path)
    }
    // Files under %APPDATA% are private to the user by inheritance.
    #[cfg(not(unix))]
    registry::write_atomic(path, data)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn installation_methods_are_read_and_matched() {
        let src = "credentials \"Reg.Example.com\" { token = \"t\" }\nprovider_installation {\n  dev_overrides { \"acme/dev\" = \"/tmp/dev\" }\n  filesystem_mirror {\n    path = \"/m\"\n    include = [\"acme/*\"]\n  }\n  direct { exclude = [\"acme/*\"] }\n}\n";
        let mut c = CliConfig::default();
        let mut d = Diags::new();
        assert!(c.read(&hcl::parse_settings(hcl::add_source("rc", src)).unwrap(), &mut d) && d.is_empty(), "{d:?}");
        let a = ProviderAddr::parse("acme/x").unwrap();
        let n = ProviderAddr::parse("null").unwrap();
        assert!(c.methods[0].offers(&a) && !c.methods[0].offers(&n));
        assert!(!c.methods[1].offers(&a) && c.methods[1].offers(&n));
        assert_eq!(c.tokens["reg.example.com"], "t");
        assert!(c.is_manual("reg.example.com") && c.overrides.len() == 1);
    }
}
