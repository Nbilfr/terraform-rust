//! What every command needs: settings, configuration, variables and state.

use crate::backend::{Backend, LockInfo};
use crate::config::{self, Config};
use crate::core::{Core, Opts};
use crate::diag::{Diag, Diags};
use crate::hcl;
use crate::json::Json;
use crate::modules::Manifest;
use crate::registry::{self, ProviderAddr};
use crate::state::{State, Store};
use crate::value::{go_quote, Str, Type, Value};
use crate::version::Constraint;
use std::collections::BTreeMap;
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::Duration;

/// Parsed command-line options.
#[derive(Default, Debug)]
pub struct Args {
    pub flags: Vec<(String, String)>,
    pub pos: Vec<String>,
}

impl Args {
    /// `spec` names the options; those ending in `=` take a value.
    pub fn parse(args: &[String], spec: &str) -> Result<Args, String> {
        Args::parse_after(0, args, spec)
    }

    /// Like `parse`, for arguments that begin with the words of a subcommand.
    pub fn parse_after(words: usize, args: &[String], spec: &str) -> Result<Args, String> {
        let spec: Vec<&str> = spec.split_whitespace().chain(["no-color"]).collect();
        let mut out = Args { pos: args[..words].to_vec(), ..Args::default() };
        // How things are shown may be said anywhere, also after the last option.
        let (shown, rest): (Vec<&String>, Vec<&String>) = args[words..].iter().partition(|a| *a == "-no-color" || *a == "-compact-warnings" && spec.contains(&"compact-warnings"));
        out.flags.extend(shown.iter().map(|a| (a[1..].to_string(), "true".to_string())));
        let mut it = rest.into_iter();
        while let Some(a) = it.next() {
            if a == "--" {
                break;
            }
            let Some(name) = a.strip_prefix("--").or(a.strip_prefix('-')).filter(|n| !n.is_empty()) else {
                // The first word that is not an option ends the options.
                out.pos.push(a.clone());
                break;
            };
            let (name, val) = name.split_once('=').map_or((name, None), |(n, v)| (n, Some(v.to_string())));
            if spec.contains(&name) {
                let v = val.unwrap_or("true".into());
                if !matches!(&*v, "true" | "false" | "1" | "0") {
                    return Err(format!("invalid boolean value {} for -{name}: parse error", go_quote(&v)));
                }
                out.flags.push((name.into(), if v == "1" { "true".into() } else if v == "0" { "false".into() } else { v }));
            } else if spec.iter().any(|s| s.strip_suffix('=') == Some(name)) {
                let v = val.or_else(|| it.next().cloned()).ok_or(format!("flag needs an argument: -{name}"))?;
                let wrong = match name {
                    "parallelism" | "run-parallelism" | "module-depth" => v.parse::<i64>().is_err(),
                    "lock-timeout" => duration(&v).is_err(),
                    _ => false,
                };
                if wrong {
                    return Err(format!("invalid value {} for flag -{name}: parse error", go_quote(&v)));
                }
                out.flags.push((name.into(), v));
            } else {
                return Err(format!("flag provided but not defined: -{name}"));
            }
        }
        out.pos.extend(it.cloned());
        Ok(out)
    }

    pub fn get(&self, name: &str) -> Option<&str> {
        self.flags.iter().rev().find(|(n, _)| n == name).map(|(_, v)| &**v)
    }

    pub fn all<'a>(&'a self, name: &'a str) -> impl Iterator<Item = &'a str> {
        self.flags.iter().filter(move |(n, _)| n == name).map(|(_, v)| &**v)
    }

    pub fn on(&self, name: &str, default: bool) -> bool {
        self.get(name).map_or(default, |v| v == "true")
    }
}

/// Whether the running command writes its problems the older way, with the
/// whole message in one colour and an empty line after it.
pub static OLDER: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
/// Whether to say how to get help once the problems have been shown.
pub static HINT: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// A mistake in how the command was called.
pub fn usage(d: impl Into<Diags>) -> Diags {
    HINT.store(true, std::sync::atomic::Ordering::Relaxed);
    d.into()
}

/// Checks the `-policies` paths; `query` insists on directories.
pub fn policy_paths(a: &Args, sets: bool) -> Result<(), Diags> {
    let mut bad = Diags::new();
    let mut refuse = |detail: String| bad.push(Diag::error("Invalid policy path", detail));
    for path in a.all("policies") {
        if sets && path.is_empty() {
            refuse("The -policies option requires the path of a policy set directory, but was given an empty value.".into());
            continue;
        }
        match std::fs::metadata(path) {
            Ok(m) if sets && !m.is_dir() => refuse(format!("The policy path {path} is not a directory. The -policies option requires the path of a policy set directory, not an individual policy file.")),
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                let what = if sets { "The -policies option requires the path of an existing policy set directory." } else { "Please ensure the file or directory exists and the path is correct." };
                refuse(format!("Terraform cannot find the policy path at {path}. {what}"));
            }
            Err(e) => refuse(format!("Terraform could not read the policy path at {path}: {e}.")),
        }
    }
    if bad.is_empty() { Ok(()) } else { Err(bad) }
}

pub struct Session {
    pub color: bool,
    pub width: usize,
    pub data: PathBuf,
    pub input: bool,
    pub compact: bool,
    pub automation: bool,
    /// Every option given, for the ones that set variables.
    pub flags: Vec<(String, String)>,
}

pub fn duration(s: &str) -> Result<Duration, String> {
    let bad = || format!("invalid duration {}", go_quote(s));
    let (mut total, mut num) = (0f64, String::new());
    let mut it = s.chars().peekable();
    while let Some(c) = it.next() {
        if c.is_ascii_digit() || c == '.' {
            num.push(c);
            continue;
        }
        let n: f64 = std::mem::take(&mut num).parse().map_err(|_| bad())?;
        total += n * match c {
            'h' => 3600.0,
            'm' if it.peek() == Some(&'s') => { it.next(); 0.001 }
            'm' => 60.0,
            's' => 1.0,
            _ => return Err(bad()),
        };
    }
    if num.is_empty() || num == "0" { Ok(Duration::from_secs_f64(total)) } else { Err(bad()) }
}

/// Reads one line; `None` at end of input.
pub fn read_line() -> Option<String> {
    let mut l = String::new();
    match std::io::stdin().lock().read_line(&mut l) {
        Ok(n) if n > 0 => Some(l.trim_end_matches(['\n', '\r']).to_string()),
        _ => None,
    }
}

/// Marks hashes of backend blocks that this program computed.
const HASH_TAG: i64 = 0x5253;

/// Settings that matter when comparing two backend configurations.
pub fn normal(b: &(String, BTreeMap<String, Value>)) -> (String, Vec<(String, String)>) {
    (b.0.clone(), b.1.iter().filter(|(_, v)| !v.is_null()).map(|(k, v)| (k.clone(), v.to_plain_json().compact())).collect())
}

fn block_hash(b: &(String, BTreeMap<String, Value>)) -> i64 {
    let (kind, all) = normal(b);
    let parts = std::iter::once(kind).chain(all.into_iter().flat_map(|(k, v)| [k, v]));
    // FNV-1a, with a separator that cannot be part of any text.
    let h = parts.flat_map(|p| p.into_bytes().into_iter().chain([0xff])).fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100_0000_01b3));
    ((h >> 32) << 16) as i64 | HASH_TAG
}

impl Session {
    pub fn new(a: &Args) -> Session {
        let env = |k: &str| std::env::var(k).ok().filter(|v| !v.is_empty());
        let input = env("TF_INPUT").is_none_or(|v| v != "0" && v != "false");
        Session {
            color: !a.on("no-color", false),
            width: crate::term::columns().unwrap_or(78),
            data: env("TF_DATA_DIR").map_or(".terraform".into(), PathBuf::from),
            input: a.on("input", input),
            compact: a.on("compact-warnings", false),
            automation: env("TF_IN_AUTOMATION").is_some(),
            flags: a.flags.clone(),
        }
    }

    /// Prints problems and returns whether any was an error.
    pub fn show(&self, d: Diags) -> bool {
        let bad = crate::diag::has_errors(&d);
        let mut out = std::io::stdout();
        // Programs get every warning; only people are spared the repetition.
        if crate::ui::json() {
            crate::diag::ordered(d).iter().for_each(crate::ui::diag);
            return bad;
        }
        let d = crate::diag::consolidate(d);
        if self.compact && d.iter().any(|d| !d.error) {
            println!("{}", crate::render::color("\n[bold][yellow]Warnings:[reset]\n", self.color));
            for w in d.iter().filter(|d| !d.error) {
                println!("- {}", w.summary);
            }
            println!("\nTo see the full warning notes, run Terraform without -compact-warnings.");
        }
        for d in d.iter().filter(|d| d.error || !self.compact) {
            let mut t = crate::diag::render(d, self.color, self.width);
            if OLDER.load(std::sync::atomic::Ordering::Relaxed) && !d.bare {
                t = if self.color { format!("\x1b[{}m{t}\x1b[0m\x1b[0m\n", if d.error { 31 } else { 33 }) } else { t + "\n" };
            }
            if d.error {
                let _ = out.flush();
                eprint!("{t}");
            } else {
                print!("{t}");
            }
        }
        let _ = out.flush();
        bad
    }

    pub fn fail(&self, s: &str, d: impl Into<String>) -> i32 {
        self.show(vec![Diag::error(s, d)]);
        1
    }

    /// Asks a question on the terminal.
    pub fn ask(&self, query: &str, detail: &str) -> Option<String> {
        self.ask_in(query, detail, self.color)
    }

    /// `ask`, for the commands that never turned colour on for their prompts.
    pub fn ask_in(&self, query: &str, detail: &str, color: bool) -> Option<String> {
        let body: String = detail.lines().map(|l| format!("  {l}\n")).collect();
        // A blank line only sets off a description that is there.
        let body = if body.is_empty() { body } else { body + "\n" };
        print!("{}\n{body}  {}", crate::render::color(&format!("[reset][bold]{query}[reset]"), color), crate::render::color("[bold]Enter a value:[reset] ", color));
        let _ = std::io::stdout().flush();
        let l = read_line();
        // Nothing was typed at the end of input, so no line needs ending.
        if l.is_some() {
            println!();
        }
        l
    }

    // ---- Workspaces ----

    pub fn workspace(&self) -> String {
        if let Ok(w) = std::env::var("TF_WORKSPACE") {
            if !w.is_empty() {
                return w;
            }
        }
        std::fs::read_to_string(self.data.join("environment")).ok().map(|s| s.trim().to_string()).filter(|s| !s.is_empty()).unwrap_or("default".into())
    }

    pub fn select(&self, w: &str) -> Result<(), String> {
        std::fs::create_dir_all(&self.data).and_then(|()| registry::write_atomic(&self.data.join("environment"), w.as_bytes())).map_err(|e| e.to_string())
    }

    // ---- Configuration ----

    pub fn config(&self) -> Result<Config, Diags> {
        self.load(false)
    }

    /// The configuration, with query files if wanted.
    pub fn load(&self, queries: bool) -> Result<Config, Diags> {
        self.load_from(Path::new("."), queries)
    }

    pub fn load_from(&self, dir: &Path, queries: bool) -> Result<Config, Diags> {
        config::load_with(dir, &mut Manifest::read(&self.data), &|m| self.constants(m), queries)
    }

    /// Values from outside for the variables of the root module.
    pub fn constants(&self, m: &config::Module) -> Result<BTreeMap<Str, Value>, Diags> {
        Ok(self.var_values(&m.vars, &self.flags)?.0)
    }

    /// Settings of the backend block, with values from anywhere they are allowed.
    pub fn backend_block(&self, cfg: &Config, vars: &BTreeMap<Str, Value>) -> Result<Option<(String, BTreeMap<String, Value>)>, Diags> {
        let Some(b) = cfg.modules[0].cloud.as_ref().or(cfg.modules[0].backend.as_ref()) else { return Ok(None) };
        let kind = match &cfg.modules[0].cloud {
            Some(_) => "cloud".to_string(),
            None => b.labels.first().map_or(String::new(), |l| l.0.to_string()),
        };
        if let Some(d) = unsupported_backend(b).filter(|_| kind != "cloud") {
            return Err(d.into());
        }
        // Backends are chosen before any resource exists, but variables and
        // locals built from them are already settled.
        let mini = Config { modules: vec![config::Module { vars: cfg.modules[0].vars.clone(), locals: cfg.modules[0].locals.clone(), dir: ".".into(), ..Default::default() }], warnings: Vec::new() };
        let core = Core::new(mini, self.opts(vars.clone()), BTreeMap::new(), State::default())?;
        let (path, rep) = (Vec::new(), crate::core::Rep::default());
        let mut out = BTreeMap::new();
        let stray: Diags = b.body.attrs.iter().filter_map(|a| crate::backend::unknown(&kind, &a.name).map(|more| Diag::error("Unsupported argument", format!("An argument named {} is not expected here.{more}", go_quote(&a.name))).at(a.name_r))).collect();
        if !stray.is_empty() {
            return Err(stray);
        }
        // Only variables settled before anything runs may be used here.
        let mut late = Diags::new();
        for a in &b.body.attrs {
            a.expr.refs(&mut |root, steps, r| {
                let name = crate::decode::names(steps).first().map(|n| n.to_string()).unwrap_or_default();
                if &**root == "var" && cfg.modules[0].vars.get(name.as_str()).is_some_and(|v| !v.constant) {
                    late.push(Diag::error("Variables not allowed", "Variables may not be used here.").at(r));
                }
            });
        }
        if !late.is_empty() {
            return Err(late);
        }
        for a in &b.body.attrs {
            match core.eval(&a.expr, &core.scope(0, &path, &rep)) {
                Ok(v) if v.wholly_known() => {
                    out.insert(a.name.to_string(), v.unmark_deep());
                }
                _ => return Err(std::mem::take(&mut *crate::core::lock(&core.diags))),
            }
        }
        if kind == "local" {
            let empty: Diags = [("path", "state file", "path"), ("workspace_dir", "workspace directory", "workspace_dir")].iter().filter(|(k, ..)| out.get(*k).and_then(Value::as_str) == Some("")).filter_map(|(k, what, name)| {
                let a = b.body.attr(k)?;
                Some(Diag::error(format!("Invalid local {what} path"), format!("The \"{name}\" attribute value must not be empty.")).at(a.expr.r))
            }).collect();
            if !empty.is_empty() {
                return Err(empty);
            }
        }
        // Some backends group settings in blocks, such as "assume_role".
        for x in &b.body.blocks {
            let mut m = BTreeMap::new();
            for a in &x.body.attrs {
                match core.eval(&a.expr, &core.scope(0, &path, &rep)) {
                    Ok(v) if v.wholly_known() => {
                        m.insert(a.name.clone(), v.unmark_deep());
                    }
                    _ => return Err(std::mem::take(&mut *crate::core::lock(&core.diags))),
                }
            }
            if crate::backend::unknown(&kind, &x.ty).is_some() || !x.body.blocks.is_empty() || !x.labels.is_empty() || out.contains_key(&*x.ty) {
                return Err(Diag::error("Unsupported block type", format!("Blocks of type {} are not expected here.", go_quote(&x.ty))).at(x.ty_r).into());
            }
            out.insert(x.ty.to_string(), Value::object(m));
        }
        Ok(Some((kind, out)))
    }

    pub fn opts(&self, vars: BTreeMap<Str, Value>) -> Opts {
        Opts {
            parallelism: 10, minimal: false, refresh: true, destroy: false, refresh_only: false, targets: Vec::new(), excludes: Vec::new(), replace: Vec::new(), generate: None, invoke: None,
            workspace: self.workspace(), color: self.color, vars, plan_time: crate::funcs::now(),
        }
    }

    fn saved_path(&self) -> PathBuf {
        self.data.join("terraform.tfstate")
    }

    /// The backend chosen by the last init.
    pub fn saved_backend(&self) -> Option<(String, BTreeMap<String, Value>)> {
        let j = Json::parse(&std::fs::read_to_string(self.saved_path()).ok()?).ok()?;
        let b = j.get("backend")?;
        let conf = b.get("config").map(Json::as_obj).unwrap_or(&[]).iter().filter(|(_, v)| !matches!(v, Json::Null));
        Some((b.get("type")?.as_str()?.into(), conf.map(|(k, v)| (k.clone(), Value::from_plain_json(v))).collect()))
    }

    /// Whether the block that led to the saved settings is still the same.
    pub fn unchanged(&self, block: &(String, BTreeMap<String, Value>), saved: &(String, BTreeMap<String, Value>)) -> bool {
        let hash = std::fs::read_to_string(self.saved_path()).ok().and_then(|t| Json::parse(&t).ok()).and_then(|j| j.get("backend")?.get("hash")?.as_i64()).unwrap_or(0);
        if hash & 0xffff == HASH_TAG {
            return hash == block_hash(block);
        }
        // Another program saved this. Its hash means nothing here, but no
        // setting of the block may contradict what it saved.
        let (b, s) = (normal(block), normal(saved));
        b.0 == s.0 && b.1.iter().all(|x| s.1.contains(x))
    }

    pub fn save_backend(&self, b: Option<&(String, BTreeMap<String, Value>)>, written: Option<&(String, BTreeMap<String, Value>)>) -> Result<(), String> {
        let p = self.saved_path();
        let Some((kind, conf)) = b else {
            return match std::fs::remove_file(&p) {
                Err(e) if e.kind() != std::io::ErrorKind::NotFound => Err(e.to_string()),
                _ => Ok(()),
            };
        };
        let o = |v: Vec<(&str, Json)>| Json::Obj(v.into_iter().map(|(k, v)| (k.to_string(), v)).collect());
        let j = o(vec![
            ("version", Json::int(3)), ("terraform_version", Json::str(config::VERSION)),
            ("backend", o(vec![("type", Json::str(kind)), ("config", Json::Obj(conf.iter().map(|(k, v)| (k.clone(), v.to_plain_json())).collect())), ("hash", Json::int(written.map_or(0, block_hash)))])),
        ]);
        std::fs::create_dir_all(&self.data).and_then(|()| registry::write_atomic(&p, (j.pretty(2) + "\n").as_bytes())).map_err(|e| e.to_string())
    }

    pub fn open_backend(b: Option<&(String, BTreeMap<String, Value>)>) -> Result<Backend, Diags> {
        match b {
            None => Ok(Backend::local(Path::new(""))),
            Some((k, c)) => Backend::new(k, c, Path::new("")).map_err(|e| Diag::error("Invalid backend configuration", e).into()),
        }
    }

    /// The backend to use now, insisting that init has seen it.
    pub fn backend(&self, cfg: Option<&Config>, vars: &BTreeMap<Str, Value>) -> Result<Backend, Diags> {
        #[cfg(feature = "experiments")]
        match cfg {
            Some(cfg) => {
                if let Some(b) = crate::statestore::backend(self, cfg, vars)? {
                    return Ok(b);
                }
            }
            None => {
                if let Some(old) = crate::statestore::saved(self) {
                    let now = crate::statestore::reopen(self, &old, &registry::read_locks(Path::new("."))?)?;
                    return Ok(Backend::Remote(Box::new(now.store)));
                }
            }
        }
        let saved = self.saved_backend();
        let Some(cfg) = cfg else { return Self::open_backend(saved.as_ref()) };
        let want = self.backend_block(cfg, vars).map_err(|mut d| {
            d.iter_mut().filter(|d| d.summary == "Unsupported backend type").for_each(|d| d.summary = "Invalid backend type".into());
            d
        })?;
        let hosted = |b: &Option<(String, BTreeMap<String, Value>)>| b.as_ref().is_some_and(|b| b.0 == "cloud");
        let ours = hosted(&want) || hosted(&saved);
        let need = |why: &str| -> Diags {
            if ours {
                let why = match &saved {
                    None => "Initial configuration of HCP Terraform or Terraform Enterprise.".to_string(),
                    Some((k, _)) if k != "cloud" => format!("Changed from backend {} to HCP Terraform", go_quote(k)),
                    Some(_) => "HCP Terraform configuration block has changed".to_string(),
                };
                if saved.as_ref().is_some_and(|b| b.0 == "cloud") && !hosted(&want) {
                    let to = want.as_ref().map_or("local", |b| &b.0);
                    return Diag::error("Backend initialization required, please run \"terraform init\"", format!("Reason: Changed from HCP Terraform to backend {}", go_quote(to))).into();
                }
                return Diag::error("HCP Terraform or Terraform Enterprise initialization required: please run \"terraform init\"", format!("Reason: {why}\n\nChanges to the HCP Terraform configuration block require reinitialization, to\ndiscover any changes to the available workspaces.\n\nTo re-initialize, run:\n  terraform init\n\nTerraform has not yet made changes to your existing configuration or state.")).into();
            }
            Diag::error("Backend initialization required, please run \"terraform init\"", format!("Reason: {why}\n\nThe \"backend\" is the interface that Terraform uses to store state,\nperform operations, etc. If this message is showing up, it means that the\nTerraform configuration you're using is using a custom configuration for\nthe Terraform backend.\n\nChanges to backend configurations require reinitialization. This allows\nTerraform to set up the new configuration, copy existing state, etc. Please run\n\"terraform init\" with either the \"-reconfigure\" or \"-migrate-state\" flags to\nuse the current configuration.\n\nIf the change reason above is incorrect, please verify your configuration\nhasn't changed and try again. At this point, no changes to your existing\nconfiguration or state have been made.")).into()
        };
        match (&want, &saved) {
            (None, None) => {}
            (Some((k, _)), None) => return Err(need(&format!("Initial configuration of the requested backend {}", go_quote(k)))),
            (None, Some((k, _))) => return Err(need(&format!("Unsetting the previously set backend {}", go_quote(k)))),
            (Some((a, _)), Some((b, _))) if a != b => return Err(need(&format!("Backend type changed from {} to {}", go_quote(b), go_quote(a)))),
            (Some(w), Some(s)) => {
                if !self.unchanged(w, s) && normal(w) != normal(s) {
                    return Err(need("Backend configuration block has changed"));
                }
            }
        }
        Self::open_backend(saved.as_ref())
    }

    // ---- Variables ----

    /// Gathers input variables from every place they can come from.
    pub fn vars(&self, cfg: &Config, a: &Args) -> Result<(BTreeMap<Str, Value>, Diags), Diags> {
        self.var_values(&cfg.modules[0].vars, &a.flags)
    }

    /// Every value given from outside, whether or not anything declares it.
    pub fn raw_vars(&self) -> Result<RawVars, Diags> {
        let mut out = RawVars::new();
        for (k, v) in std::env::vars() {
            if let Some(n) = k.strip_prefix("TF_VAR_").filter(|n| !n.is_empty()) {
                out.insert(n.into(), Raw::Text(v, format!("<value for var.{n} from environment variable>")));
            }
        }
        out.extend(raw_files(Path::new(""))?);
        for (f, v) in &self.flags {
            if f == "var-file" {
                out.extend(var_file(Path::new(v))?.into_iter().map(|(k, v, _)| (k, Raw::Val(v))));
            } else if f == "var" {
                let (n, v) = assigned(v)?;
                out.insert(n.into(), Raw::Text(v.into(), format!("<value for var.{n}>")));
            }
        }
        Ok(out)
    }

    fn var_values(&self, decl: &BTreeMap<Str, config::Variable>, flags: &[(String, String)]) -> Result<(BTreeMap<Str, Value>, Diags), Diags> {
        let mut out: BTreeMap<Str, Value> = BTreeMap::new();
        let mut diags = Diags::new();
        let text = |name: &Str, s: &str, from: &str| typed_text(decl.get(name).map_or(&Type::Str, |v| v.reads_as()), s, from);
        for name in decl.keys() {
            if let Ok(v) = std::env::var(format!("TF_VAR_{name}")) {
                out.insert(name.clone(), text(name, &v, &format!("<value for var.{name} from environment variable>"))?);
                noted(name, Some(format!("set using the TF_VAR_{name} environment variable")));
            }
        }
        let mut undeclared = 0;
        let mut file = |p: &Path, out: &mut BTreeMap<Str, Value>| -> Result<(), Diags> {
            for (k, v, r) in var_file(p)? {
                if decl.contains_key(&k) {
                    noted(&k, None);
                    out.insert(k, v);
                    continue;
                }
                undeclared += 1;
                if undeclared <= 2 {
                    diags.push(Diag::warning("Value for undeclared variable", format!("The root module does not declare a variable named {} but a value was found in file {}. If you meant to use this value, add a \"variable\" block to the configuration.\n\nTo silence these warnings, use TF_VAR_... environment variables to provide certain \"global\" settings to all configurations in your organization. To reduce the verbosity of these warnings, use the -compact-warnings option.", go_quote(&k), go_quote(&p.display().to_string()))).at(r));
                }
            }
            Ok(())
        };
        for p in var_files(Path::new("")) {
            file(&p, &mut out)?;
        }
        for (f, v) in flags {
            if f == "var-file" {
                file(Path::new(v), &mut out)?;
            } else if f == "var" {
                let (n, v) = assigned(v)?;
                let n = Str::from(n);
                if !decl.contains_key(&n) {
                    return Err(Diag::error("Value for undeclared variable", format!("A variable named {} was assigned on the command line, but the root module does not declare a variable of that name. To use this value, add a \"variable\" block to the configuration.", go_quote(&n))).into());
                }
                let v = text(&n, v, &format!("<value for var.{n}>"))?;
                noted(&n, Some(format!("set using -var=\"{n}=...\"")));
                out.insert(n, v);
            }
        }
        if undeclared > 2 {
            diags.push(Diag::warning("Values for undeclared variables", format!("In addition to the other similar warnings shown, {} other variable(s) defined without being declared.", undeclared - 2)));
        }
        Ok((out, diags))
    }

    /// Every value given for a variable, declared or not, with its origin.
    /// Of several for the same one, only the strongest counts.
    pub fn given_vars(&self, decl: &BTreeMap<Str, config::Variable>) -> Result<Vec<Given>, Diags> {
        let mut out: BTreeMap<Str, Given> = BTreeMap::new();
        let text = |name: &Str, s: &str, from: &str| typed_text(decl.get(name).map_or(&Type::Str, |v| v.reads_as()), s, from);
        let mut put = |g: Given| {
            placed(&g.name, match g.from {
                Origin::Auto(_, r) | Origin::File(_, r) => Some(r),
                _ => None,
            });
            noted(&g.name, match g.from {
                Origin::Flag => Some(format!("set using -var=\"{}=...\"", g.name)),
                Origin::Env => Some(format!("set using the TF_VAR_{} environment variable", g.name)),
                _ => None,
            });
            out.insert(g.name.clone(), g)
        };
        for (k, v) in std::env::vars() {
            if let Some(n) = k.strip_prefix("TF_VAR_").filter(|n| !n.is_empty()).map(Str::from) {
                put(Given { value: text(&n, &v, &format!("<value for var.{n} from environment variable>"))?, name: n, from: Origin::Env });
            }
        }
        for p in var_files(Path::new("")) {
            for (name, value, r) in var_file(&p)? {
                put(Given { name, value, from: Origin::Auto(p.display().to_string(), r) });
            }
        }
        for (f, v) in &self.flags {
            if f == "var-file" {
                for (name, value, r) in var_file(Path::new(v))? {
                    put(Given { name, value, from: Origin::File(v.clone(), r) });
                }
            } else if f == "var" {
                let (n, v) = assigned(v)?;
                let n = Str::from(n);
                put(Given { value: text(&n, v, &format!("<value for var.{n}>"))?, name: n, from: Origin::Flag });
            }
        }
        Ok(out.into_values().collect())
    }

    /// Asks for required variables that nothing has set.
    pub fn prompt_vars(&self, cfg: &Config, vars: &mut BTreeMap<Str, Value>) {
        if !self.input {
            return;
        }
        for v in cfg.modules[0].vars.values().filter(|v| v.default.is_none()) {
            if vars.contains_key(&v.name) {
                continue;
            }
            if let Some(l) = self.ask(&format!("var.{}", v.name), &v.description) {
                let id = hcl::add_source(&format!("<value for var.{}>", v.name), &l);
                let parsed = if v.literal { None } else { hcl::parse_expr(id).ok().and_then(|e| crate::eval::eval(&e, &config::Static).ok()) };
                vars.insert(v.name.clone(), parsed.unwrap_or(Value::str(&l)));
            }
        }
    }

    /// Every variable without a default needs a value before a run begins.
    pub fn require_vars(&self, cfg: &Config, vars: &BTreeMap<Str, Value>) -> Result<(), Diags> {
        let missing: Diags = cfg.modules[0].vars.values().filter(|v| v.default.is_none() && !vars.contains_key(&v.name)).map(|v| {
            Diag::error("No value for required variable", format!("The root module input variable {} is not set, and has no default value. Use a -var or -var-file command line argument to provide a value for this variable.", go_quote(&v.name))).at(v.range)
        }).collect();
        if missing.is_empty() { Ok(()) } else { Err(missing) }
    }

    // ---- Providers ----

    /// Finds the installed package of every provider in use.
    pub fn plugins(&self, cfg: &Config, state: &State) -> Result<BTreeMap<ProviderAddr, PathBuf>, Diags> {
        self.locate_plugins(cfg, state, false)
    }

    /// Validation takes the lock file as it is and only asks for providers.
    pub fn locate_plugins(&self, cfg: &Config, state: &State, validating: bool) -> Result<BTreeMap<ProviderAddr, PathBuf>, Diags> {
        let wrong = crate::imports::providers(cfg);
        if !wrong.is_empty() {
            return Err(wrong);
        }
        let mut reqs = cfg.requirements();
        let mut held = Vec::new();
        for a in state_providers(state) {
            reqs.entry(a.clone()).or_insert_with(|| {
                held.push(a);
                Constraint::default()
            });
        }
        let dev = &crate::cliconf::get().overrides;
        let builtin: Vec<ProviderAddr> = reqs.keys().filter(|a| a.is_builtin()).cloned().collect();
        reqs.retain(|a, _| !a.is_builtin() && !crate::cliconf::get().provided(a));
        let locks = registry::read_locks(Path::new("."))?;
        if validating {
            let lack = |a: &ProviderAddr, c: &Constraint| locks.get(a).is_none_or(|l| !c.allows(&l.version));
            let mut gone: Diags = builtin.iter().filter(|a| &*a.name != "terraform").map(|a| Diag::error("Missing required provider", format!("This configuration requires built-in provider {a}, but that provider isn't available in this Terraform version."))).collect();
            gone.extend(reqs.iter().filter(|(a, c)| lack(a, c)).map(|(a, _)| Diag::error("Missing required provider", format!("This configuration requires provider {a}, but that provider isn't available. You may be able to install it automatically by running:\n  terraform init"))));
            if !gone.is_empty() {
                config::wrong_versions(cfg, &mut gone);
                return Err(gone);
            }
        }
        let mut bad = Vec::new();
        for (a, c) in &reqs {
            match locks.get(a) {
                None if held.contains(a) => {}
                None => bad.push(format!("  - provider {a}: required by this configuration but no version is selected")),
                Some(l) if !c.allows(&l.version) => bad.push(format!("  - provider {a}: locked version selection {} doesn't match the updated version constraints {}", l.version, go_quote(&c.to_string()))),
                _ => {}
            }
        }
        if !bad.is_empty() {
            let hint = if locks.is_empty() { "To make the initial dependency selections that will initialize the dependency lock file, run:\n  terraform init" } else { "To update the locked dependency selections to match a changed configuration, run:\n  terraform init -upgrade" };
            return Err(Diag::error("Inconsistent dependency lock file", format!("The following dependency selections recorded in the lock file are inconsistent with the current configuration:\n{}\n\n{hint}", bad.join("\n"))).into());
        }
        let gone: Diags = held.iter().filter(|a| reqs.contains_key(a) && !locks.contains_key(a)).map(|a| Diag::error("Missing required provider", format!("This state requires provider {a}, but that provider isn't available. You may be able to install it automatically by running:\n  terraform init"))).collect();
        if !gone.is_empty() {
            return Err(gone);
        }
        let root = self.data.join("providers");
        let mut checked = Verified::read(&root);
        let mut out = BTreeMap::new();
        for (a, d) in dev {
            if let Err(e) = std::fs::metadata(d) {
                return Err(Diag::error("Failed to load plugin schemas", format!("Error while loading schemas for plugin components: Failed to obtain provider schema: Could not load the schema for provider {a}: failed to instantiate provider \"{a}\" to obtain schema: could not read package directory: open {}: {}..", d.display(), registry::plain(&e))).into());
            }
            let exe = if d.is_file() { Some(d.clone()) } else { registry::executable(d, a) };
            out.insert(a.clone(), exe.ok_or_else(|| Diag::error("Invalid provider development override", format!("The directory {} given for provider {a} contains no provider executable.", d.display())))?);
        }
        for a in reqs.keys() {
            let l = &locks[a];
            let dir = registry::package_dir(&root, a, &l.version);
            let Some(exe) = registry::executable(&dir, a) else {
                bad.push(format!("  - {a}: there is no package for {a} {} cached in {}", l.version, root.display()));
                continue;
            };
            if l.hashes.iter().any(|h| h.starts_with("h1:")) && !checked.matches(&dir, &exe, &l.hashes) {
                bad.push(format!("  - {a}: the cached package for {a} {} (in {}) does not match any of the checksums recorded in the dependency lock file", l.version, root.display()));
                continue;
            }
            out.insert(a.clone(), exe);
        }
        checked.save();
        if !bad.is_empty() {
            return Err(Diag::error("Required plugins are not installed", format!("The installed provider plugins are not consistent with the packages selected in the dependency lock file:\n{}\n\nTerraform uses external plugins to integrate with a variety of different infrastructure services. To download the plugins required for this configuration, run:\n  terraform init", bad.join("\n"))).into());
        }
        // Said only once everything the configuration needs is there.
        let mut old = Diags::new();
        config::wrong_versions(cfg, &mut old);
        if old.iter().any(|d| d.error) {
            return Err(old);
        }
        Ok(out)
    }
}

pub fn state_providers(s: &State) -> Vec<ProviderAddr> {
    let mut v: Vec<ProviderAddr> = s.resources.values().filter_map(|i| {
        let t = &i.provider[i.provider.find("provider[\"")? + 10..];
        ProviderAddr::parse(t.split_once("\"]")?.0).ok()
    }).collect();
    v.sort();
    v.dedup();
    v
}

/// Remembers which packages were already checked against the lock file, as
/// hashing hundreds of megabytes on every command is slow. An entry is only
/// trusted while the executable's size and modification time are unchanged.
struct Verified {
    path: PathBuf,
    seen: BTreeMap<String, String>,
    dirty: bool,
}

impl Verified {
    fn read(root: &Path) -> Verified {
        let path = root.join("verified.json");
        let j = std::fs::read_to_string(&path).ok().and_then(|t| Json::parse(&t).ok());
        let seen = j.iter().flat_map(|j| j.as_obj()).filter_map(|(k, v)| Some((k.clone(), v.as_str()?.to_string()))).collect();
        Verified { path, seen, dirty: false }
    }

    fn matches(&mut self, dir: &Path, exe: &Path, hashes: &std::collections::BTreeSet<String>) -> bool {
        let Ok(m) = std::fs::metadata(exe) else { return false };
        let t = m.modified().ok().and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok()).map_or(0, |d| d.as_nanos());
        let (k, stamp) = (dir.display().to_string(), format!("{} {t}", m.len()));
        if self.seen.get(&k).and_then(|v| v.split_once('|')).is_some_and(|(s, h)| s == stamp && hashes.contains(h)) {
            return true;
        }
        let Ok(h) = registry::hash_dir(dir) else { return false };
        let ok = hashes.contains(&h);
        if ok {
            self.seen.insert(k, format!("{stamp}|{h}"));
            self.dirty = true;
        }
        ok
    }

    fn save(&self) {
        if self.dirty {
            let j = Json::Obj(self.seen.iter().map(|(k, v)| (k.clone(), Json::str(v))).collect());
            // Only an optimization: failing to save it costs time, not safety.
            let _ = registry::write_atomic(&self.path, j.compact().as_bytes());
        }
    }
}

/// A value from outside before anything is known about its type.
/// What is wrong with the type of a backend, if it is not one of ours.
pub fn unsupported_backend(b: &hcl::Block) -> Option<Diag> {
    let (kind, r) = b.labels.first()?;
    if crate::backend::KINDS.contains(&&**kind) {
        return None;
    }
        let why: String = match &**kind {
            "azure" => "The \"azure\" backend name has been removed, please use \"azurerm\".".into(),
            "artifactory" | "etcd" | "etcdv3" | "manta" | "swift" => format!("The {} backend is not supported in Terraform v1.3 or later.", go_quote(kind)),
            _ => format!("There is no backend type named {}.", go_quote(kind)),
        };
    Some(Diag::error("Unsupported backend type", why).at(*r))
}

pub struct Given {
    pub name: Str,
    pub value: Value,
    pub from: Origin,
}

/// Where the value of a variable came from.
pub enum Origin {
    Env,
    Auto(String, hcl::Range),
    File(String, hcl::Range),
    Flag,
}

/// Variables whose values did not come from a file, and how they were given.
static GIVEN: std::sync::Mutex<BTreeMap<Str, String>> = std::sync::Mutex::new(BTreeMap::new());

pub fn given_by(name: &str) -> Option<String> {
    crate::core::lock(&GIVEN).get(name).cloned()
}

fn noted(name: &Str, how: Option<String>) {
    let mut all = crate::core::lock(&GIVEN);
    match how {
        Some(h) => all.insert(name.clone(), h),
        None => all.remove(name),
    };
}

/// Where values of root variables were written, for those written in a file.
static PLACED: std::sync::Mutex<BTreeMap<Str, hcl::Range>> = std::sync::Mutex::new(BTreeMap::new());

pub fn placed_at(name: &str) -> Option<hcl::Range> {
    crate::core::lock(&PLACED).get(name).copied()
}

pub fn placed(name: &Str, at: Option<hcl::Range>) {
    let mut all = crate::core::lock(&PLACED);
    match at {
        Some(r) => all.insert(name.clone(), r),
        None => all.remove(name),
    };
}

pub fn undeclared(name: &str, file: &str, r: hcl::Range) -> Diag {
    Diag::warning("Value for undeclared variable", format!("The root module does not declare a variable named {} but a value was found in file {}. If you meant to use this value, add a \"variable\" block to the configuration.\n\nTo silence these warnings, use TF_VAR_... environment variables to provide certain \"global\" settings to all configurations in your organization. To reduce the verbosity of these warnings, use the -compact-warnings option.", go_quote(name), go_quote(file))).at(r)
}

pub fn more_undeclared(n: usize) -> Diag {
    Diag::warning("Values for undeclared variables", format!("In addition to the other similar warnings shown, {n} other variable(s) defined without being declared."))
}

#[derive(Clone, Debug)]
pub enum Raw {
    /// Text and where it came from.
    Text(String, String),
    Val(Value),
}

pub type RawVars = BTreeMap<Str, Raw>;

impl Raw {
    pub fn value(&self, ty: Option<&Type>) -> Result<Value, Diags> {
        match self {
            Raw::Val(v) => Ok(v.clone()),
            Raw::Text(s, from) => match ty {
                Some(ty) => typed_text(ty, s, from),
                None => Ok(guessed(s, from)),
            },
        }
    }
}

/// The values that a set of variables has, by their declared types.
pub fn declared(raw: &RawVars, decl: &BTreeMap<Str, config::Variable>) -> Result<BTreeMap<Str, Value>, Diags> {
    decl.values().filter_map(|v| Some((v, raw.get(&v.name)?))).map(|(v, r)| Ok((v.name.clone(), r.value(Some(v.reads_as()))?))).collect()
}

/// The two halves of `-var name=value`.
fn assigned(raw: &str) -> Result<(&str, &str), Diags> {
    let (n, v) = raw.split_once('=').ok_or_else(|| bad_var(raw))?;
    if let Some(short) = n.strip_suffix(' ') {
        let v = v.strip_prefix(' ').unwrap_or(v);
        return Err(usage(Diag::error("Invalid -var option", format!("Variable name {} is invalid due to trailing space. Did you mean -var=\"{short}={v}\"?", go_quote(n)))));
    }
    Ok((n, v))
}

fn bad_var(v: &str) -> Diags {
    usage(Diag::error("Invalid -var option", format!("The given -var option {} is not correctly specified. Must be a variable name and value separated by an equals sign, like -var=\"key=value\".", go_quote(v))))
}

/// Reads text given for a variable the way its type asks for.
fn typed_text(ty: &Type, s: &str, from: &str) -> Result<Value, Diags> {
    if ty.is_primitive() {
        return Ok(Value::str(s));
    }
    let id = hcl::add_source(from, s);
    // What was typed for a variable is not quoted back in errors.
    if let Some(src) = hcl::source(id) {
        src.hidden.store(true, std::sync::atomic::Ordering::Relaxed);
    }
    crate::eval::eval(&hcl::parse_expr(id)?, &config::Static).map_err(Into::into)
}

/// For a variable nobody declared: anything that reads as a literal collection
/// is one and all else is text.
fn guessed(s: &str, from: &str) -> Value {
    let id = hcl::add_source(from, s);
    let v = hcl::parse_expr(id).ok().and_then(|e| crate::eval::eval(&e, &config::Static).ok());
    v.filter(|v| !v.ty.is_primitive()).unwrap_or(Value::str(s))
}

/// Variable files that a directory's name for them makes load by themselves.
fn var_files(dir: &Path) -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = ["terraform.tfvars", "terraform.tfvars.json"].iter().map(|n| dir.join(n)).filter(|p| p.is_file()).collect();
    let here = if dir.as_os_str().is_empty() { Path::new(".") } else { dir };
    // Asked for by name, since the original program loads no such file.
    if std::env::var("TF_WORKSPACE_VARS").is_ok_and(|v| !v.is_empty() && v != "0") {
        let workspace = std::env::var("TF_WORKSPACE").ok().filter(|w| !w.is_empty()).or_else(|| {
            let data = std::env::var("TF_DATA_DIR").ok().filter(|d| !d.is_empty()).unwrap_or(".terraform".into());
            std::fs::read_to_string(Path::new(&data).join("environment")).ok().map(|w| w.trim().to_string())
        }).filter(|w| !w.is_empty()).unwrap_or("default".into());
        out.extend([format!("{workspace}.tfvars"), format!("{workspace}.tfvars.json")].iter().map(|n| dir.join(n)).filter(|p| p.is_file()));
    }
    let mut auto: Vec<String> = std::fs::read_dir(here).into_iter().flatten().flatten().map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| n.ends_with(".auto.tfvars") || n.ends_with(".auto.tfvars.json")).collect();
    auto.sort();
    out.extend(auto.iter().map(|n| dir.join(n)));
    out
}

pub fn raw_files(dir: &Path) -> Result<RawVars, Diags> {
    let mut out = RawVars::new();
    for p in var_files(dir) {
        out.extend(var_file(&p)?.into_iter().map(|(k, v, _)| (k, Raw::Val(v))));
    }
    Ok(out)
}

pub fn var_file(p: &Path) -> Result<Vec<(Str, Value, hcl::Range)>, Diags> {
    let name = p.display().to_string();
    let text = std::fs::read_to_string(p).map_err(|e| usage(Diag::error("Failed to read variables file", if p.exists() { format!("Error while reading {name}: open {name}: {}.", registry::plain(&e)) } else { format!("Given variables file {name} does not exist.") })))?;
    let id = hcl::add_source(&name, &text);
    if name.ends_with(".json") {
        let j = Json::parse(&text).map_err(|e| Diag::error("Invalid JSON", format!("{name}: {e}")))?;
        let r = hcl::Range { file: id, start: 0, end: 0 };
        return Ok(j.as_obj().iter().map(|(k, v)| (k.as_str().into(), Value::from_plain_json(v), r)).collect());
    }
    let b = hcl::parse_body(id)?;
    let declared: Diags = b.blocks.iter().filter(|x| &*x.ty == "variable" && x.labels.len() == 1).map(|x| {
        let n = &x.labels[0].0;
        Diag::error("Variable declaration in .tfvars file", format!("A .tfvars file is used to assign values to variables that have already been declared in .tf files, not to declare new variables. To declare variable {}, place this block in one of your .tf files, such as variables.tf.\n\nTo set a value for this variable in {name}, use the definition syntax instead:\n    {n} = <value>", go_quote(n))).at(x.ty_r)
    }).collect();
    if !declared.is_empty() {
        return Err(usage(declared));
    }
    let blocks: Diags = b.blocks.iter().map(|x| Diag::error(format!("Unexpected {} block", go_quote(&x.ty)), "Blocks are not allowed here.").at(x.ty_r)).collect();
    if !blocks.is_empty() {
        return Err(usage(blocks));
    }
    b.attrs.iter().map(|a| Ok((a.name.clone(), crate::eval::eval(&a.expr, &config::Static)?, a.name_r))).collect()
}

// ---- State ----

/// Exclusive access to one workspace's state.
pub struct Access(Mutex<Held>);

enum Held {
    File(Store),
    Remote { backend: Backend, ws: String, base: State, lock: Option<String>, last: Option<std::time::Instant>, pending: Option<State> },
}

pub struct Locking<'a> {
    pub on: bool,
    pub wait: Duration,
    pub op: &'a str,
}

/// What is wrong with the contents of a state file, one by one.
fn unusable(e: &str) -> Option<Diags> {
    let list = match e.split_once(" problems:\n\n- ") {
        Some((_, l)) => l.split("\n- ").collect(),
        None => vec![e],
    };
    list.into_iter().map(|p| {
        let (s, d) = p.split_once(": ").filter(|(s, _)| crate::statefile::is_problem(s))?;
        let mut diag = Diag::error(s, d);
        // Addresses are read as source text, of which there is none to show.
        if matches!(s, "Invalid module instance address" | "Invalid address" | "Index value required") {
            diag.range = Some(crate::hcl::Range { file: crate::hcl::add_source("", ""), start: 0, end: 0 });
        }
        Some(diag)
    }).collect()
}

impl Access {
    pub fn open(b: Backend, ws: &str, path: Option<&str>, backup: Option<&str>, l: Locking) -> Result<Access, Diags> {
        let fail = |e: String| -> Diags {
            let bad = unusable(&e);
            if let (false, Some(d)) = (l.on, bad.clone()) {
                return d;
            }
            let s = if e.contains("Lock Info") || e.contains("locked") || bad.is_some() { "Error acquiring the state lock" } else { "Error loading state" };
            let tail = if s.contains("lock") { "\n\nTerraform acquires a state lock to protect the state from being written\nby multiple users at the same time. Please resolve the issue above and try\nagain. For most commands, you can disable locking with the \"-lock=false\"\nflag, but this is not recommended." } else { "" };
            Diag::error(s, if tail.is_empty() { e } else { format!("Error message: {e}{tail}") }).into()
        };
        if let Some(p) = path.map(PathBuf::from).or(b.file(ws)) {
            let default = || {
                let n = p.file_name().unwrap_or_default().to_string_lossy();
                Some(p.with_file_name(format!("{n}.backup")))
            };
            let backup = match backup {
                Some("-") => None,
                Some(b) => Some(PathBuf::from(b)),
                None => default(),
            };
            let s = Store::open(&p, backup, l.on.then_some((l.op, l.wait))).map_err(fail)?;
            return Ok(Access(Mutex::new(Held::File(s))));
        }
        let Backend::Remote(r) = &b else { return Err(fail("the backend has no storage for this workspace".into())) };
        if ws != "default" && r.list().map_err(fail)?.is_none() {
            return Err(fail("workspaces not supported".into()));
        }
        let mut lock = None;
        if l.on {
            let info = LockInfo::new(l.op).map_err(fail)?;
            let start = std::time::Instant::now();
            let mut pause = Duration::from_secs(1);
            lock = loop {
                match r.lock(ws, &info) {
                    Ok(l) => break l,
                    // Only a held lock is worth waiting for.
                    Err(e) if start.elapsed() >= l.wait || !(e.contains("Lock Info") || e.contains("locked")) => return Err(fail(e)),
                    Err(_) => std::thread::sleep(pause.min(l.wait.saturating_sub(start.elapsed()))),
                }
                pause = (pause * 2).min(Duration::from_secs(16));
            };
        }
        let got = b.read(ws);
        let mut held = Held::Remote { backend: b, ws: ws.into(), base: State::default(), lock, last: None, pending: None };
        // A snapshot that cannot be read is reported as such, not as a lock.
        let st = got.map_err(|e| { held.release(); unusable(&e).unwrap_or_else(|| fail(e)) })?;
        if let Held::Remote { base, .. } = &mut held {
            *base = st.unwrap_or_default();
        }
        Ok(Access(Mutex::new(held)))
    }

    /// Whether the state lives in HCP Terraform or Terraform Enterprise.
    /// Whether the state is a file on this machine.
    pub fn local(&self) -> bool {
        matches!(&*crate::core::lock(&self.0), Held::File(_))
    }

    pub fn hosted(&self) -> bool {
        matches!(&*crate::core::lock(&self.0), Held::Remote { backend: Backend::Remote(r), .. } if r.cloud().is_some())
    }

    pub fn state(&self) -> State {
        match &*crate::core::lock(&self.0) {
            Held::File(s) => s.base.clone(),
            Held::Remote { base, .. } => base.clone(),
        }
    }

    /// Installs a snapshot from elsewhere. A local file keeps its lineage and
    /// serial; a remote backend numbers it as a successor of what it held, and
    /// starts afresh when it held nothing.
    pub fn replace(&self, s: &State) -> Result<(), String> {
        self.install(s, 1)
    }

    /// Takes over the snapshot of another backend, keeping its numbering.
    pub fn adopt(&self, s: &State) -> Result<(), String> {
        self.install(s, 0)
    }

    fn install(&self, s: &State, extra: i64) -> Result<(), String> {
        {
            let mut h = crate::core::lock(&self.0);
            match &mut *h {
                Held::File(f) => {
                    f.fresh = false;
                    // A push that changes the content counts as one more write.
                    let changed = !f.base.same_content(s);
                    f.base.lineage = s.lineage.clone();
                    f.base.serial = if changed { s.serial - 1 + extra } else { s.serial - 1 };
                    // Force the write even if only the numbering differs.
                    f.base.outputs.insert("\u{0}".into(), Value::bool(true));
                }
                Held::Remote { base, .. } => {
                    if base.lineage.is_empty() {
                        *base = State::default();
                    } else if base.lineage == s.lineage && base.serial == s.serial && base.same_content(s) {
                        return Ok(());
                    } else {
                        base.lineage = s.lineage.clone();
                        base.serial = s.serial;
                        base.outputs.insert("\u{0}".into(), Value::bool(true));
                    }
                }
            }
        }
        self.write(s)
    }

    pub fn write(&self, s: &State) -> Result<(), String> {
        let mut h = crate::core::lock(&self.0);
        match &mut *h {
            Held::File(f) => f.write(s),
            Held::Remote { pending, .. } => {
                *pending = Some(s.clone());
                h.flush()
            }
        }
    }
}

/// Set when a lock could not be released, which fails the command.
pub static UNRELEASED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

impl Held {
    fn flush(&mut self) -> Result<(), String> {
        let Held::Remote { backend: Backend::Remote(r), ws, base, lock, last, pending } = self else { return Ok(()) };
        let Some(mut s) = pending.take() else { return Ok(()) };
        if s.same_content(base) && !base.lineage.is_empty() {
            return Ok(());
        }
        s.lineage = if base.lineage.is_empty() { crate::funcs::uuid4()? } else { base.lineage.clone() };
        s.serial = base.serial + 1;
        if let Err(e) = r.put(ws, crate::state::encode(&s)?.as_bytes(), lock.as_deref()) {
            if r.keeps_lock_on_failure() {
                lock.take();
            }
            // Never lose track of real infrastructure over a network error.
            let p = Path::new("errored.tfstate");
            let kept = crate::state::encode(&s).and_then(|t| registry::write_atomic(p, t.as_bytes()).map_err(|e| e.to_string()));
            return Err(format!("{e}{}", if kept.is_ok() { "\n\nThe state was written to \"errored.tfstate\" instead. Once the problem is resolved, run:\n  terraform state push errored.tfstate" } else { "" }));
        }
        *last = Some(std::time::Instant::now());
        *base = s;
        Ok(())
    }

    fn release(&mut self) {
        if let Held::Remote { backend: Backend::Remote(r), ws, lock, .. } = self {
            if let Some(l) = lock.take() {
                if let Err(e) = r.unlock(ws, &l) {
                    UNRELEASED.store(true, std::sync::atomic::Ordering::Relaxed);
                    let detail = format!("Error message: {e}\n\nTerraform acquires a lock when accessing your state to prevent others\nrunning Terraform to potentially modify the state at the same time. An\nerror occurred while releasing this lock. This could mean that the lock\ndid or did not release properly. If the lock didn't release properly,\nTerraform may not be able to run future commands since it'll appear as if\nthe lock is held.\n\nIn this scenario, please call the \"force-unlock\" command to unlock the\nstate manually. This is a very dangerous operation since if it is done\nerroneously it could result in two people modifying state at the same time.\nOnly call this command if you're certain that the unlock above failed and\nthat no one else is holding a lock.");
                    eprint!("{}", crate::diag::render(&crate::diag::Diag::error("Error releasing the state lock", detail), false, 78));
                }
            }
        }
    }
}

impl Drop for Held {
    fn drop(&mut self) {
        self.release();
    }
}

impl crate::apply::Persist for Access {
    fn save(&self, s: &State, done: i64) -> Result<(), String> {
        let mut h = crate::core::lock(&self.0);
        match &mut *h {
            Held::File(f) => f.publish(s, done),
            Held::Remote { last, pending, .. } => {
                // Remote writes are slow, so intermediate ones are spaced out.
                static EVERY: std::sync::OnceLock<Duration> = std::sync::OnceLock::new();
                let every = EVERY.get_or_init(|| Duration::from_secs(std::env::var("TF_STATE_PERSIST_INTERVAL").ok().and_then(|v| v.parse().ok()).unwrap_or(0).max(20)));
                // The first update only starts the clock.
                let due = last.get_or_insert_with(std::time::Instant::now).elapsed() >= *every;
                *pending = Some(s.clone());
                if due { h.flush() } else { Ok(()) }
            }
        }
    }
}

/// How commands that load the schemas before doing anything else with a state
/// report a provider the state needs and nobody installed.
pub fn without_schemas(d: Diags) -> Diags {
    let needed = d.first().and_then(|d| d.detail.strip_prefix("This state requires provider ")).and_then(|t| t.split_once(", ")).map(|t| t.0.to_string());
    let Some(a) = needed else { return d };
    let name = crate::value::go_quote(&a);
    Diag::error("Failed to load plugin schemas", format!("Error while loading schemas for plugin components: Failed to obtain provider schema: Could not load the schema for provider {a}: failed to instantiate provider {name} to obtain schema: unavailable provider {name}..")).into()
}
