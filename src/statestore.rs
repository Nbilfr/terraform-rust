//! State kept by a provider plugin: the `state_store` block of experimental builds.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::backend::{Backend, LockInfo, Remote, Res};
use crate::config::Config;
use crate::core::Core;
use crate::diag::{Diag, Diags};
use crate::hcl::Range;
use crate::json::Json;
use crate::provider::{diags, PDiag, Provider};
use crate::registry::{self, Locks, ProviderAddr};
use crate::schema::Block;
use crate::session::{Args, Session};
use crate::state::State;
use crate::value::{go_quote, Str, Value};
use crate::version::{Constraint, Version};
use crate::wire::{field, Fields, Msg};

/// The chunk size suggested to providers, and the largest they may choose.
const DEFAULT_CHUNK: i64 = 8 << 20;
const MAX_CHUNK: i64 = 128 << 20;

/// The number of the state store schemas in the schema response.
const SCHEMAS: u32 = 10;

#[derive(Clone)]
pub struct Store {
    provider: Arc<Provider>,
    kind: String,
    chunk: usize,
    pub schema: Arc<Block>,
}

/// One line for each problem the provider reported.
fn first_error(found: Vec<PDiag>) -> Res<Vec<Diag>> {
    let (errors, warnings): (Vec<Diag>, Vec<Diag>) = found.into_iter().map(|d| d.diag).partition(|d| d.error);
    match errors.first() {
        Some(d) if d.detail.is_empty() => Err(d.summary.clone()),
        Some(d) => Err(format!("{}: {}", d.summary, d.detail)),
        None => Ok(warnings),
    }
}

/// The state store types a provider offers.
pub fn types(schema_response: &[u8]) -> Vec<String> {
    let mut out: Vec<String> = Fields(schema_response).filter(|(n, _)| *n == SCHEMAS).filter_map(|(_, e)| Some(field(e.bytes(), 1)?.str().to_string())).collect();
    out.sort();
    out
}

impl Store {
    /// Validates and configures a store of an already configured provider.
    /// `config` is the value of the `state_store` block.
    pub fn open(provider: Arc<Provider>, kind: &str, schema: Arc<Block>, config: &Value) -> Result<(Store, Vec<Diag>), Diags> {
        let ty = schema.ty();
        let fail = |found: Vec<PDiag>| -> Diags { found.into_iter().map(|d| d.diag).collect() };
        let checked = provider.check("ValidateStateStoreConfig", Msg::new().str(1, kind).value(2, config, &ty), 1);
        if checked.iter().any(|d| d.diag.error) {
            return Err(fail(checked));
        }
        let caps = Msg::new().int(1, DEFAULT_CHUNK);
        let resp = provider.call("ConfigureStateStore", &Msg::new().str(1, kind).value(2, config, &ty).msg(3, &caps.0).0).map_err(|m| Diags::from(Diag::error(m, "")))?;
        let configured = diags(&resp, 1);
        if configured.iter().any(|d| d.diag.error) {
            return Err(fail(configured));
        }
        let chunk = field(&resp, 2).and_then(|c| field(c.bytes(), 1)).map_or(0, |f| f.int());
        if chunk <= 0 || chunk > MAX_CHUNK {
            return Err(Diag::error(format!("Failed to negotiate acceptable chunk size. Expected size > 0 and <= {MAX_CHUNK} bytes, provider wants {chunk} bytes"), "").into());
        }
        let warnings = checked.into_iter().chain(configured).map(|d| d.diag).collect();
        Ok((Store { provider, kind: kind.into(), chunk: chunk as usize, schema }, warnings))
    }

    fn call(&self, method: &str, msg: Msg) -> Res<Vec<u8>> {
        self.provider.call(method, &msg.0)
    }

    fn named(&self, ws: &str) -> Msg {
        Msg::new().str(1, &self.kind).str(2, ws)
    }
}

impl Remote for Store {
    fn get(&self, ws: &str) -> Res<Option<Vec<u8>>> {
        let (mut data, mut total, mut problem) = (Vec::new(), 0i64, None);
        self.provider.stream("ReadStateBytes", &self.named(ws).0, &mut |chunk| {
            if let Err(e) = first_error(diags(chunk, 4)) {
                problem = Some(e);
                return false;
            }
            if total == 0 {
                total = field(chunk, 2).map_or(0, |f| f.int());
            }
            data.extend_from_slice(field(chunk, 1).map_or(&[], |f| f.bytes()));
            true
        })?;
        if let Some(e) = problem {
            return Err(e);
        }
        if data.len() as i64 != total {
            return Err(format!("expected state file of total {total} bytes, received {} bytes", data.len()));
        }
        Ok(Some(data).filter(|d| !d.is_empty()))
    }

    fn put(&self, ws: &str, data: &[u8], _lock: Option<&str>) -> Res<()> {
        if data.is_empty() {
            return Err("Unable to write empty state: An attempt to write an empty state to the state store was prevented. This is a bug in Terraform, please report it.".into());
        }
        let mut chunks = Vec::new();
        for (i, part) in data.chunks(self.chunk).enumerate() {
            let start = (i * self.chunk) as i64;
            let range = Msg::new().int(1, start).int(2, start + part.len() as i64 - 1);
            let mut m = Msg::new();
            // Only the first chunk says what is being written.
            if i == 0 {
                m = m.msg(1, &self.named(ws).0);
            }
            chunks.push(m.bytes(2, part).int(3, data.len() as i64).msg(4, &range.0).0);
        }
        let resp = self.provider.upload("WriteStateBytes", &chunks)?;
        first_error(diags(&resp, 1)).map(drop)
    }

    fn lock(&self, ws: &str, info: &LockInfo) -> Res<Option<String>> {
        let resp = self.call("LockState", self.named(ws).str(3, &info.op))?;
        first_error(diags(&resp, 2))?;
        Ok(Some(field(&resp, 1).map_or(String::new(), |f| f.str().to_string())))
    }

    fn unlock(&self, ws: &str, token: &str) -> Res<()> {
        let resp = self.call("UnlockState", self.named(ws).str(3, token))?;
        first_error(diags(&resp, 1)).map(drop)
    }

    fn list(&self) -> Res<Option<Vec<String>>> {
        let resp = self.call("GetStates", Msg::new().str(1, &self.kind))?;
        first_error(diags(&resp, 2))?;
        Ok(Some(Fields(&resp).filter(|(n, _)| *n == 1).map(|(_, f)| f.str().to_string()).collect()))
    }

    fn delete(&self, ws: &str) -> Res<()> {
        let resp = self.call("DeleteState", self.named(ws))?;
        first_error(diags(&resp, 1)).map(drop)
    }
}

// ---- Choosing and initializing the store ----

const UNLOCKED_REASON: &str = "A \"state store\" is an interface that Terraform uses to store state.\nChanges to state store configurations require reinitialization, and a\ndecision whether to migrate any existing state or not.\n\nIf you want to migrate existing state using the current configuration,\nplease run \"terraform state migrate\".\n\nIf you don't want to migrate existing state and just reconfigure how state is\nstored using the current configuration, please run \"terraform init -reconfigure\".\n\nIf the change reason above is incorrect, please verify your configuration\nhasn't changed and try again. At this point, no changes to your existing\nconfiguration or state have been made.";

/// A change to the state store that `init` or `state migrate` must deal with.
pub fn reinit(reason: String, migration: bool, at: Option<Range>) -> Diags {
    let how = if migration { "\"terraform state migrate\" or \"terraform init -reconfigure\"" } else { "\"terraform init\"" };
    let d = Diag::error(format!("State store initialization required, please run {how}"), format!("Reason: {reason}\n\n{UNLOCKED_REASON}"));
    at.map_or(d.clone(), |r| d.at(r)).into()
}

/// The `state_store` block of a configuration.
pub struct Wanted<'a> {
    pub kind: String,
    pub local: String,
    pub addr: ProviderAddr,
    block: &'a crate::hcl::Block,
    provider: &'a crate::hcl::Block,
}

impl Wanted<'_> {
    pub fn range(&self) -> Range {
        self.block.header()
    }
}

/// How Terraform comes by the provider of a store.
pub fn supply_mode(addr: &ProviderAddr) -> &'static str {
    let conf = crate::cliconf::get();
    if addr.is_builtin() {
        "built_in"
    } else if conf.overrides.contains_key(addr) {
        "dev_override"
    } else if conf.running.contains_key(addr) {
        "reattached"
    } else {
        "managed_by_terraform"
    }
}

// ---- `state migrate` ----

/// What the `*.tfmigrate.hcl` files say to move away from.
#[derive(Default)]
struct Origin {
    /// The provider named by `state_store_provider`, with its version.
    provider: Option<(String, ProviderAddr, Constraint)>,
    backend: Option<crate::hcl::Block>,
    store: Option<crate::hcl::Block>,
}

fn origin(dir: &Path) -> Result<Option<Origin>, Diags> {
    let mut names: Vec<PathBuf> = std::fs::read_dir(dir).into_iter().flatten().flatten().map(|e| e.path()).filter(|p| p.file_name().is_some_and(|n| n.to_string_lossy().ends_with(".tfmigrate.hcl"))).collect();
    names.sort();
    if names.is_empty() {
        return Ok(None);
    }
    let (mut out, mut bad) = (Origin::default(), Diags::new());
    let mut from = None;
    for path in names {
        let name = path.file_name().map_or_else(String::new, |n| n.to_string_lossy().into_owned());
        let text = std::fs::read_to_string(&path).map_err(|e| Diags::from(Diag::error("Failed to read file", format!("The file {} could not be read: {}.", go_quote(&name), registry::plain(&e)))))?;
        let body = crate::hcl::parse_body(crate::hcl::add_source(&name, &text))?;
        for b in &body.blocks {
            let mut err = |summary: &str, detail: String, at: Range| bad.push(Diag::error(summary, detail).at(at));
            match &*b.ty {
                "state_store_provider" if out.provider.is_some() => err("Duplicate \"state_store_provider\" configuration block", "Only one \"state_store_provider\" block is allowed in a directory's .tfmigrate.hcl files.".into(), b.header()),
                "state_store_provider" => match described(b) {
                    Ok(p) => out.provider = Some(p),
                    Err(d) => bad.extend(d),
                },
                "from" if from.is_some() => err("Duplicate \"from\" configuration block", "Only one \"from\" block is allowed in a directory's .tfmigrate.hcl files.".into(), b.header()),
                "from" => {
                    from = Some(b.header());
                    for x in &b.body.blocks {
                        let slot = match &*x.ty {
                            "state_store" => &mut out.store,
                            "backend" => &mut out.backend,
                            other => {
                                err("Invalid block type", format!("This block type is not valid to be nested inside 'from' blocks within a state migration file: {other}"), x.header());
                                continue;
                            }
                        };
                        if &*x.ty == "state_store" && !x.body.blocks.iter().any(|p| &*p.ty == "provider") {
                            err("Missing provider block", "A 'provider' block is required in 'state_store' blocks".into(), x.body.open);
                        } else if x.labels.len() != 1 {
                            err(&format!("Missing type for {}", x.ty), format!("All {} blocks must have 1 labels (type).", x.ty), x.header());
                        } else if slot.is_some() {
                            err(&format!("Duplicate \"{}\" configuration block", x.ty), format!("Only one \"{}\" block, nested in a \"from\" block, is allowed in a directory's .tfmigrate.hcl files.", x.ty), x.header());
                        } else {
                            *slot = Some(x.clone());
                        }
                    }
                }
                other => err("Unsupported block type", format!("Blocks of type {} are not expected here.", go_quote(other)), b.ty_r),
            }
        }
    }
    if out.backend.is_some() && out.store.is_some() {
        let d = Diag::error("Invalid combination of \"backend\" and \"state_store\"", "The \"backend\" and \"state_store\" blocks are mutually-exclusive inside a \"from\" block. Only one should be used in a directory's .tfmigrate.hcl files.");
        bad.push(from.map_or(d.clone(), |r| d.at(r)));
    }
    if out.backend.is_some() && out.provider.is_some() {
        bad.push(Diag::error("Invalid combination of \"backend\" and \"state_store_provider\"", "The \"state_store_provider\" block can only be used in combination with a \"state_store\" block. Either remove the unused \"state_store_provider\" block, or update your \"from\" block to contain a \"state_store\" block instead."));
    }
    if bad.is_empty() { Ok(Some(out)) } else { Err(bad) }
}

/// The one provider a `state_store_provider` block describes.
fn described(b: &crate::hcl::Block) -> Result<(String, ProviderAddr, Constraint), Diags> {
    let fail = |summary: &str, detail: String, at: Range| -> Diags { Diag::error(summary, detail).at(at).into() };
    let [a] = b.body.attrs.as_slice() else {
        return Err(fail("Unexpected number of providers described in \"state_store_provider\" configuration block.", format!("The \"state_store_provider\" block is only expected to include a single provider, but {} were found.", b.body.attrs.len()), b.header()));
    };
    let crate::hcl::Ek::Object(items) = &a.expr.k else {
        return Err(fail("Invalid \"state_store_provider\" object", "The provider described inside state_store_provider must be an object".into(), a.expr.r));
    };
    let (mut addr, mut constraint) = (None, Constraint::default());
    for (k, v) in items {
        let key = match &k.k {
            crate::hcl::Ek::Lit(l) => l.as_str().map(Str::from),
            _ => crate::refs::word(k),
        };
        let value = crate::eval::eval(v, &crate::config::Static)?;
        match key.as_deref() {
            Some("version") => {
                let text = value.as_str().unwrap_or_default().to_string();
                let bad = || fail("Invalid provider version in \"state_store_provider\" configuration block", format!("Version must be a string, specifying a single version, but got: {text}. Please ensure the version string is valid and specifies a single version in format \"1.0.0\""), v.r);
                if Version::parse(&text).is_none() {
                    return Err(bad());
                }
                constraint = Constraint::parse(&text).map_err(|_| bad())?;
            }
            Some("source") => {
                let Some(text) = value.as_str() else {
                    return Err(fail("Invalid source in \"state_store_provider\" configuration block", "Source must be specified as a string.".into(), v.r));
                };
                addr = Some(ProviderAddr::parse(text).map_err(|e| fail("Invalid provider source string", e, v.r))?);
            }
            _ => return Err(fail("Invalid state_store_provider object", "state_store_provider objects can only contain \"version\" and \"source\" attributes.".into(), k.r)),
        }
    }
    let local = a.name.to_string();
    let addr = addr.unwrap_or_else(|| ProviderAddr { host: "registry.terraform.io".into(), namespace: "hashicorp".into(), name: local.as_str().into() });
    Ok((local, addr, constraint))
}

/// A view's line, worded differently for programs in places.
fn said(s: &Session, human: &str, machine: &str, code: &str) {
    if crate::ui::json() {
        crate::ui::init(machine, code);
    } else {
        crate::cli::say(s, human);
    }
}

pub fn migrate(s: &Session, a: &Args) -> Result<i32, Diags> {
    let input = a.on("input", true);
    let mut bad = Diags::new();
    let conflict = |what: &str| Diag::error("Conflicting command-line flags provided", format!("{what} cannot be used outside of automation (with -input=true)"));
    for (flag, side) in [("source-provider-lock-file", "source"), ("destination-provider-lock-file", "destination")] {
        if let Some(file) = a.get(flag).filter(|f| !f.is_empty()) {
            if input {
                bad.push(conflict(&format!("-{flag}")));
            }
            if let Err(e) = std::fs::metadata(file) {
                let call = if cfg!(windows) { "GetFileAttributesEx" } else { "stat" };
                bad.push(Diag::error(format!("Unreadable {side} provider lock file"), format!("{}: {call} {file}: {}", go_quote(file), registry::plain(&e))));
            }
            let base = Path::new(file).file_name().map_or_else(String::new, |n| n.to_string_lossy().into_owned());
            if base != registry::LOCK_FILE {
                bad.push(Diag::error(format!("Invalid {side}-provider-lock-file"), format!("Expected lock file name to be {}, got: {base}", registry::LOCK_FILE)));
            }
        }
    }
    if input && a.on("json", false) {
        bad.push(conflict("-json"));
    }
    if !bad.is_empty() {
        return Err(bad);
    }
    let cfg = s.config()?;
    let Some(from) = origin(Path::new("."))? else {
        return Err(Diag::error("No state migration instructions found", "No instructions were found in the configuration files. Please ensure that a file with a .tfmigrate.hcl extension is present and contains valid state migration instructions.").into());
    };
    let (vars, _) = s.vars(&cfg, a)?;
    let http = crate::registry::Http::new();
    let root = &cfg.modules[0];
    let upgrade = a.on("upgrade", false);
    let installing = || said(s, "[reset][bold]Installing providers...", "Installing providers...", "installing_providers_message");
    let installed = || {
        if !crate::ui::json() {
            println!();
        }
    };
    let phase = |side: &str, what: &str, done: bool| {
        if crate::ui::json() {
            let (text, code) = if done { (format!("Initialized {side} {what}."), "complete") } else { (format!("Initializing {side} {what}..."), "start") };
            crate::ui::init(&text, &format!("migration_{side}_initialization_{code}"));
        }
    };

    // Where the state is now.
    let kind_of_source = if from.backend.is_some() { "backend" } else { "state store" };
    phase("source", kind_of_source, false);
    let mut source_locks = Locks::new();
    let (mut old_store, mut old_settings) = (None, None);
    let (source, source_name, source_kind): (Backend, String, String) = match (&from.backend, &from.store) {
        (Some(b), _) => {
            let only = Config { modules: vec![crate::config::Module { backend: Some(b.clone()), vars: root.vars.clone(), locals: root.locals.clone(), dir: ".".into(), ..Default::default() }], warnings: Vec::new() };
            let block = s.backend_block(&only, &vars)?;
            let kind = block.as_ref().map_or(String::new(), |b| b.0.clone());
            let opened = Session::open_backend(block.as_ref())?;
            old_settings = block;
            (opened, format!("backend {}", go_quote(&kind)), kind)
        }
        (None, Some(block)) => {
            let provider = block.body.blocks.iter().find(|x| &*x.ty == "provider").ok_or_else(|| Diags::from(Diag::error("Missing provider block", "A 'provider' block is required in 'state_store' blocks").at(block.header())))?;
            let local = provider.labels.first().map_or(String::new(), |l| l.0.to_string());
            let (addr, constraint) = match &from.provider {
                Some((name, addr, c)) if *name == local => (addr.clone(), c.clone()),
                _ if local == "terraform" => (root.provider_addr(&local), Constraint::default()),
                _ => return Err(Diag::error("Missing entry in required_providers", format!("The provider used for state storage must have a matching entry in required_providers. Please add an entry for provider {local}")).at(block.header()).into()),
            };
            let kind = block.labels.first().map_or(String::new(), |l| l.0.to_string());
            let w = Wanted { kind: kind.clone(), local, addr: addr.clone(), block, provider };
            if !addr.is_builtin() {
                installing();
                let ask = crate::cli::StoreProvider { constraint, lock_file: a.get("source-provider-lock-file"), upgrade: false, migrating: true, held: Locks::new() };
                source_locks = crate::cli::install_store_provider(s, a, &http, &addr, ask)?;
                installed();
            }
            let now = open(s, &cfg, &vars, &w, &source_locks, &[])?;
            let version = now.record.version.clone().unwrap_or_default();
            s.show(now.warnings);
            old_store = Some(now.store.clone());
            (Backend::Remote(Box::new(now.store)), format!("state store {} ({} {version})", go_quote(&kind), addr.display()), kind)
        }
        (None, None) => return Err(Diag::error("Unknown migration source", "No configuration was provided for where to migrate the state from. Please ensure that a file with a .tfmigrate.hcl extension is present and contains valid state_store or backend configuration inside the from block.").into()),
    };
    phase("source", kind_of_source, true);

    // Where it is to be kept.
    let kind_of_destination = if root.backend.is_some() { "backend" } else { "state store" };
    phase("destination", kind_of_destination, false);
    let mut record = None;
    let mut new_store = None;
    let mut settings = None;
    let mut written = Locks::new();
    let (destination, destination_name, destination_kind) = if root.backend.is_some() {
        let block = s.backend_block(&cfg, &vars)?;
        let kind = block.as_ref().map_or(String::new(), |b| b.0.clone());
        let to = Session::open_backend(block.as_ref())?;
        settings = block;
        (to, format!("backend {}", go_quote(&kind)), kind)
    } else if let Some(w) = wanted(&cfg)? {
        if !w.addr.is_builtin() {
            installing();
            let constraint = root.requirements().get(&w.addr).cloned().unwrap_or_default();
            let ask = crate::cli::StoreProvider { constraint, lock_file: a.get("destination-provider-lock-file"), upgrade, migrating: true, held: source_locks };
            written = crate::cli::install_store_provider(s, a, &http, &w.addr, ask)?;
            installed();
        }
        let now = open(s, &cfg, &vars, &w, &written, &[])?;
        let version = now.record.version.clone().unwrap_or_default();
        s.show(now.warnings);
        record = Some((now.record, hash(&w)));
        new_store = Some(now.store.clone());
        (Backend::Remote(Box::new(now.store)), format!("state store {} ({} {version})", go_quote(&w.kind), w.addr.display()), w.kind)
    } else {
        return Err(Diag::error("Unknown migration destination", "No configuration was provided for where to migrate the state to. Please ensure that a file with a .tf extension is present and contains valid state_store or backend configuration inside the terraform block.").into());
    };
    phase("destination", kind_of_destination, true);

    let line = format!("Migrating state from {source_name} to {destination_name}...");
    said(s, &format!("[reset][bold]{line}[reset]"), &line, "state_migration_start");
    let shared = |x: Option<Store>| x.map(|x| move || Backend::Remote(Box::new(x.clone())));
    let (again_old, again_new) = (shared(old_store), shared(new_store));
    let again = [again_old.as_ref().map(|f| f as crate::migrate::Reopen), again_new.as_ref().map(|f| f as crate::migrate::Reopen)];
    if let Err(mut d) = crate::migrate::between(s, a, &source, &destination, &source_kind, &destination_kind, again, [old_settings.as_ref(), settings.as_ref()]) {
        d.iter_mut().for_each(|d| {
            d.detail = format!("{}{}", d.summary, if d.detail.is_empty() { String::new() } else { format!(": {}", d.detail) });
            d.summary = "State migration failed".into();
        });
        s.show(d);
        said(s, &format!("[reset][bold]Failed to migrate state from {source_name} to {destination_name}.[reset]"), &format!("Failed to migrate state from {source_name} to {destination_name}."), "state_migration_failure");
        return Ok(1);
    }
    if crate::ui::json() {
        crate::ui::init(&format!("The migration process has copied state from the {source_name} to the {destination_name}"), "state_migration_complete");
    }
    let mut after = Diags::new();
    if record.is_some() {
        after = lock_in(s, &written)?;
    }
    match record {
        Some((record, hash)) => record.save(s, hash)?,
        None => s.save_backend(settings.as_ref(), settings.as_ref()).map_err(|e| Diags::from(Diag::error("Error saving backend configuration", e)))?,
    }
    s.show(after);
    let line = format!("Finished migrating state from {source_name} to {destination_name}.");
    said(s, &format!("[reset][bold]{line}[reset]"), &line, "state_migration_finalized");
    Ok(0)
}

/// Adds the destination's provider to the dependency lock file.
fn lock_in(s: &Session, selected: &Locks) -> Result<Diags, Diags> {
    let before = registry::read_locks(Path::new("."))?;
    let mut new = before.clone();
    new.extend(selected.clone());
    if new == before {
        return Ok(Diags::new());
    }
    registry::write_atomic(Path::new(registry::LOCK_FILE), registry::format_locks(&new).as_bytes()).map_err(|e| Diag::error("Failed to write dependency lock file", e.to_string()))?;
    let (text, code) = if before.is_empty() {
        ("Terraform has created a lock file [bold].terraform.lock.hcl[reset] to record the provider\nselections it made above. Include this file in your version control repository\nso that Terraform can guarantee to make the same selections by default when\nyou run \"terraform init\" in the future.", "lock_info")
    } else {
        ("Terraform has made some changes to the provider dependency selections recorded\nin the .terraform.lock.hcl file. Review those changes and commit them to your\nversion control system if they represent changes you intended to make.", "dependencies_lock_changes_info")
    };
    crate::cli::step(s, text, code);
    if !crate::ui::json() {
        println!();
    }
    let local: Vec<String> = new.iter().filter(|(p, l)| before.get(*p) != Some(*l) && !l.hashes.is_empty() && l.hashes.iter().all(|h| !h.starts_with("zh:"))).map(|(p, _)| p.display()).collect();
    let (os, arch) = registry::platform();
    Ok(if local.is_empty() { Diags::new() } else { vec![Diag::warning("Incomplete lock file information for providers", format!("Due to your customized provider installation methods, Terraform was forced to calculate lock file checksums locally for the following providers:\n  - {}\n\nThe current .terraform.lock.hcl file only includes checksums for {os}_{arch}, so Terraform running on another platform will fail to install these providers.\n\nTo calculate additional checksums for another platform, run:\n  terraform providers lock -platform=linux_amd64\n(where linux_amd64 is the platform to generate)", local.join("\n  - ")))] })
}

pub fn wanted(cfg: &Config) -> Result<Option<Wanted<'_>>, Diags> {
    let m = &cfg.modules[0];
    let Some(block) = &m.state_store else { return Ok(None) };
    let Some(provider) = block.body.blocks.iter().find(|b| &*b.ty == "provider") else { return Ok(None) };
    let local = provider.labels.first().map_or(String::new(), |l| l.0.to_string());
    if !m.required.contains_key(local.as_str()) && local != "terraform" {
        return Err(Diag::error("Missing entry in required_providers", format!("The provider used for state storage must have a matching entry in required_providers. Please add an entry for provider {local}")).at(block.header()).into());
    }
    let kind = block.labels.first().map_or(String::new(), |l| l.0.to_string());
    Ok(Some(Wanted { kind, addr: m.provider_addr(&local), local, block, provider }))
}

/// What the last `init` recorded about its store.
pub struct Saved {
    pub kind: String,
    pub addr: ProviderAddr,
    pub version: Option<String>,
    pub mode: String,
    hash: i64,
    config: Json,
    provider_config: Json,
}

pub fn saved(s: &Session) -> Option<Saved> {
    let j = Json::parse(&std::fs::read_to_string(s.data.join("terraform.tfstate")).ok()?).ok()?;
    let b = j.get("state_store")?;
    let p = b.get("provider")?;
    let empty = || Json::Obj(Vec::new());
    Some(Saved {
        kind: b.get("type")?.as_str()?.into(),
        addr: ProviderAddr::parse(p.get("source")?.as_str()?).ok()?,
        version: p.get("version").and_then(Json::as_str).map(String::from),
        mode: b.get("provider_supply_mode").and_then(Json::as_str).unwrap_or("managed_by_terraform").into(),
        hash: b.get("hash").and_then(Json::as_i64).unwrap_or(0),
        config: b.get("config").cloned().unwrap_or_else(empty),
        provider_config: p.get("config").cloned().unwrap_or_else(empty),
    })
}

/// A store that is configured, with everything worth recording about it.
pub struct Opened {
    pub store: Store,
    pub record: Record,
    pub warnings: Vec<Diag>,
}

pub struct Record {
    kind: String,
    addr: ProviderAddr,
    version: Option<String>,
    mode: &'static str,
    config: Value,
    provider_config: Value,
}

/// The executable and version of a store's provider, as locked.
fn package(s: &Session, addr: &ProviderAddr, locks: &Locks) -> Result<(Option<PathBuf>, Option<String>), Diags> {
    let conf = crate::cliconf::get();
    if addr.is_builtin() || conf.running.contains_key(addr) {
        return Ok((None, None));
    }
    if let Some(dir) = conf.overrides.get(addr) {
        let exe = if dir.is_file() { Some(dir.clone()) } else { registry::executable(dir, addr) };
        return Ok((exe, None));
    }
    let Some(lock) = locks.get(addr) else {
        return Err(unlocked(addr));
    };
    let root = s.data.join("providers");
    let Some(exe) = registry::executable(&registry::package_dir(&root, addr, &lock.version), addr) else {
        return Err(Diag::error("Required plugins are not installed", format!("The installed provider plugins are not consistent with the packages selected in the dependency lock file:\n  - {addr}: there is no package for {addr} {} cached in {}\n\nTerraform uses external plugins to integrate with a variety of different infrastructure services. To download the plugins required for this configuration, run:\n  terraform init", lock.version, root.display())).into());
    };
    Ok((Some(exe), Some(lock.version.to_string())))
}

/// Starts the provider and finds the schema of one of its stores.
fn start(addr: &ProviderAddr, exe: Option<&Path>, kind: &str, at: Option<Range>) -> Result<(Arc<Provider>, Arc<Block>), Diags> {
    let placed = |d: Diag| -> Diags { at.map_or(d.clone(), |r| d.at(r)).into() };
    let provider = Arc::new(Provider::start(addr, exe, &Default::default())?);
    let response = provider.schema_response().map_err(|m| Diags::from(Diag::error("Failed to load plugin schemas", m)))?;
    let all = types(&response);
    if all.is_empty() {
        return Err(placed(Diag::error("Provider does not support pluggable state storage", format!("There are no state stores implemented by provider {} ({})", addr.name, go_quote(&addr.to_string())))));
    }
    let schema = Fields(&response).filter(|(n, _)| *n == SCHEMAS).find(|(_, e)| field(e.bytes(), 1).is_some_and(|f| f.str() == kind)).and_then(|(_, e)| field(e.bytes(), 2));
    let Some(schema) = schema else {
        let suggestion = crate::decode::suggest(kind, all.iter().map(String::as_str));
        return Err(placed(Diag::error("State store not implemented by the provider", format!("State store {} is not implemented by provider {} ({}){suggestion}", go_quote(kind), addr.name, go_quote(&addr.to_string())))));
    };
    let schema = Block::decode_schema(schema.bytes()).map_err(|m| Diags::from(Diag::error("Failed to load plugin schemas", m)))?;
    // The nested provider block takes this name.
    let taken = if schema.attrs.contains_key("provider") { Some("argument") } else { schema.blocks.contains_key("provider").then_some("block") };
    if let Some(what) = taken {
        return Err(Diag::error(format!("Protected {what} name \"provider\" in state store schema"), "Schemas for state stores cannot contain attributes or blocks called \"provider\", to avoid confusion with the provider block nested inside the state_store block. This is a bug in the provider used for state storage, which should be reported in the provider's own issue tracker.").into());
    }
    Ok((provider, Arc::new(schema)))
}

fn configure(provider: &Arc<Provider>, config: Value) -> Result<Value, Diags> {
    let fail = |d: Vec<PDiag>| -> Diags { d.into_iter().map(|d| d.diag).collect() };
    let config = provider.validate_config(config).map_err(fail)?;
    let found = provider.configure(&config);
    if found.iter().any(|d| d.diag.error) {
        return Err(fail(found));
    }
    Ok(config)
}

/// Evaluates the block and configures the provider and store it describes.
pub fn open(s: &Session, cfg: &Config, vars: &BTreeMap<Str, Value>, w: &Wanted, locks: &Locks, extra: &[(String, Value)]) -> Result<Opened, Diags> {
    let (exe, version) = package(s, &w.addr, locks)?;
    let (provider, schema) = start(&w.addr, exe.as_deref(), &w.kind, Some(w.range()))?;
    let mini = Config { modules: vec![crate::config::Module { vars: cfg.modules[0].vars.clone(), locals: cfg.modules[0].locals.clone(), dir: ".".into(), ..Default::default() }], warnings: Vec::new() };
    let core = Core::new(mini, s.opts(vars.clone()), BTreeMap::new(), State::default())?;
    let (path, rep) = (Vec::new(), crate::core::Rep::default());
    let decode = |body: &crate::hcl::Body, schema: &Block, at: Range| crate::decode::decode(body, schema, at, &core.scope(0, &path, &rep), &Vec::new()).map(|v| v.unmark_deep());
    let provider_config = decode(&w.provider.body, provider.config_schema(), w.provider.header())?;
    let provider_config = configure(&provider, provider_config)?;
    let mut body = w.block.body.clone();
    body.blocks.retain(|b| &*b.ty != "provider");
    let mut config = decode(&body, &schema, w.range())?;
    if !extra.is_empty() {
        config = overridden(&config, &schema, extra)?;
    }
    let (store, warnings) = Store::open(provider, &w.kind, schema, &config)?;
    Ok(Opened { store, record: Record { kind: w.kind.clone(), addr: w.addr.clone(), version, mode: supply_mode(&w.addr), config, provider_config }, warnings })
}

/// Configures the store the last `init` recorded.
pub fn reopen(s: &Session, saved: &Saved, locks: &Locks) -> Result<Opened, Diags> {
    let (exe, version) = package(s, &saved.addr, locks)?;
    let (provider, schema) = start(&saved.addr, exe.as_deref(), &saved.kind, None)?;
    let typed = |j: &Json, schema: &Block, what: &str| Value::from_plain_json(j).convert(&schema.ty()).map_err(|m| Diags::from(Diag::error(format!("Error reading {what} configuration state"), m)));
    let provider_config = typed(&saved.provider_config, provider.config_schema(), "provider")?;
    let provider_config = configure(&provider, provider_config)?;
    let config = typed(&saved.config, &schema, "state store")?;
    let (store, warnings) = Store::open(provider, &saved.kind, schema, &config)?;
    Ok(Opened { store, record: Record { kind: saved.kind.clone(), addr: saved.addr.clone(), version, mode: supply_mode(&saved.addr), config, provider_config }, warnings })
}

/// Settings given on the command line, over those of the block.
fn overridden(config: &Value, schema: &Block, extra: &[(String, Value)]) -> Result<Value, Diags> {
    let mut m: BTreeMap<Str, Value> = config.entries().map(|m| m.iter().map(|(k, v)| (k.clone(), v.clone())).collect()).unwrap_or_default();
    for (k, v) in extra {
        let Some(a) = schema.attrs.get(k.as_str()) else {
            return Err(Diag::error("Invalid backend configuration argument", format!("The backend configuration argument {} given on the command line is not expected for the selected backend type.", go_quote(k))).into());
        };
        let v = v.convert(&a.ty).map_err(|e| Diags::from(Diag::error("Invalid backend configuration argument", format!("Inappropriate value for attribute {}: {e}.", go_quote(k)))))?;
        m.insert(k.as_str().into(), v);
    }
    Ok(Value::object(m))
}

/// The `-backend-config` settings, written directly or in files.
fn command_line(a: &Args) -> Result<Vec<(String, Value)>, Diags> {
    let mut out = Vec::new();
    for item in a.all("backend-config").filter(|x| !x.is_empty()) {
        if let Some((k, v)) = item.split_once('=') {
            out.push((k.to_string(), Value::str(v)));
            continue;
        }
        let text = std::fs::read_to_string(item).map_err(|_| Diag::error("Failed to read file", format!("The file {} could not be read.", go_quote(item))))?;
        let body = crate::hcl::parse_body(crate::hcl::add_source(item, &text))?;
        if body.blocks.iter().any(|b| &*b.ty == "provider") {
            return Err(Diag::error("Invalid backend configuration file", format!("The file {} must not contain a \"provider\" block.", go_quote(item))).into());
        }
        for a in &body.attrs {
            out.push((a.name.to_string(), crate::eval::eval(&a.expr, &crate::config::Static)?));
        }
    }
    Ok(out)
}

/// What is recorded about the block, to notice that it changed.
fn hash(w: &Wanted) -> i64 {
        let mut text = format!("{}\0{}\0", w.kind, w.addr);
    for b in [&w.block.body, &w.provider.body] {
        for a in &b.attrs {
            text.push_str(&format!("{}={:?};", a.name, a.expr));
        }
        text.push('\0');
    }
    let h = text.bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ u64::from(b)).wrapping_mul(0x100000001b3));
    (h >> 33) as i64
}

impl Record {
    /// Writes the record of this store into the data directory.
    pub fn save(&self, s: &Session, hash: i64) -> Result<(), Diags> {
        let o = |v: Vec<(&str, Json)>| Json::Obj(v.into_iter().map(|(k, v)| (k.to_string(), v)).collect());
        let mut provider = Vec::new();
        if let Some(v) = &self.version {
            provider.push(("version", Json::str(v)));
        }
        provider.push(("source", Json::str(&self.addr.to_string())));
        provider.push(("config", self.provider_config.to_plain_json()));
        let j = o(vec![
            ("version", Json::int(3)),
            ("terraform_version", Json::str(crate::config::VERSION)),
            ("state_store", o(vec![("type", Json::str(&self.kind)), ("provider", o(provider)), ("config", self.config.to_plain_json()), ("hash", Json::int(hash)), ("provider_supply_mode", Json::str(self.mode))])),
        ]);
        std::fs::create_dir_all(&s.data)
            .and_then(|()| registry::write_atomic(&s.data.join("terraform.tfstate"), (j.pretty(2) + "\n").as_bytes()))
            .map_err(|e| Diag::error("Error saving backend configuration", e.to_string()).into())
    }

    /// Why the block no longer matches what was recorded, if it does not.
    fn changed(&self, w: &Wanted, old: &Saved) -> Option<(String, Option<Range>)> {
        let kind = go_quote(&w.kind);
        let shown = w.addr.display();
        let same = |a: &Value, b: &Json| a.to_plain_json().compact() == Value::from_plain_json(b).to_plain_json().compact();
        if old.mode != self.mode {
            Some((format!("State store {kind} ({shown}) supply mode changed from {} to {}", go_quote(&old.mode), go_quote(self.mode)), Some(w.range())))
        } else if old.addr != w.addr {
            Some((format!("State store provider changed from {} to {shown}", old.addr.display()), Some(w.provider.header())))
        } else if old.version != self.version {
            Some((format!("State store provider {} ({shown}) version changed from {} to {}", go_quote(&w.local), old.version.as_deref().unwrap_or(""), self.version.as_deref().unwrap_or("")), None))
        } else if old.kind != w.kind {
            Some((format!("State store type changed from {} to {kind}", go_quote(&old.kind)), Some(w.block.labels[0].1)))
        } else if !same(&self.provider_config, &old.provider_config) {
            Some((format!("State store provider {} ({shown}) configuration changed", go_quote(&w.local)), Some(w.provider.header())))
        } else if !same(&self.config, &old.config) {
            Some((format!("State store {kind} ({shown}) configuration changed"), Some(w.range())))
        } else {
            None
        }
    }
}

fn unlocked(addr: &ProviderAddr) -> Diags {
    Diag::error("Inconsistent dependency lock file", format!("The provider dependency used for state storage is missing from the lock file despite being present in the current configuration:\n  - provider {addr}: required by this configuration but no version is selected\n\nTo make the initial dependency selections that will initialize the dependency lock file, run:\n  terraform init")).into()
}

/// The locked version of a store's provider is not one the configuration allows.
fn outdated(addr: &ProviderAddr, needed: &str, lock: &registry::Lock) -> Diags {
    let chosen = &lock.version;
    let (what, advice) = if needed != lock.constraints {
        (format!("locked version selection {chosen} doesn't match the updated version constraints {}", go_quote(needed)), "To update the locked dependency selections to match a changed configuration, run:\n  terraform init -upgrade")
    } else {
        // The version is printed where the constraints are meant, and the other way round.
        (format!("version constraints {} don't match the locked version selection {needed}", go_quote(&chosen.to_string())), "To make the initial dependency selections that will initialize the dependency lock file, run:\n  terraform init")
    };
    Diag::error("Inconsistent dependency lock file", format!("The provider dependency used for state storage recorded in the lock file is inconsistent with the current configuration:\n  - provider {addr}: {what}\n\n{advice}")).into()
}

/// The configuration no longer names the store the last `init` recorded.
pub fn left(old: &Saved, cfg: &Config) -> Diags {
    match cfg.modules[0].backend.as_ref() {
        Some(b) => reinit(format!("Migrating from state store {} to backend {}", go_quote(&old.kind), go_quote(b.labels.first().map_or("", |l| &l.0))), true, Some(b.header())),
        None => reinit(format!("Unsetting the previously set state store {}", go_quote(&old.kind)), true, None),
    }
}

/// The backend of a command other than `init` when a store is involved, or
/// `None` when neither the configuration nor the last `init` names one.
pub fn backend(s: &Session, cfg: &Config, vars: &BTreeMap<Str, Value>) -> Result<Option<Backend>, Diags> {
    let old = saved(s);
    let want = wanted(cfg)?;
    let has_backend = s.saved_backend().map(|b| b.0);
    if let Some(w) = &want {
        if supply_mode(&w.addr) == "managed_by_terraform" {
            let locks = registry::read_locks(Path::new("."))?;
            let lock = locks.get(&w.addr).ok_or_else(|| unlocked(&w.addr))?;
            let needed = cfg.requirements().remove(&w.addr).unwrap_or_default();
            if !needed.allows(&lock.version) {
                return Err(outdated(&w.addr, &needed.to_string(), lock));
            }
        }
    }
    let (w, old) = match (want, old) {
        (None, None) => return Ok(None),
        (None, Some(old)) => return Err(left(&old, cfg)),
        (Some(w), None) => {
            let of = format!("{} in provider {} ({})", go_quote(&w.kind), w.local, go_quote(&w.addr.to_string()));
            return Err(match has_backend {
                Some(b) => backend_to_store(format!("Migrating from backend {} to state store {of}", go_quote(&b)), Some(w.range())),
                None => reinit(format!("Initial configuration of a state store {of}"), false, Some(w.range())),
            });
        }
        (Some(w), Some(old)) => (w, old),
    };
    let locks = registry::read_locks(Path::new("."))?;
    let now = reopen(s, &old, &locks)?;
    if old.hash != hash(&w) {
        let fresh = open(s, cfg, vars, &w, &locks, &[])?;
        if let Some((reason, at)) = fresh.record.changed(&w, &old) {
            return Err(reinit(reason, true, at));
        }
        now.record.save(s, hash(&w))?;
    }
    s.show(now.warnings);
    Ok(Some(Backend::Remote(Box::new(now.store))))
}

fn backend_to_store(reason: String, at: Option<Range>) -> Diags {
    let d = Diag::error("Backend initialization required, please run \"terraform state migrate\" or \"terraform init -reconfigure\"", format!("Reason: {reason}\n\nThe \"backend\" is the interface that Terraform uses to store state,\nperform operations, etc. If this message is showing up, it means that the\nTerraform configuration you're using is using a custom configuration for\nthe Terraform backend.\n\nChanges to backend configurations require reinitialization. This allows\nTerraform to set up the new configuration, copy existing state, etc. Please run\n\"terraform state migrate\" to migrate existing state to the new state store,\nor run \"terraform init -reconfigure\" to use the current configuration without\nmigrating existing state.\n\nIf the change reason above is incorrect, please verify your configuration\nhasn't changed and try again. At this point, no changes to your existing\nconfiguration or state have been made."));
    at.map_or(d.clone(), |r| d.at(r)).into()
}

/// The part of `init` that sets up a state store, once its provider is here.
pub fn init(s: &Session, a: &Args, cfg: &Config, vars: &BTreeMap<Str, Value>, w: &Wanted, locks: &Locks) -> Result<(), Diags> {
    let reconfigure = a.on("reconfigure", false);
    let old = saved(s).filter(|_| !reconfigure);
    let had_backend = s.saved_backend().map(|b| b.0).filter(|_| !reconfigure);
    let extra = command_line(a)?;
    let Opened { store, record, warnings } = open(s, cfg, vars, w, locks, &extra)?;
    s.show(warnings);
    if let Some(b) = had_backend {
        let of = format!("{} in provider {} ({})", go_quote(&w.kind), w.local, go_quote(&w.addr.to_string()));
        return Err(backend_to_store(format!("Migrating from backend {} to state store {of}", go_quote(&b)), Some(w.range())));
    }
    if let Some(old) = old {
        // Settings given on an earlier command line stay in effect for as long
        // as the block stays the same.
        if extra.is_empty() && old.hash == hash(w) {
            return Ok(());
        }
        if let Some((reason, at)) = record.changed(w, &old) {
            return Err(reinit(reason, true, at));
        }
        return record.save(s, hash(w));
    }
    // Whatever was kept locally moves into the store.
    let local = Backend::local(Path::new(""));
    let held = crate::migrate::local_states(&local)?;
    let shared = store.clone();
    let again = move || Backend::Remote(Box::new(shared.clone()));
    let target = Backend::Remote(Box::new(store));
    if !held.is_empty() {
        crate::migrate::into_store(s, a, &local, &target, &w.kind, &held, &again)?;
    }
    let ws = s.workspace();
    let existing = target.workspaces().map_err(|e| Diag::error(format!("Failed to select a workspace: {e}"), ""))?;
    if ws != "default" && !existing.unwrap_or_default().contains(&ws) {
        return Err(Diag::error(format!("Workspace {} has not been created yet", go_quote(&ws)), format!("State store {} in provider {} ({}) reports that no workspaces currently exist. To create the custom workspace {} use the command `terraform workspace new {ws}`.", go_quote(&w.kind), w.local, go_quote(&w.addr.to_string()), go_quote(&ws))).into());
    }
    s.select(&ws).map_err(|e| Diags::from(Diag::error("Failed to select a workspace", e)))?;
    if record.mode != "managed_by_terraform" {
        let (summary, detail) = match record.mode {
            "built_in" => ("State store is from a builtin provider", "Terraform is using a builtin provider for initializing state storage."),
            "dev_override" => ("State store is from a developer override provider", "Terraform is using a provider affected by development overrides set in the CLI configuration for initializing state storage."),
            _ => ("State store provider is not managed by Terraform", "Terraform is using a provider supplied via TF_REATTACH_PROVIDERS for initializing state storage."),
        };
        s.show(vec![Diag::warning(summary, format!("{detail} Terraform may not be able to detect when state migrations are required in future init commands."))]);
    }
    record.save(s, hash(w))
}
