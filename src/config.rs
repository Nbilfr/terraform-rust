//! Loads configuration files into modules.

use crate::early::{self, Early, Given};
use crate::loader::Loader;
use crate::diag::{has_errors, Diag, Diags};
use crate::eval::{self, FnErr, Scope};
use crate::funcs;
use crate::hcl::{self, Attr, Block, Body, Ek, Expr, Range, Step, SynErr};
use crate::json::Json;
use crate::registry::ProviderAddr;
use crate::value::{go_quote, Str, Type, Value, V};
use crate::version::{Constraint, Version};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub use crate::typeexpr::{type_constraint, Defaults};

/// The Terraform release this program stands in for, without prerelease.
pub const VERSION: &str = "1.18.0";

/// The full version string, including the prerelease marker that dev builds carry.
pub const VERSION_FULL: &str = "1.18.0-dev";

#[derive(Clone, Debug)]
pub struct Validation {
    /// The word that opens the block.
    pub range: Range,
    pub cond: Expr,
    pub message: Expr,
}

#[derive(Clone, Debug)]
pub struct Variable {
    pub name: Str,
    pub ty: Type,
    /// Text given for it is taken as it stands, not read as an expression.
    pub literal: bool,
    pub defaults: Defaults,
    pub default: Option<Value>,
    pub sensitive: bool,
    pub ephemeral: bool,
    /// Usable before anything is installed.
    pub constant: bool,
    pub deprecated: Option<String>,
    /// Where the `deprecated` argument is.
    pub deprecated_r: Range,
    pub nullable: bool,
    pub description: String,
    pub validations: Vec<Validation>,
    pub range: Range,
}

impl Variable {
    /// The type that decides how text given for this variable is read.
    pub fn reads_as(&self) -> &Type {
        if self.literal { &Type::Str } else { &self.ty }
    }
}

#[derive(Clone, Debug)]
pub struct Output {
    pub expr: Expr,
    pub sensitive: bool,
    pub ephemeral: bool,
    pub deprecated: Option<String>,
    pub ty: Option<(Type, Defaults)>,
    pub description: String,
    pub depends_on: Vec<Expr>,
    pub preconditions: Vec<Validation>,
    pub range: Range,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ResKey {
    pub data: bool,
    pub ty: Str,
    pub name: Str,
}

impl std::fmt::Display for ResKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}{}.{}", if self.data { "data." } else { "" }, self.ty, self.name)
    }
}

#[derive(Clone, Debug)]
pub struct Provisioner {
    pub ty: Str,
    pub body: Body,
    /// The resource's connection arguments overlaid with the provisioner's own.
    pub conn: Option<(Body, Range)>,
    /// Connection arguments of the provisioner alone.
    pub own: Option<(Body, Range)>,
    pub on_destroy: bool,
    pub continue_on_failure: bool,
    pub range: Range,
}

/// A provider's local name and the alias of its configuration.
pub type ProviderKey = (Str, Option<Str>);

/// A provider configuration given to a module.
#[derive(Clone, Debug)]
pub struct Passed {
    pub child: ProviderKey,
    pub child_r: Range,
    pub parent: ProviderKey,
    pub parent_r: Range,
}

/// Type and name of an action.
pub type ActionKey = (Str, Str);

/// What a failed action means for the resource that triggered it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum OnFailure {
    #[default]
    Halt,
    Taint,
    Continue,
}

#[derive(Clone, Debug)]
pub struct Trigger {
    pub cond: Option<Expr>,
    pub events: Vec<crate::actions::Event>,
    pub actions: Vec<Expr>,
    pub on_failure: OnFailure,
}

#[derive(Clone, Debug)]
pub struct Resource {
    pub body: Body,
    pub count: Option<Expr>,
    pub for_each: Option<Expr>,
    /// `lifecycle { enabled = ... }`, which the original program does not have.
    pub enabled: Option<Expr>,
    pub depends_on: Vec<Expr>,
    /// Local provider name and alias.
    pub provider: Option<(Str, Option<Str>)>,
    /// The instance in `provider = name.alias[...]`.
    pub provider_key: Option<Expr>,
    pub create_before_destroy: bool,
    pub prevent_destroy: bool,
    /// `prevent_destroy` written in terms of variables or locals.
    pub prevent_if: Option<Expr>,
    /// Leave the real object alone when the resource goes.
    pub forget: bool,
    pub ignore_all: bool,
    pub ignore: Vec<crate::render::Path>,
    /// Where each of the ignored attributes is written.
    pub ignore_r: Vec<Range>,
    pub triggered_by: Vec<Expr>,
    pub pre: Vec<Validation>,
    pub post: Vec<Validation>,
    pub provisioners: Vec<Provisioner>,
    /// Connection arguments shared by all provisioners.
    pub connection: Option<(Body, Range)>,
    pub triggers: Vec<Trigger>,
    /// Set for resources whose configuration is written while planning,
    /// together with its text.
    pub generated: Option<std::sync::Arc<std::sync::OnceLock<(Box<Resource>, String)>>>,
    pub range: Range,
}

impl Resource {
    /// A resource without any settings.
    pub fn bare(range: Range) -> Resource {
        Resource {
            body: Body::default(), count: None, for_each: None, enabled: None, depends_on: Vec::new(), provider: None, provider_key: None, create_before_destroy: false, prevent_destroy: false, prevent_if: None,
            forget: false, ignore_all: false, ignore: Vec::new(), ignore_r: Vec::new(), connection: None, triggered_by: Vec::new(), pre: Vec::new(), post: Vec::new(), provisioners: Vec::new(), triggers: Vec::new(), generated: None, range,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Call {
    pub source: String,
    pub source_r: Range,
    pub version: Option<String>,
    pub version_r: Range,
    /// The source and version as written, if they need evaluation.
    pub dynamic: (Option<Expr>, Option<Expr>),
    pub child: usize,
    pub args: Vec<Attr>,
    pub count: Option<Expr>,
    pub for_each: Option<Expr>,
    pub depends_on: Vec<Expr>,
    /// Keeps warnings about deprecated values inside the module quiet.
    pub hush: bool,
    /// Child-side provider reference to the parent-side one it is given.
    pub providers: BTreeMap<ProviderKey, ProviderKey>,
    /// Instances named in `providers`, by the child-side reference.
    pub provider_keys: BTreeMap<ProviderKey, Expr>,
    pub passed: Vec<Passed>,
    /// Blocks that no module takes.
    pub stray: Vec<(Str, Range)>,
    pub range: Range,
}

#[derive(Clone, Debug)]
pub struct ProviderConf {
    pub body: Body,
    /// One configured instance per element, which the original program does
    /// not offer.
    pub for_each: Option<Expr>,
    /// Written in a test file, so it sees the names of that file.
    pub test: bool,
    /// Has a version constraint of its own.
    pub versioned: bool,
    pub range: Range,
}

#[derive(Clone, Debug)]
pub struct Moved {
    pub from: String,
    pub to: String,
    pub range: Range,
}

#[derive(Clone, Debug)]
pub struct Import {
    pub to: Expr,
    /// The module, relative to this one, and the resource it goes to.
    pub module: Vec<Str>,
    pub res: ResKey,
    /// Whether the target has an instance key.
    pub keyed: bool,
    pub id: Option<Expr>,
    pub identity: Option<Expr>,
    pub for_each: Option<Expr>,
    pub provider: Option<(Str, Option<Str>)>,
    pub provider_r: Range,
    pub range: Range,
}

#[derive(Clone, Debug)]
pub struct Removed {
    pub from: String,
    pub destroy: bool,
    /// What to run before the object goes.
    pub provisioners: Vec<Provisioner>,
    pub range: Range,
}

#[derive(Clone, Debug)]
pub struct Check {
    pub name: Str,
    pub data: Option<ResKey>,
    pub asserts: Vec<Validation>,
    pub range: Range,
}

#[derive(Clone, Debug, Default)]
pub struct Module {
    /// Some file of it is not even well-formed.
    pub unparsed: bool,
    pub path: Vec<Str>,
    pub parent: Option<usize>,
    pub dir: PathBuf,
    pub vars: BTreeMap<Str, Variable>,
    pub locals: BTreeMap<Str, Attr>,
    pub outputs: BTreeMap<Str, Output>,
    pub resources: BTreeMap<ResKey, Resource>,
    /// By type and name.
    pub ephemerals: BTreeMap<(Str, Str), Resource>,
    /// The body holds only the `config` block.
    pub actions: BTreeMap<ActionKey, Resource>,
    pub lists: Vec<List>,
    /// Whether query files were read too.
    pub queries: bool,
    /// Provider configurations this module expects from its caller.
    pub expects: Vec<(Str, Option<Str>, Range)>,
    pub calls: BTreeMap<Str, Call>,
    pub providers: BTreeMap<(Str, Option<Str>), ProviderConf>,
    pub required: BTreeMap<Str, (ProviderAddr, Option<Constraint>)>,
    pub required_r: BTreeMap<Str, Range>,
    /// Version constraints within provider blocks, by local name.
    pub old_versions: Vec<(Str, Constraint)>,
    /// Terraform versions the module works with.
    pub core: Vec<(Constraint, Range)>,
    /// Requirements that need evaluation.
    pub later: Vec<Attr>,
    /// Settings sent along to a provider, by its local name.
    pub metas: Vec<(Str, Body, Range)>,
    pub moved: Vec<Moved>,
    pub imports: Vec<Import>,
    pub removed: Vec<Removed>,
    pub checks: Vec<Check>,
    pub backend: Option<Block>,
    pub cloud: Option<Block>,
    /// Only experimental builds read this.
    pub state_store: Option<Block>,
}

impl Module {
    pub fn path_str(&self) -> String {
        self.path.iter().map(|p| format!("module.{p}")).collect::<Vec<_>>().join(".")
    }

    /// Every provider this module itself needs.
    pub fn requirements(&self) -> BTreeMap<ProviderAddr, Constraint> {
        let mut out: BTreeMap<ProviderAddr, Constraint> = BTreeMap::new();
        for (a, c) in self.required.values() {
            let e = out.entry(a.clone()).or_default();
            if let Some(c) = c {
                e.and(c.clone());
            }
        }
        let used = self.resources.iter().map(|(k, r)| local_provider(k, r)).chain(self.providers.keys().map(|(l, _)| l.clone())).chain(self.ephemerals.iter().map(|((t, _), r)| r.provider.as_ref().map_or_else(|| t.split('_').next().unwrap_or("").into(), |p| p.0.clone())));
        let used = used.chain(self.imports.iter().filter(|i| i.module.is_empty()).map(|i| i.provider.as_ref().map_or_else(|| i.res.ty.split('_').next().unwrap_or("").into(), |p| p.0.clone())));
        let used = used.chain(self.actions.iter().map(|((t, _), r)| r.provider.as_ref().map_or_else(|| t.split('_').next().unwrap_or("").into(), |p| p.0.clone())));
        let used = used.chain(self.lists.iter().filter_map(|l| Some(l.res.provider.as_ref()?.0.clone())));
        for l in used {
            out.entry(self.provider_addr(&l)).or_default();
        }
        for (l, c) in &self.old_versions {
            out.entry(self.provider_addr(l)).or_default().and(c.clone());
        }
        out
    }

    /// The parts of a module that constants are made of.
    fn clone_scope(&self) -> Module {
        Module { vars: self.vars.clone(), locals: self.locals.clone(), dir: self.dir.clone(), ..Module::default() }
    }

    /// The provider a local name stands for in this module.
    pub fn provider_addr(&self, local: &str) -> ProviderAddr {
        if let Some((a, _)) = self.required.get(local) {
            return a.clone();
        }
        let (host, namespace) = if local == "terraform" { ("terraform.io", "builtin") } else { ("registry.terraform.io", "hashicorp") };
        ProviderAddr { host: host.into(), namespace: namespace.into(), name: local.into() }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Config {
    pub modules: Vec<Module>,
    pub warnings: Diags,
}

impl Config {
    /// Whether warnings about deprecated values used in a module, or in one
    /// that contains it, are unwanted.
    pub fn hushed(&self, mut m: usize) -> bool {
        while let Some(p) = self.modules[m].parent {
            if self.modules[p].calls.get(&self.modules[m].path[self.modules[m].path.len() - 1]).is_some_and(|c| c.hush) {
                return true;
            }
            m = p;
        }
        false
    }

    /// Every provider the configuration needs, with its combined constraints.
    pub fn requirements(&self) -> BTreeMap<ProviderAddr, Constraint> {
        let mut out: BTreeMap<ProviderAddr, Constraint> = BTreeMap::new();
        for (a, c) in self.modules.iter().flat_map(|m| m.requirements()) {
            out.entry(a).or_default().and(c);
        }
        out
    }
}

pub fn local_provider(k: &ResKey, r: &Resource) -> Str {
    match &r.provider {
        Some((l, _)) => l.clone(),
        None => k.ty.split('_').next().unwrap_or("").into(),
    }
}

/// A search for existing objects.
#[derive(Clone, Debug)]
pub struct List {
    pub ty: Str,
    pub ty_r: Range,
    pub name: Str,
    pub res: Resource,
    pub limit: Option<Expr>,
    pub include: Option<Expr>,
}

/// Finds the directory of a module call, installing it if necessary.
pub trait ModuleSource {
    fn locate(&mut self, path: &[Str], source: &str, version: Option<&str>, parent: &Path, at: Range) -> Result<PathBuf, Diag>;

    /// Whether missing modules get installed, not only looked up.
    fn installing(&self) -> bool {
        false
    }
}

/// Only allows functions and literals, for places evaluated before any graph.
pub struct Static;

impl Scope for Static {
    fn resolve(&self, _: &Str, _: &[Step], r: Range) -> eval::Res<(Value, usize)> {
        Err(SynErr { summary: "Variables not allowed".into(), detail: "Variables may not be used here.".into(), range: r })
    }

    fn call(&self, name: &str, _: &[Value]) -> Result<Value, FnErr> {
        Err(FnErr::new(format!("Functions may not be called here ({name}).")))
    }
}

pub fn has_config(dir: &Path) -> bool {
    files(dir).is_ok_and(|(f, o)| !f.is_empty() || !o.is_empty())
}

/// The configuration files of a directory, the overriding ones last.
pub fn module_files(dir: &Path) -> Vec<PathBuf> {
    files(dir).map_or_else(|_| Vec::new(), |(main, over)| main.into_iter().chain(over).collect())
}

fn files(dir: &Path) -> Result<(Vec<PathBuf>, Vec<PathBuf>), Diags> {
    let found = match crate::snapshot::list(dir) {
        Some(files) => files,
        None => std::fs::read_dir(dir)
            .map_err(|_| Diag::error("Failed to read module directory", format!("Module directory {} does not exist or cannot be read.", dir.display())))?
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.is_file())
            .collect(),
    };
    let (mut main, mut over) = (Vec::new(), Vec::new());
    for path in found {
        let name = path.file_name().unwrap_or_default().to_string_lossy().into_owned();
        let Some(base) = name.strip_suffix(".tf.json").or(name.strip_suffix(".tf")) else { continue };
        if name.starts_with('.') || name.starts_with('#') {
            continue;
        }
        if base == "override" || base.ends_with("_override") { &mut over } else { &mut main }.push(path);
    }
    main.sort();
    over.sort();
    Ok((main, over))
}

/// Loads the root module alone, leaving its module calls unresolved.
pub fn load_root(root: &Path) -> Result<Config, Diags> {
    let (cfg, diags) = peek_root(root);
    if has_errors(&diags) { Err(diags) } else { Ok(cfg) }
}

/// Reads the root module as far as it can be understood.
pub fn peek_root(root: &Path) -> (Config, Diags) {
    let mut diags = Vec::new();
    let m = read_module(root.to_path_buf(), Vec::new(), None, &mut diags);
    (Config { modules: vec![m], warnings: Vec::new() }, diags)
}

pub fn load(root: &Path, src: &mut dyn ModuleSource, given: Given) -> Result<Config, Diags> {
    load_with(root, src, given, false)
}

/// Loads a configuration, optionally with the query files next to it.
pub fn load_with(root: &Path, src: &mut dyn ModuleSource, given: Given, queries: bool) -> Result<Config, Diags> {
    let mut cfg = Config::default();
    let mut diags = Vec::new();
    load_module(&mut cfg, root.to_path_buf(), Vec::new(), None, src, given, queries, &mut diags);
    let checks: [fn(&Config, &mut Diags); 3] = [strays, crate::wiring::providers, arguments];
    // What modules lack is not looked at yet when installing them.
    for check in &checks[..if src.installing() { 2 } else { 3 }] {
        if has_errors(&diags) {
            // Blocks a module call cannot hold are told regardless.
            diags.extend(cfg.modules.iter().flat_map(|m| m.calls.values()).filter(|c| c.child != 0).flat_map(|c| &c.stray).map(stray_block));
            return Err(diags);
        }
        check(&cfg, &mut diags);
    }
    if has_errors(&diags) {
        return Err(diags);
    }
    cfg.warnings = diags;
    Ok(cfg)
}

fn read_module(dir: PathBuf, path: Vec<Str>, parent: Option<usize>, diags: &mut Diags) -> Module {
    let mut l = Loader::new(Module { path, parent, dir: dir.clone(), ..Module::default() }, diags);
    match files(&dir) {
        Ok((main, over)) => {
            for (f, o) in main.iter().map(|f| (f, false)).chain(over.iter().map(|f| (f, true))) {
                l.over = o;
                l.file(f);
            }
        }
        Err(e) => l.diags.extend(e),
    }
    l.m
}

/// Adds what the query files of a directory define.
fn read_queries(m: Module, diags: &mut Diags) -> Module {
    let mut found: Vec<PathBuf> = std::fs::read_dir(&m.dir).into_iter().flatten().flatten().map(|e| e.path()).filter(|p| {
        let n = p.file_name().unwrap_or_default().to_string_lossy();
        (n.ends_with(".tfquery.hcl") || n.ends_with(".tfquery.json")) && !n.starts_with(['.', '#']) && p.is_file()
    }).collect();
    found.sort();
    let mut l = Loader::new(Module { queries: true, ..m }, diags);
    for f in found {
        let Some(body) = l.read(&f) else { continue };
        l.only(&body, &[], &["list", "provider", "locals", "variable"]);
        for b in body.blocks {
            match &*b.ty {
                "list" => l.list_block(b),
                "provider" | "locals" | "variable" => l.block(b),
                _ => {}
            }
        }
    }
    l.m
}

fn load_module(cfg: &mut Config, dir: PathBuf, path: Vec<Str>, parent: Option<usize>, src: &mut dyn ModuleSource, given: Given, queries: bool, diags: &mut Diags) -> usize {
    let before = diags.len();
    let mut m = read_module(dir.clone(), path.clone(), parent, diags);
    if src.installing() {
        let own = Config { modules: vec![m], warnings: Vec::new() };
        let mut old = Diags::new();
        let from = parent.zip(path.last()).and_then(|(p, n)| Some(&cfg.modules[p].calls.get(n)?.source));
        wrong_version(&own.modules[0], from.map(|f| &**f), &mut old);
        // Errors about new features are likely when the version is wrong.
        if !old.is_empty() {
            diags.truncate(before);
            diags.extend(old);
        }
        m = own.modules.into_iter().next().unwrap_or_default();
    } else if parent.is_none() && has_errors(diags) {
        // There is no point in following a root module that is broken.
        cfg.modules.push(m);
        return 0;
    }
    if queries {
        m = read_queries(m, diags);
    }
    let early = std::cell::OnceCell::new();
    let me = m.clone_scope();
    let early = || early.get_or_init(|| Early::new(&me, given));
    settle(&mut m, &early, diags);
    let id = cfg.modules.len();
    let calls: Vec<(Str, Call)> = m.calls.iter().map(|(n, c)| (n.clone(), c.clone())).collect();
    if parent.is_some() {
        misplaced(&m, diags);
    }
    cfg.modules.push(m);
    if path.len() > 50 {
        diags.push(Diag::error("Module nesting too deep", "Modules may not call themselves, directly or indirectly."));
        return id;
    }
    // All calls of a module are installed before any of their own calls are,
    // as the graph that drives installation upstream does.
    let mut found = Vec::new();
    for (name, call) in calls {
        if call.source.is_empty() || !hcl::valid_identifier(&name) {
            continue;
        }
        if call.version.as_deref().is_some_and(|v| Constraint::parse(v).is_err()) {
            diags.push(Diag::error("Invalid version constraint", "This string does not use correct version constraint syntax.").at(call.version_r));
            continue;
        }
        let mut p = path.clone();
        p.push(name.clone());
        match src.locate(&p, &call.source, call.version.as_deref(), &dir, call.range) {
            Ok(d) => found.push((name, call, p, d)),
            Err(e) if e.summary.ends_with("module source address") => diags.push(e.at(call.source_r)),
            Err(e) => diags.push(e),
        }
    }
    for (name, call, p, d) in found {
        let pass = |child: &Module| {
            let up = early().as_ref().map_err(Clone::clone)?;
            let mut out = BTreeMap::new();
            for a in call.args.iter().filter(|a| child.vars.get(&a.name).is_some_and(|v| v.constant)) {
                let v = up.eval(&a.expr)?;
                if !v.wholly_known() {
                    return Err(vec![Diag::error("Const variables must be known", "Only a constant value can be passed into a constant module variable.").at(a.expr.r)]);
                }
                out.insert(a.name.clone(), v);
            }
            Ok(out)
        };
        let (before, gone) = (diags.len(), !d.exists());
        let unread = (!d.is_dir()).then(|| d.clone());
        let child = load_module(cfg, d, p, Some(id), src, &pass, false, diags);
        if let Some(d) = unread.filter(|_| src.installing()) {
            let mut i = before;
            while i < diags.len() {
                if diags[i].summary == "Failed to read module directory" {
                    diags.remove(i);
                } else {
                    i += 1;
                }
            }
            let (file, line) = crate::hcl::source(call.range.file).map_or((String::new(), 0), |s| (s.name.clone(), crate::hcl::line_col(&s.text, call.range.start).0));
            if gone {
                let why = if cfg!(windows) { format!("GetFileAttributesEx {}: The system cannot find the file specified.", d.display()) } else { format!("lstat {}: no such file or directory", d.display()) };
                diags.push(Diag::error("Unreadable module directory", format!("Unable to evaluate directory symlink: {why}")));
            }
            let shown = if gone { String::new() } else { d.display().to_string() };
            diags.push(Diag::error("Unreadable module directory", format!("The directory {shown} could not be read for module \"{name}\" at {file}:{line}.")));
        }
        if let Some(c) = cfg.modules[id].calls.get_mut(&name) {
            c.child = child;
        }
    }
    id
}

/// Reports what only makes sense in the root module.
fn misplaced(m: &Module, diags: &mut Diags) {
    const WHY: &str = "This is a warning rather than an error because it's sometimes convenient to temporarily call a root module as a child module for testing purposes, but this";
    if let Some(b) = &m.backend {
        diags.push(Diag::warning("Backend configuration ignored", format!("Any selected backend applies to the entire configuration, so Terraform expects backend configurations only in the root module.\n\n{WHY} backend configuration block will have no effect.")).at(b.header()));
    }
    if let Some(b) = &m.cloud {
        diags.push(Diag::warning("Cloud configuration ignored", format!("A cloud configuration block applies to the entire configuration, so Terraform expects 'cloud' blocks to only be in the root module.\n\n{WHY} cloud configuration block will have no effect.")).at(b.header()));
    }
}

/// Reports modules made for other versions of Terraform.
pub fn wrong_versions(cfg: &Config, diags: &mut Diags) {
    for (i, m) in cfg.modules.iter().enumerate() {
        let call = m.parent.and_then(|p| cfg.modules[p].calls.values().find(|c| c.child == i));
        wrong_version(m, call.map(|c| &*c.source), diags);
    }
}

fn wrong_version(m: &Module, from: Option<&str>, diags: &mut Diags) {
    let me = Version::parse(VERSION);
    for (c, r) in &m.core {
        let old: Vec<String> = c.prereleases().collect();
        if !old.is_empty() {
            diags.extend(old.iter().map(|p| Diag::error("Invalid required_version constraint", format!("Prerelease version constraints are not supported: {p}. Remove the prerelease information from the constraint. Prerelease versions of terraform will match constraints using their version core only.")).at(*r)));
            continue;
        }
        if me.as_ref().is_some_and(|v| c.allows(v)) {
            continue;
        }
        let what = match from {
            None => format!("This configuration does not support Terraform version {VERSION_FULL}."),
            Some(from) => format!("Module {} (from {from}) does not support Terraform version {VERSION_FULL}.", m.path_str()),
        };
        diags.push(Diag::error("Unsupported Terraform Core version", format!("{what} To proceed, either choose another supported Terraform version or update this version constraint. Version constraints are normally set for good reason, so updating the constraint may lead to other errors or unexpected behavior.")).at(*r));
    }
}

/// Reports what module calls contain that the module has no use for.
fn stray_block((ty, r): &(Str, Range)) -> Diag {
    Diag::error("Unsupported block type", format!("Blocks of type {} are not expected here.", go_quote(ty))).at(*r)
}

fn strays(cfg: &Config, diags: &mut Diags) {
    for call in cfg.modules.iter().flat_map(|m| m.calls.values()).filter(|c| c.child != 0) {
        let vars = &cfg.modules[call.child].vars;
        diags.extend(call.stray.iter().map(stray_block));
        for a in call.args.iter().filter(|a| !vars.contains_key(&a.name)) {
            let more = vars.keys().filter(|v| !call.args.iter().any(|a| a.name == **v)).find(|v| crate::decode::distance(&a.name, v) < 3).map_or(String::new(), |v| format!(" Did you mean {}?", go_quote(v)));
            diags.push(Diag::error("Unsupported argument", format!("An argument named {} is not expected here.{more}", go_quote(&a.name))).at(a.name_r));
        }
    }
}

/// Compares the arguments of module calls with the variables they are for.
fn arguments(cfg: &Config, diags: &mut Diags) {
    for call in cfg.modules.iter().flat_map(|m| m.calls.values()).filter(|c| c.child != 0) {
        let vars = &cfg.modules[call.child].vars;
        for a in &call.args {
            let old = vars.get(&a.name).and_then(|v| v.deprecated.clone());
            diags.extend(old.map(|d| Diag::warning("Deprecated variable got a value", d).at(a.expr.r)));
        }
        for v in vars.values().filter(|v| v.default.is_none() && !call.args.iter().any(|a| a.name == v.name)) {
            diags.push(Diag::error("Missing required argument", format!("The argument {} is required, but no definition was found.", go_quote(&v.name))).at(call.range));
        }
    }
}

/// Fills in module sources, versions and provider requirements that depend on
/// constant variables.
fn settle<'e>(m: &mut Module, early: &dyn Fn() -> &'e Result<Early, Diags>, diags: &mut Diags) {
    let text = |e: &Expr, what: &str| early().as_ref().map_err(Clone::clone)?.text(e, what);
    for c in m.calls.values_mut() {
        let (src, ver) = c.dynamic.clone();
        if let Some(e) = src {
            text(&e, "module source").map(|t| c.source = t).unwrap_or_else(|d| diags.extend(d));
        }
        if let Some(e) = ver {
            text(&e, "module version").map(|t| c.version = Some(t)).unwrap_or_else(|d| diags.extend(d));
        }
    }
    for mut a in std::mem::take(&mut m.later) {
        let mut ok = true;
        let mut fix = |e: &mut Expr, what: &str| match text(e, what) {
            Ok(t) => *e = early::fixed(e, &t),
            Err(d) => {
                ok = false;
                diags.extend(d);
            }
        };
        match &mut a.expr.k {
            Ek::Object(items) => {
                for (k, v) in items.iter_mut().filter(|(_, v)| early::dynamic(v)) {
                    match k.keyword().map(|k| &**k) {
                        Some("source") => fix(v, "provider source"),
                        Some("version") => fix(v, "provider version"),
                        _ => {}
                    }
                }
            }
            _ => fix(&mut a.expr, "provider version"),
        }
        if ok {
            let mut l = Loader::new(std::mem::take(m), diags);
            l.required(&a);
            *m = l.m;
        }
    }
}

/// A static address such as `module.a["k"].aws_instance.b[0]`.
pub fn address(e: &Expr) -> Option<String> {
    let Ek::Ref(root, steps) = &e.k else { return None };
    let mut out = root.to_string();
    for s in steps {
        match s {
            Step::Attr(n, _) => out += &format!(".{n}"),
            Step::Index(v, _) => out += &match (&v.v, v.as_str()) {
                (_, Some(s)) => format!("[{}]", go_quote(s)),
                (V::Num(n), _) => format!("[{n}]"),
                _ => return None,
            },
        }
    }
    Some(out)
}

// ---- JSON syntax ----

/// Block types and how many labels each takes, by enclosing block.
fn json_blocks(parent: &str, name: &str) -> Option<usize> {
    Some(match (parent, name) {
        ("", "terraform" | "locals" | "moved" | "removed" | "import") => 0,
        ("", "variable" | "output" | "provider" | "module" | "check") => 1,
        ("", "resource" | "data" | "ephemeral" | "list" | "action") => 2,
        ("list" | "action", "config") | ("lifecycle", "action_trigger") => 0,
        ("", "test" | "variables" | "override_resource" | "override_data" | "override_module") => 0,
        ("", "run" | "mock_provider" | "mock_resource" | "mock_data" | "mock_ephemeral") => 1,
        ("run", "variables" | "plan_options" | "module" | "assert" | "override_resource" | "override_data" | "override_module") => 0,
        ("mock_provider", "mock_resource" | "mock_data" | "mock_ephemeral") => 1,
        ("mock_provider", "override_resource" | "override_data" | "override_ephemeral") => 0,
        ("terraform", "backend" | "provider_meta") => 1,
        ("terraform", "required_providers") => 0,
        ("variable", "validation") | ("output", "precondition") | ("resource" | "data" | "removed", "lifecycle") => 0,
        ("lifecycle", "precondition" | "postcondition") | ("check", "assert") | ("resource" | "removed", "connection") => 0,
        ("check", "data") => 2,
        ("resource" | "removed", "provisioner") => 1,
        _ => return None,
    })
}

pub fn json_body(file: u32, text: &str) -> eval::Res<Body> {
    let whole = Range { file, start: 0, end: 0 };
    let j = Json::parse(text).map_err(|e| SynErr { summary: "Invalid JSON".into(), detail: e, range: whole })?;
    json_object(&j, "", file)
}

fn json_object(j: &Json, parent: &str, file: u32) -> eval::Res<Body> {
    // JSON values carry no positions, so diagnostics name only the file.
    let r = Range { file, start: 0, end: 0 };
    let mut b = Body { end: r, ..Body::default() };
    for (k, v) in j.as_obj().iter().filter(|(k, _)| k != "//") {
        match json_blocks(parent, k) {
            Some(n) => json_labels(v, k, n, &mut Vec::new(), &mut b.blocks, file)?,
            None => {
                // These hold references or types rather than string values.
                let raw = matches!((parent, k.as_str()), ("variable", "type") | ("moved" | "removed" | "import", "from" | "to") | ("resource" | "data", "provider") | ("run", "command" | "expect_failures" | "providers") | ("plan_options", "mode" | "target" | "replace"))
                    || (parent.starts_with("override_") && k == "target") || k == "override_during"
                    || matches!(k.as_str(), "depends_on" | "ignore_changes" | "replace_triggered_by") || (parent == "module" && k == "providers") || (parent == "provisioner" && matches!(k.as_str(), "when" | "on_failure"));
                let expr = json_expr(v, raw, file)?;
                b.attrs.push(Attr { name: k.as_str().into(), name_r: r, expr });
            }
        }
    }
    Ok(b)
}

fn json_labels(j: &Json, ty: &str, n: usize, labels: &mut Vec<(Str, Range)>, out: &mut Vec<Block>, file: u32) -> eval::Res<()> {
    let r = Range { file, start: 0, end: 0 };
    if let Json::Arr(items) = j {
        return items.iter().try_for_each(|i| json_labels(i, ty, n, labels, out, file));
    }
    if n == 0 {
        out.push(Block { ty: ty.into(), ty_r: r, labels: labels.clone(), body: json_object(j, ty, file)? });
        return Ok(());
    }
    for (k, v) in j.as_obj() {
        labels.push((k.as_str().into(), r));
        json_labels(v, ty, n - 1, labels, out, file)?;
        labels.pop();
    }
    Ok(())
}

fn json_expr(j: &Json, raw: bool, file: u32) -> eval::Res<Expr> {
    let r = Range { file, start: 0, end: 0 };
    let k = match j {
        Json::Str(s) => {
            let id = hcl::add_source(&hcl::source(file).map_or(String::new(), |s| s.name.clone()), s);
            let e = if raw { hcl::parse_expr(id) } else { hcl::parse_template(id) };
            return e.map_err(|e| SynErr { range: r, ..e });
        }
        Json::Arr(a) => Ek::Tuple(a.iter().map(|x| json_expr(x, raw, file)).collect::<Result<_, _>>()?),
        Json::Obj(o) => Ek::Object(o.iter().map(|(k, v)| Ok((json_expr(&Json::str(k.clone()), raw, file)?, json_expr(v, raw, file)?))).collect::<eval::Res<_>>()?),
        v => Ek::Lit(Value::from_plain_json(v)),
    };
    Ok(Expr { k, r })
}

/// Whether a function name exists, for static validation.
pub fn known_function(name: &str) -> bool {
    let n = name.strip_prefix("core::").unwrap_or(name);
    matches!(n, "try" | "can" | "convert" | "templatefile" | "templatestring") || funcs::names().any(|f| f == n)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_configuration_matches_native_syntax() {
        let t = r#"{"resource":{"a_b":{"c":{"x":"${var.q}","lifecycle":{"ignore_changes":["x"]},"depends_on":["a_b.d"]},"d":{}}}}"#;
        let b = json_body(hcl::add_source("t.tf.json", t), t).unwrap();
        assert_eq!(b.blocks.len(), 2);
        assert_eq!(&*b.blocks[0].labels[1].0, "c");
        assert!(matches!(&b.blocks[0].body.attrs[0].expr.k, Ek::Wrap(_)));
    }
}
