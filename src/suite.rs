//! Test files: what `*.tftest.hcl` can say and how it is read.

use crate::config::{self, address, Config, Module, ModuleSource, Validation, Variable};
use crate::loader::Loader;
use crate::diag::{Diag, Diags};
use crate::graph::ProvKey;
use crate::hcl::{Attr, Block, Body, Ek, Expr, Range, Step};
use crate::mock::Kind;
use crate::modules::is_local;
use crate::state::{Addr, Target};
use crate::value::{go_quote, Str, Value};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

#[derive(Clone, Debug)]
pub struct Override {
    pub kind: Kind,
    pub target: Target,
    pub target_r: Range,
    pub values: Option<Expr>,
    pub plan: bool,
    pub range: Range,
}

#[derive(Clone, Debug)]
pub struct MockType {
    pub kind: Kind,
    pub ty: Str,
    pub defaults: Option<Expr>,
    pub plan: bool,
    pub range: Range,
}

#[derive(Clone, Debug, Default)]
pub struct MockData {
    pub types: Vec<MockType>,
    pub overrides: Vec<Override>,
}

/// A provider configuration in a test file, real or made up.
#[derive(Clone, Debug)]
pub struct TestProvider {
    pub body: Body,
    pub mock: Option<MockData>,
    pub range: Range,
}

#[derive(Clone, Debug)]
pub struct Alternate {
    pub source: String,
    pub version: Option<String>,
    pub range: Range,
}

#[derive(Clone, Debug)]
pub struct Run {
    pub name: Str,
    pub range: Range,
    /// Whether to apply the plan rather than only look at it.
    pub apply: bool,
    pub refresh: bool,
    pub refresh_only: bool,
    pub targets: Vec<Target>,
    pub replace: Vec<Addr>,
    pub vars: BTreeMap<Str, Expr>,
    pub overrides: Vec<Override>,
    /// The module's name for a provider, the test file's, and where.
    pub providers: Vec<(ProvKey, ProvKey, Range, Range)>,
    pub module: Option<Alternate>,
    pub asserts: Vec<Validation>,
    pub expect: Vec<Expr>,
    /// Runs with the same key work on the same state.
    pub state_key: String,
    /// Where its backend block is.
    pub backend: Option<Range>,
    /// Leave what this run made instead of destroying it at the end.
    pub keep: bool,
}

#[derive(Clone, Debug, Default)]
pub struct File {
    pub name: String,
    pub vars: BTreeMap<Str, Expr>,
    pub declared: BTreeMap<Str, Variable>,
    pub providers: BTreeMap<ProvKey, TestProvider>,
    pub overrides: Vec<Override>,
    pub runs: Vec<Run>,
}

fn at(r: Range) -> String {
    crate::core::place(r)
}

/// Test files next to the configuration and in the directory set aside for
/// them, by the name they are known by.
fn find(dir: &str, diags: &mut Diags) -> Result<BTreeMap<String, PathBuf>, Diags> {
    let mut out = BTreeMap::new();
    for d in [".", dir] {
        let items = match std::fs::read_dir(d) {
            Ok(i) => i,
            Err(_) if d == "tests" => continue,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                diags.push(Diag::warning("Test directory does not exist", format!("Requested test directory {d} does not exist.")));
                continue;
            }
            Err(e) => return Err(Diag::error("Failed to read test directory", format!("Test directory {d} could not be read: {}.", crate::registry::plain(&e))).into()),
        };
        for e in items.flatten() {
            let name = e.file_name().to_string_lossy().into_owned();
            let hidden = name.starts_with('.') || name.starts_with('#') || name.ends_with('~');
            if hidden || !(name.ends_with(".tftest.hcl") || name.ends_with(".tftest.json")) || !e.path().is_file() {
                continue;
            }
            let p = crate::modules::join(Path::new(d), &name);
            out.insert(p.display().to_string(), p);
        }
    }
    Ok(out)
}

/// Reads every test file. Problems in any of them are reported together.
pub fn load(dir: &str) -> Result<(Vec<File>, Diags), Diags> {
    let mut diags = Diags::new();
    let mut out = Vec::new();
    for (name, path) in find(dir, &mut diags)? {
        let mut l = Loader::new(Module::default(), &mut diags);
        if let Some(b) = l.read(&path) {
            let mut f = l.test_file(b);
            f.name = name;
            out.push(f);
        }
    }
    if crate::diag::has_errors(&diags) { Err(diags) } else { Ok((out, diags)) }
}

/// Finds modules that only tests use, which are recorded under their own keys.
struct Within<'a> {
    prefix: Vec<Str>,
    inner: &'a mut dyn ModuleSource,
}

impl ModuleSource for Within<'_> {
    fn installing(&self) -> bool {
        self.inner.installing()
    }

    fn locate(&mut self, path: &[Str], source: &str, version: Option<&str>, parent: &Path, at: Range) -> Result<PathBuf, Diag> {
        let full: Vec<Str> = self.prefix.iter().chain(path).cloned().collect();
        self.inner.locate(&full, source, version, parent, at)
    }
}

/// Loads the configuration a run uses in place of the main one.
pub fn alternate(f: &File, r: &Run, src: &mut dyn ModuleSource, given: &dyn Fn(&Module) -> Result<BTreeMap<Str, Value>, Diags>) -> Result<Option<Config>, Diags> {
    let Some(m) = &r.module else { return Ok(None) };
    let base = f.name.trim_end_matches(".tftest.hcl").trim_end_matches(".tftest.json");
    let prefix = vec![Str::from(format!("test.{base}").as_str()), r.name.clone()];
    let dir = src.locate(&prefix, &m.source, m.version.as_deref(), Path::new("."), m.range)?;
    config::load(&dir, &mut Within { prefix, inner: src }, given).map(Some)
}

/// Whether something is there for an override to replace.
pub fn exists(cfg: &Config, o: &Override) -> bool {
    let names: Vec<&Str> = o.target.module.iter().map(|m| &m.0).collect();
    let Some(m) = cfg.modules.iter().find(|m| m.path.iter().eq(names.iter().copied())) else { return false };
    match &o.target.res {
        None => true,
        Some((k, _)) if o.kind == Kind::Ephemeral => m.ephemerals.contains_key(&(k.ty.clone(), k.name.clone())),
        Some((k, _)) => m.resources.contains_key(k),
    }
}

/// An override's target and what kind of thing it is.
fn target(e: &Expr) -> Result<(Kind, Target), Diag> {
    let bad = |d: String| Diag::error("Invalid address", d).at(e.r);
    let mut e = e.clone();
    let mut ephemeral = false;
    if let Ek::Ref(root, steps) = &mut e.k {
        // Ephemeral resources have a word in front that no address keeps.
        let mut i = 0;
        let mut word = root.clone();
        while &*word == "module" {
            i += 1;
            while matches!(steps.get(i), Some(Step::Index(..))) {
                i += 1;
            }
            match steps.get(i) {
                Some(Step::Attr(n, _)) => word = n.clone(),
                _ => break,
            }
            i += 1;
        }
        if &*word == "ephemeral" {
            ephemeral = true;
            if i == 0 {
                let Some(Step::Attr(n, _)) = steps.first().cloned() else { return Err(bad("A resource type and name are required.".into())) };
                *root = n;
                steps.remove(0);
            } else {
                steps.remove(i - 1);
            }
        }
    }
    let text = address(&e).ok_or_else(|| bad("A static resource or module address is required here.".into()))?;
    let t = Target::parse(&text).map_err(bad)?;
    let kind = match &t.res {
        None => Kind::Module,
        Some(_) if ephemeral => Kind::Ephemeral,
        Some((k, _)) if k.data => Kind::Data,
        Some(_) => Kind::Resource,
    };
    Ok((kind, t))
}

impl Loader<'_> {
    fn keyword_plan(&mut self, b: &Body, default: bool) -> bool {
        let Some(a) = b.attr("override_during") else { return default };
        match a.expr.keyword().map(|k| &**k) {
            Some("plan") => true,
            Some("apply") => false,
            _ => {
                self.err("Invalid override_during value", "The override_during attribute must be a value of plan or apply.", a.name_r.to(a.expr.r));
                default
            }
        }
    }

    fn overriding(&mut self, b: &Block, plan: bool, seen: &mut Vec<Override>) {
        let kind = match &*b.ty {
            "override_module" => Kind::Module,
            "override_resource" => Kind::Resource,
            "override_data" => Kind::Data,
            _ => Kind::Ephemeral,
        };
        if !self.labels(b, &[]) {
            return;
        }
        let (attr, block) = kind.words();
        self.only(&b.body, &["target", "override_during", attr], &[]);
        let plan = self.keyword_plan(&b.body, plan);
        let Some(t) = b.body.attr("target") else {
            return self.err("Missing target attribute", format!("{block} blocks must specify a target address."), b.header());
        };
        let r = t.name_r.to(t.expr.r);
        let (got, target) = match target(&t.expr) {
            Ok(t) => t,
            Err(d) => return self.diags.push(d),
        };
        let shown = address(&t.expr).unwrap_or_default();
        if got != kind {
            let what = match kind {
                Kind::Module => "modules",
                Kind::Resource => "resources",
                Kind::Data => "data sources",
                Kind::Ephemeral => "ephemeral resources",
            };
            return self.err("Invalid override target", format!("You can only target {what} from {block} blocks, not {shown}."), r);
        }
        if let Some(p) = seen.iter().find(|o| o.target == target && o.kind == kind) {
            return self.err(&format!("Duplicate {block} block"), format!("An {block} block targeting {shown} has already been defined at {}.", at(p.range)), b.header());
        }
        let values = b.body.attr(attr).map(|a| a.expr.clone());
        seen.push(Override { kind, target, target_r: r, values, plan, range: b.header() });
    }

    /// The contents of a mock provider block or of a file of mock data.
    fn mock_data(&mut self, blocks: &[Block], plan: bool) -> MockData {
        let mut out = MockData::default();
        for b in blocks {
            let kind = match &*b.ty {
                "mock_resource" => Kind::Resource,
                "mock_data" => Kind::Data,
                "mock_ephemeral" => Kind::Ephemeral,
                "override_resource" | "override_data" | "override_ephemeral" => {
                    self.overriding(b, plan, &mut out.overrides);
                    continue;
                }
                t => {
                    self.err("Unsupported block type", format!("Blocks of type {} are not expected here.", go_quote(t)), b.ty_r);
                    continue;
                }
            };
            if !self.labels(b, &["type"]) {
                continue;
            }
            self.only(&b.body, &["defaults", "override_during"], &[]);
            let (ty, r) = b.labels[0].clone();
            if let Some(p) = out.types.iter().find(|t| t.kind == kind && t.ty == ty) {
                self.err(&format!("Duplicate {} block", b.ty), format!("A {} block for {ty} has already been defined at {}.", b.ty, at(p.range)), r);
                continue;
            }
            let plan = self.keyword_plan(&b.body, plan);
            out.types.push(MockType { kind, ty, defaults: b.body.attr("defaults").map(|a| a.expr.clone()), plan, range: b.header() });
        }
        out
    }

    /// Mock data shared between test files. What the block itself says wins.
    fn mock_dir(&mut self, dir: &str, plan: bool, r: Range, into: &mut MockData) {
        let Ok(items) = std::fs::read_dir(dir) else {
            return self.err("Failed to read mock data directory", format!("Mock data directory {dir} does not exist or cannot be read."), r);
        };
        let mut files: Vec<PathBuf> = items.flatten().map(|e| e.path()).filter(|p| {
            let n = p.file_name().unwrap_or_default().to_string_lossy().into_owned();
            !n.starts_with('.') && (n.ends_with(".tfmock.hcl") || n.ends_with(".tfmock.json")) && p.is_file()
        }).collect();
        files.sort();
        let mut all = Vec::new();
        for f in files {
            if let Some(b) = self.read(&f) {
                for a in &b.attrs {
                    self.err("Unsupported argument", format!("An argument named {} is not expected here.", go_quote(&a.name)), a.name_r);
                }
                all.extend(b.blocks);
            }
        }
        let more = self.mock_data(&all, plan);
        into.types.extend(more.types.into_iter().filter(|t| !into.types.iter().any(|x| x.kind == t.kind && x.ty == t.ty)).collect::<Vec<_>>());
        into.overrides.extend(more.overrides.into_iter().filter(|o| !into.overrides.iter().any(|x| x.kind == o.kind && x.target == o.target)).collect::<Vec<_>>());
    }

    fn test_provider(&mut self, b: Block, f: &mut File) {
        if !self.labels(&b, &["name"]) {
            return;
        }
        let r = b.header();
        if !self.local_name(&b.labels[0].0, r) {
            return;
        }
        let alias = self.string(&b.body, "alias").map(|a| Str::from(a.as_str()));
        if let (Some(_), false) = (b.body.attr("alias"), alias.as_deref().is_some_and(crate::hcl::valid_identifier)) {
            self.diags.push(Diag::error("Invalid provider configuration alias", "An alias must be a valid name. A name must start with a letter or underscore and may contain only letters, digits, underscores, and dashes."));
        }
        let key: ProvKey = (b.labels[0].0.clone(), alias);
        let mut body = b.body;
        let mock = if &*b.ty == "mock_provider" {
            for a in body.attrs.iter().filter(|a| !matches!(&*a.name, "alias" | "source" | "override_during")) {
                self.err("Unsupported argument", format!("An argument named {} is not expected here.", go_quote(&a.name)), a.name_r);
            }
            let plan = self.keyword_plan(&body, false);
            let mut m = self.mock_data(&body.blocks, plan);
            if let Some(d) = self.string(&body, "source") {
                self.mock_dir(&d, plan, r, &mut m);
            }
            body = Body::default();
            Some(m)
        } else {
            if let Some(a) = body.attr("version") {
                self.err("Version constraints are not allowed in test files", "Version constraints inside provider configuration blocks are not allowed in test files. To silence this error, move the provider version constraint into the required_providers block of the configuration that uses this provider.", a.expr.r);
            }
            body.attrs.retain(|a| !matches!(&*a.name, "alias" | "version"));
            None
        };
        if let Some(p) = f.providers.get(&key) {
            let n = key.1.as_ref().map_or(key.0.to_string(), |a| format!("{}.{a}", key.0));
            return self.err("Duplicate provider block", format!("A provider for {n} is already defined at {}.", at(p.range)), r);
        }
        f.providers.insert(key, TestProvider { body, mock, range: r });
    }

    /// The attributes of a `variables` block.
    fn assignments(&mut self, b: Block) -> BTreeMap<Str, Expr> {
        for x in &b.body.blocks {
            self.err("Unexpected block", "Blocks are not allowed here.", x.ty_r);
        }
        b.body.attrs.into_iter().map(|a| (a.name, a.expr)).collect()
    }

    /// Whether to leave something behind, which only other builds allow.
    fn kept(&mut self, b: &Body, default: bool) -> bool {
        if let Some(a) = b.attr("skip_cleanup") {
            self.err("Invalid attribute", "The skip_cleanup attribute is only available in experimental builds of Terraform.", a.name_r);
        }
        self.flag(b, "skip_cleanup", default)
    }

    fn test_file(&mut self, body: Body) -> File {
        let mut f = File::default();
        let mut keep = false;
        let before = self.diags.len();
        let tests: Vec<&Block> = body.blocks.iter().filter(|b| &*b.ty == "test").collect();
        if let Some(t) = tests.first() {
            for o in &tests[1..] {
                self.err("Multiple \"test\" blocks", format!("This test file already has a \"test\" block defined at {}.", at(t.header())), o.header());
            }
            self.only(&t.body, &["parallel", "skip_cleanup"], &[]);
            self.flag(&t.body, "parallel", false);
            keep = self.kept(&t.body, false);
        }
        // With a broken `test` block the rest of the file is not looked at.
        if crate::diag::has_errors(&self.diags[before..]) {
            return f;
        }
        for a in &body.attrs {
            self.err("Unsupported argument", format!("An argument named {} is not expected here.", go_quote(&a.name)), a.name_r);
        }
        let mut names: BTreeMap<Str, Range> = BTreeMap::new();
        let mut kept: BTreeMap<String, Str> = BTreeMap::new();
        let mut vars_at: Option<Range> = None;
        let mut loaded: BTreeMap<String, Str> = BTreeMap::new();
        for b in body.blocks {
            let r = b.header();
            match &*b.ty {
                "test" => {}
                "run" => {
                    if !self.labels(&b, &["name"]) {
                        continue;
                    }
                    let (name, name_r) = b.labels[0].clone();
                    let run = self.test_run(b, keep, &mut kept);
                    match names.get(&name) {
                        Some(p) => self.err("Duplicate \"run\" block names", format!("This test file already has a run named {name} block defined at {}.", at(*p)), name_r),
                        None => {
                            names.insert(name, r);
                        }
                    }
                    if let Some(r) = run.backend.filter(|_| !run.apply) {
                        self.err("Invalid backend block", "A backend block can only be used in the first apply run block for a given internal state file. It cannot be included in a block to run a plan command.", r);
                    }
                    if let Some(r) = run.backend {
                        match loaded.get(&run.state_key) {
                            Some(p) => self.err("Duplicate backend blocks", format!("The run {} already uses an internal state file that's loaded by a backend in the run {}. Please ensure that a backend block is only in the first apply run block for a given internal state file.", go_quote(&run.name), go_quote(p)), r),
                            None => {
                                loaded.insert(run.state_key.clone(), run.name.clone());
                            }
                        }
                    }
                    f.runs.push(run);
                }
                "variable" => {
                    if !self.labels(&b, &["name"]) {
                        continue;
                    }
                    let name = b.labels[0].0.clone();
                    if let Some(p) = f.declared.get(&name).map(|v| v.range).or(f.vars.get(&name).map(|e| e.r)) {
                        self.err("Duplicate \"variable\" block names", format!("This test file already has a variable named {name} defined at {}.", at(p)), r);
                        continue;
                    }
                    self.variable(b, r);
                    f.declared.extend(std::mem::take(&mut self.m.vars));
                }
                "variables" => {
                    if !self.labels(&b, &[]) {
                        continue;
                    }
                    if let Some(p) = vars_at {
                        self.err("Multiple \"variables\" blocks", format!("This test file already has a variables block defined at {}.", at(p)), r);
                        continue;
                    }
                    vars_at = Some(r);
                    f.vars = self.assignments(b);
                    for (n, e) in &f.vars {
                        if let Some(v) = f.declared.get(n) {
                            self.err("Duplicate \"variable\" block names", format!("This test file already has a variable named {n} defined at {}.", at(e.r)), v.range);
                        }
                    }
                }
                "provider" | "mock_provider" => self.test_provider(b, &mut f),
                "override_resource" | "override_data" | "override_module" => self.overriding(&b, false, &mut f.overrides),
                t => self.err("Unsupported block type", format!("Blocks of type {} are not expected here.", go_quote(t)), b.ty_r),
            }
        }
        f
    }

    fn test_run(&mut self, b: Block, keep: bool, kept: &mut BTreeMap<String, Str>) -> Run {
        let range = b.header();
        let mut run = Run {
            name: b.labels[0].0.clone(), range, apply: true, refresh: true, refresh_only: false, targets: Vec::new(), replace: Vec::new(), vars: BTreeMap::new(),
            overrides: Vec::new(), providers: Vec::new(), module: None, asserts: Vec::new(), expect: Vec::new(), state_key: String::new(), backend: None, keep,
        };
        self.only(&b.body, &["command", "providers", "expect_failures", "state_key", "parallel", "skip_cleanup"], &["plan_options", "assert", "variables", "module", "override_resource", "override_data", "override_module", "backend"]);
        run.asserts = self.conditions(&b.body, "assert");
        let mut seen: BTreeMap<Str, Range> = BTreeMap::new();
        for x in b.body.blocks {
            let r = x.header();
            if matches!(&*x.ty, "plan_options" | "variables" | "module") {
                if let Some(p) = seen.insert(x.ty.clone(), r) {
                    self.err(&format!("Multiple \"{}\" blocks", x.ty), format!("This run block already has a {} block defined at {}.", x.ty, at(p)), r);
                    continue;
                }
            }
            match &*x.ty {
                "plan_options" => self.plan_options(&x.body, &mut run),
                "variables" => run.vars = self.assignments(x),
                "module" => run.module = self.test_module(&x),
                "backend" => {
                    self.err("Invalid block", "The backend block is only available within run blocks in experimental builds of Terraform.", r);
                    if x.labels.first().is_some_and(|l| &*l.0 == "remote") {
                        self.err("Invalid backend block", format!("The \"remote\" backend type cannot be used in the backend block in run {} at {}. Only state storage backends can be used in a test run.", go_quote(&run.name), at(r)), r);
                    }
                    match run.backend {
                        Some(p) => self.err("Duplicate backend blocks", format!("A backend block has already been defined inside the run {} at {}.", go_quote(&run.name), at(p)), r),
                        None => run.backend = Some(r),
                    }
                }
                t if t.starts_with("override_") => self.overriding(&x, false, &mut run.overrides),
                _ => {}
            }
        }
        // Blocks were taken out above; what remains are plain arguments.
        let body = Body { attrs: b.body.attrs, blocks: Vec::new(), ..b.body };
        if let Some(a) = body.attr("command") {
            match a.expr.keyword().map(|k| &**k) {
                Some("apply") => {}
                Some("plan") => run.apply = false,
                _ => self.err("Invalid \"command\" keyword", "The \"command\" argument requires one of the following keywords without quotes: apply or plan.", a.expr.r),
            }
        }
        if let Some(a) = body.attr("providers") {
            self.run_providers(a, &mut run);
        }
        run.expect = self.refs(&body, "expect_failures");
        self.flag(&body, "parallel", false);
        run.state_key = self.string(&body, "state_key").or(run.module.as_ref().map(|m| m.source.clone())).unwrap_or_default();
        if let Some(a) = body.attr("skip_cleanup") {
            run.keep = self.kept(&body, false);
            if let (false, Some(_)) = (run.keep, run.backend) {
                self.err("Cannot use `skip_cleanup=false` in a run block that contains a backend block", "Backend blocks are used in tests to allow reuse of long-lived resources. Due to this, cleanup behavior is implicitly skipped and backend blocks are incompatible with setting `skip_cleanup=false`", a.name_r);
            }
            if run.keep {
                if let Some(p) = kept.insert(run.state_key.clone(), run.name.clone()) {
                    self.diags.push(Diag::warning("Duplicate \"skip_cleanup\" block", format!("The run {} has a skip_cleanup attribute set, but shares state with an earlier run {} that also has skip_cleanup set. The later run takes precedence, and this attribute is ignored for the earlier run.", go_quote(&run.name), go_quote(&p))).at(a.name_r));
                }
            }
        }
        run
    }

    fn run_providers(&mut self, a: &Attr, run: &mut Run) {
        let Ek::Object(items) = &a.expr.k else {
            return self.err("Invalid expression", "A static map expression is required.", a.expr.r);
        };
        for (k, v) in items {
            if let (Some((child, _)), Some((own, _))) = (self.provider(k, "providers"), self.provider(v, "providers")) {
                run.providers.push((child, own, k.r, v.r));
            }
        }
    }

    fn plan_options(&mut self, b: &Body, run: &mut Run) {
        self.only(b, &["mode", "refresh", "replace", "target"], &[]);
        if let Some(a) = b.attr("mode") {
            match a.expr.keyword().map(|k| &**k) {
                Some("normal") => {}
                Some("refresh-only") => run.refresh_only = true,
                // The dash can also be read as a subtraction.
                _ if matches!(&a.expr.k, Ek::Bin(_, x, y) if x.keyword().is_some_and(|k| &**k == "refresh") && y.keyword().is_some_and(|k| &**k == "only")) => run.refresh_only = true,
                _ => self.err("Invalid \"mode\" keyword", "The \"mode\" argument requires one of the following keywords without quotes: normal or refresh-only", a.expr.r),
            }
        }
        run.refresh = self.flag(b, "refresh", true);
        for e in self.refs(b, "target") {
            match address(&e).ok_or_else(|| "A static resource or module address is required.".to_string()).and_then(|t| Target::parse(&t)) {
                Ok(t) => run.targets.push(t),
                Err(m) => self.err("Invalid target address", m, e.r),
            }
        }
        for e in self.refs(b, "replace") {
            match address(&e).and_then(|t| Target::parse(&t).ok()).and_then(|t| t.instance()) {
                Some(a) => run.replace.push(a),
                None => self.err("Invalid force-replace address", "A resource instance address is required here.", e.r),
            }
        }
        if let (false, true, Some(a)) = (run.refresh, run.refresh_only, b.attr("refresh")) {
            self.err("Incompatible plan options", "The \"refresh\" option cannot be set to false when running a test in \"refresh-only\" mode.", a.name_r.to(a.expr.r));
        }
    }

    fn test_module(&mut self, b: &Block) -> Option<Alternate> {
        self.only(&b.body, &["source", "version"], &[]);
        let version = self.string(&b.body, "version");
        let Some(a) = b.body.attr("source") else {
            self.err("Missing \"source\" attribute for module block", "You must specify a source attribute when executing alternate modules during test executions.", b.header());
            return None;
        };
        let range = a.name_r.to(a.expr.r);
        let source = self.string(&b.body, "source")?;
        if let Some(d) = crate::modules::test_source(&source, version.is_some()) {
            self.diags.push(d.at(range));
            return None;
        }
        Some(Alternate { source, version, range })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(text: &str) -> (File, Diags) {
        let id = crate::hcl::add_source("t.tftest.hcl", text);
        let mut diags = Diags::new();
        let f = Loader::new(Module::default(), &mut diags).test_file(crate::hcl::parse_body(id).unwrap());
        (f, diags)
    }

    #[test]
    fn runs_and_overrides_are_read() {
        let (f, d) = parse("mock_provider \"aws\" {\n  alias = \"x\"\n  override_during = plan\n  mock_data \"aws_a\" {\n    defaults = {}\n  }\n}\nrun \"one\" {\n  command = plan\n  plan_options {\n    mode = refresh-only\n    target = [aws_a.b[\"k\"]]\n  }\n  override_module {\n    target = module.a\n  }\n  module {\n    source = \"./x\"\n  }\n}\nrun \"two\" {}\n");
        assert_eq!(d, Vec::new());
        assert!(!f.runs[0].apply && f.runs[0].refresh_only && f.runs[1].apply);
        assert_eq!(f.runs[0].targets.len(), 1);
        assert_eq!((f.runs[0].overrides[0].kind, &*f.runs[0].state_key, &*f.runs[1].state_key), (Kind::Module, "./x", ""));
        let p = &f.providers[&("aws".into(), Some("x".into()))];
        assert!(p.mock.as_ref().unwrap().types[0].plan);
    }

    #[test]
    fn mistakes_are_named() {
        let (_, d) = parse("run \"a\" {\n  command = destroy\n}\nrun \"a\" {}\nbogus \"x\" {}\nrun \"b\" {\n  override_resource {\n    target = module.a\n  }\n  module {}\n}\n");
        let s: Vec<&str> = d.iter().map(|d| &*d.summary).collect();
        assert_eq!(s, ["Invalid \"command\" keyword", "Duplicate \"run\" block names", "Unsupported block type", "Invalid override target", "Missing \"source\" attribute for module block"]);
    }
}
