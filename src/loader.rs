//! Reads the blocks of configuration files into a module, reporting
//! everything that is wrong with them.

use crate::actions::{EVENTS, FAILURES};
use crate::config::*;
use crate::core::place;
use crate::decode::distance;
use crate::diag::{Diag, Diags};
use crate::early;
use crate::eval;
use crate::hcl::{self, Attr, Block, Body, Ek, Expr, Range, Step};
use crate::refs::{self, names, root_range, word, Address, Mode, Subject, STATIC};
use crate::registry::{provider_part, ProviderAddr};
use crate::typeexpr::{self, Defaults};
use crate::value::{go_quote, Str, Type, Value};
use crate::version::Constraint;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const BAD_NAME: &str = "A name must start with a letter or underscore and may contain only letters, digits, underscores, and dashes.";
const BOTH: &str = "Invalid combination of \"count\" and \"for_each\"";
const BOTH_DETAIL: &str = "The \"count\" and \"for_each\" meta-arguments are mutually-exclusive, only one should be used to be explicit about the number of resources to be created.";
const NO_DEPS: &str = "The depends_on argument may not be overridden.";
const VERSION_SYNTAX: &str = "This string does not use correct version constraint syntax.";

pub struct Loader<'a> {
    pub m: Module,
    pub diags: &'a mut Diags,
    /// Loading an override file, which amends earlier definitions.
    pub over: bool,
    /// Where the current override file configures state storage.
    storage: (Option<Range>, Option<Range>),
    storage_store: Option<Range>,
    /// Where providers were first required.
    required_at: Option<Range>,
    /// Whether an override file replaced the version requirements already.
    versions_replaced: bool,
}

/// Settings of a `lifecycle` block that were given at all.
#[derive(Default)]
struct Given {
    before: bool,
    prevent: bool,
}

/// Names files the way Terraform does: relative to the working directory.
pub(crate) fn display_name(p: &Path) -> String {
    p.strip_prefix(".").unwrap_or(p).display().to_string()
}

/// The whole argument, from its name to the end of its value.
pub fn whole(a: &Attr) -> Range {
    a.name_r.to(a.expr.r)
}

fn is_json(r: Range) -> bool {
    hcl::source(r.file).is_some_and(|s| s.name.ends_with(".json"))
}

fn is_quoted(e: &Expr) -> bool {
    let text = match &e.k {
        Ek::Template(_) => true,
        Ek::Lit(v) => v.as_str().is_some(),
        _ => false,
    };
    text && !is_json(e.r)
}

/// The names of a static reference. The JSON syntax writes them as strings.
fn traversal(e: &Expr) -> Option<(Str, Vec<Step>)> {
    match &e.k {
        Ek::Lit(v) if is_json(e.r) => names(&hcl::parse_expr(hcl::add_source("", v.as_str()?)).ok()?),
        _ => names(e),
    }
}

/// Whether a reference stands for one attribute of a well-known object.
fn is_part(steps: &[Step], name: &str) -> bool {
    matches!(steps, [Step::Attr(n, _)] if &**n == name)
}

/// The first name that is almost the one given.
fn similar<'n>(got: &str, known: impl IntoIterator<Item = &'n &'n str>) -> Option<&'n str> {
    known.into_iter().copied().find(|k| distance(got, k) < 3)
}

impl<'a> Loader<'a> {
    pub fn new(m: Module, diags: &'a mut Diags) -> Loader<'a> {
        Loader { m, diags, over: false, storage: (None, None), storage_store: None, required_at: None, versions_replaced: false }
    }
}

impl Loader<'_> {
    pub fn error_count(&self) -> usize {
        self.errors()
    }

    pub fn push(&mut self, d: Diag) {
        self.diags.push(d)
    }

    pub fn err(&mut self, s: &str, d: impl Into<String>, r: Range) {
        self.diags.push(Diag::error(s, d).at(r));
    }

    fn warn(&mut self, s: &str, d: &str, r: Range) {
        self.diags.push(Diag::warning(s, d).at(r));
    }

    fn errors(&self) -> usize {
        self.diags.iter().filter(|d| d.error).count()
    }

    pub fn file(&mut self, path: &Path) {
        let Some(body) = self.read(path) else { return };
        self.storage = (None, None);
        self.storage_store = None;
        self.versions_replaced = false;
        self.only(&body, &[], &["terraform", "required_providers", "provider", "variable", "locals", "output", "module", "resource", "data", "ephemeral", "action", "moved", "removed", "import", "check"]);
        // Data sources within checks give way to those outside.
        let (checks, rest): (Vec<_>, Vec<_>) = body.blocks.into_iter().partition(|b| &*b.ty == "check");
        for b in rest.into_iter().chain(checks) {
            self.block(b);
        }
    }

    /// Reads a file of either syntax, reporting what is wrong with it.
    pub fn read(&mut self, path: &Path) -> Option<Body> {
        let name = display_name(path);
        let text = match crate::snapshot::read(path).unwrap_or_else(|| std::fs::read(path)).map(String::from_utf8) {
            Ok(Ok(t)) => t,
            Ok(Err(_)) => {
                self.diags.push(Diag::error("Invalid character encoding", format!("The file {name} is not valid UTF-8.")));
                return None;
            }
            Err(e) => {
                self.diags.push(Diag::error("Failed to read file", format!("The configuration file {} could not be read: {e}.", go_quote(&name))));
                return None;
            }
        };
        let id = hcl::add_source(&name, &text);
        if name.ends_with(".json") {
            return json_body(id, &text).map_err(|e| {
                self.m.unparsed = true;
                self.diags.push(e.into())
            }).ok();
        }
        let (body, errs) = hcl::parse_loose(id);
        self.m.unparsed |= !errs.is_empty();
        self.diags.extend(errs.into_iter().map(Diag::from));
        Some(body)
    }

    // ---- Shapes of blocks ----

    /// Checks the number of labels, and that each is a usable name.
    pub fn labels(&mut self, b: &Block, want: &[&str]) -> bool {
        if b.labels.len() < want.len() {
            self.err(&format!("Missing {} for {}", want[b.labels.len()], b.ty), format!("All {} blocks must have {} labels ({}).", b.ty, want.len(), want.join(", ")), b.body.open);
            return false;
        }
        if let Some((_, r)) = b.labels.get(want.len()) {
            let msg = if want.is_empty() { format!("No labels are expected for {} blocks.", b.ty) } else { format!("Only {} labels ({}) are expected for {} blocks.", want.len(), want.join(", "), b.ty) };
            self.err(&format!("Extraneous label for {}", b.ty), msg, *r);
            return false;
        }
        for (i, (l, r)) in b.labels.iter().enumerate().filter(|(_, (l, _))| !hcl::valid_identifier(l)) {
            let what = match (&*b.ty, i) {
                ("variable" | "output", _) => format!("Invalid {} name", b.ty),
                ("module", _) => "Invalid module instance name".into(),
                ("resource", 0) => "Invalid resource type name".into(),
                ("resource", _) => "Invalid resource name".into(),
                ("data", 0) => "Invalid data source name".into(),
                ("data", _) => "Invalid data resource name".into(),
                ("ephemeral", 0) => "Invalid ephemeral resource type".into(),
                ("ephemeral", _) => "Invalid ephemeral resource name".into(),
                ("action", 0) => "Invalid action type name".into(),
                ("action", _) => "Invalid action name".into(),
                ("check", _) => "Invalid check block name".into(),
                ("run", _) => "Invalid run block name".into(),
                ("list", 1) => "Invalid list block name".into(),
                _ => continue,
            };
            let _ = l;
            // A list block is blamed as a whole.
            self.err(&what, BAD_NAME, if &*b.ty == "list" { b.header() } else { *r });
        }
        true
    }

    /// Reports anything in a body beyond the given arguments and blocks.
    pub fn only(&mut self, b: &Body, attrs: &[&str], blocks: &[&str]) {
        for a in b.attrs.iter().filter(|a| !attrs.contains(&&*a.name)) {
            let more = match similar(&a.name, attrs.iter().filter(|n| b.attr(n).is_none())) {
                Some(n) => format!(" Did you mean {}?", go_quote(n)),
                None if blocks.contains(&&*a.name) => format!(" Did you mean to define a block of type {}?", go_quote(&a.name)),
                None => String::new(),
            };
            self.err("Unsupported argument", format!("An argument named {} is not expected here.{more}", go_quote(&a.name)), a.name_r);
        }
        for x in b.blocks.iter().filter(|x| !blocks.contains(&&*x.ty)) {
            let more = match similar(&x.ty, blocks) {
                Some(n) => format!(" Did you mean {}?", go_quote(n)),
                None if attrs.contains(&&*x.ty) => format!(" Did you mean to define argument {}? If so, use the equals sign to assign it a value.", go_quote(&x.ty)),
                None => String::new(),
            };
            self.err("Unsupported block type", format!("Blocks of type {} are not expected here.{more}", go_quote(&x.ty)), x.ty_r);
        }
    }

    /// Reports arguments that must be there but are not.
    pub fn needs(&mut self, b: &Body, attrs: &[&str]) {
        for n in attrs.iter().filter(|n| b.attr(n).is_none()) {
            self.err("Missing required argument", format!("The argument {} is required, but no definition was found.", go_quote(n)), Range { end: b.open.start, ..b.open });
        }
    }

    /// Whether a body has arguments only, as it must.
    fn just_attributes(&mut self, b: &Body) -> bool {
        if let Some(x) = b.blocks.first() {
            self.err(&format!("Unexpected {} block", go_quote(&x.ty)), "Blocks are not allowed here.", x.ty_r);
        }
        b.blocks.is_empty()
    }

    fn reserved(&mut self, b: &Block, within: &str) {
        self.err(&format!("Reserved block type name in {within} block"), format!("The block type name {} is reserved for use by Terraform in a future version.", go_quote(&b.ty)), b.ty_r);
    }

    /// Takes the contents of an escaping block, of which there may be one.
    fn escape(&mut self, b: Block, seen: &mut Option<Range>, into: &mut Body, what: &str, within: &str) {
        let r = b.header();
        if let Some(first) = seen {
            return self.err("Duplicate escaping block", format!("The special block type \"_\" can be used to force particular arguments to be interpreted as {what} rather than as meta-arguments, but each {within} block can have only one such block. The first escaping block was at {}.", place(*first)), r);
        }
        *seen = Some(r);
        into.attrs.extend(b.body.attrs);
        into.blocks.extend(b.body.blocks);
    }

    // ---- Settings with fixed values ----

    /// Evaluates something that can only consist of literals.
    pub fn literal(&mut self, e: &Expr) -> Option<Value> {
        let before = self.errors();
        let mut calls = Vec::new();
        e.visit(&mut |x| {
            if let Ek::Call { .. } = x.k {
                calls.push(x.r);
            }
        });
        let inside = |r: Range, outer: &Range| outer.start <= r.start && r.end <= outer.end && *outer != r;
        for r in calls.iter().filter(|r| !calls.iter().any(|o| inside(**r, o))) {
            self.err("Function calls not allowed", "Functions may not be called here.", *r);
        }
        e.refs(&mut |root, _, r| {
            if !calls.iter().any(|c| inside(r, c)) {
                self.err("Variables not allowed", "Variables may not be used here.", root_range(root, r));
            }
        });
        if self.errors() > before {
            return None;
        }
        eval::eval(e, &Static).map_err(|d| self.diags.push(d.into())).ok()
    }

    fn constant(&mut self, e: &Expr, ty: &Type) -> Option<Value> {
        let bad = |l: &mut Self, m: &str| {
            l.err("Unsuitable value type", format!("Unsuitable value: {m}"), e.r);
            None
        };
        match self.literal(e) {
            None => bad(self, "value must be known"),
            Some(v) => match v.convert(ty) {
                Ok(v) if v.is_null() => bad(self, "null value is not allowed"),
                Ok(v) => Some(v),
                Err(m) => bad(self, &m),
            },
        }
    }

    pub fn flag(&mut self, b: &Body, name: &str, default: bool) -> bool {
        b.attr(name).and_then(|a| self.constant(&a.expr, &Type::Bool)).and_then(|v| v.as_bool()).unwrap_or(default)
    }

    pub fn string(&mut self, b: &Body, name: &str) -> Option<String> {
        self.constant(&b.attr(name)?.expr, &Type::Str)?.as_str().map(String::from)
    }

    fn version(&mut self, a: &Attr) -> Option<Constraint> {
        let v = self.literal(&a.expr)?;
        let Ok(v) = v.convert(&Type::Str) else {
            self.err("Invalid version constraint", format!("A string value is required for {}.", a.name), a.expr.r);
            return None;
        };
        let c = Constraint::parse(v.as_str()?);
        c.map_err(|_| self.err("Invalid version constraint", VERSION_SYNTAX, a.expr.r)).ok()
    }

    // ---- References ----

    /// Reads references and words in quotes, as the oldest versions wrote them.
    fn unquote(&mut self, e: &Expr, keyword: bool) -> Expr {
        let text = match &e.k {
            _ if !is_quoted(e) => return e.clone(),
            Ek::Lit(v) => v.as_str().unwrap_or("").to_string(),
            _ => return e.clone(),
        };
        // What is found lies one quote after the start of the expression.
        let real = |r: Range| Range { file: e.r.file, start: (e.r.start + 1 + r.start).min(e.r.end), end: (e.r.start + 1 + r.end).min(e.r.end) };
        let k = match hcl::parse_expr(hcl::add_source("", &text)) {
            Ok(x) => match names(&x) {
                Some((root, steps)) => Some(Ek::Ref(root, steps.into_iter().map(|s| match s {
                    Step::Attr(n, r) => Step::Attr(n, real(r)),
                    Step::Index(v, r) => Step::Index(v, real(r)),
                }).collect())),
                None => {
                    self.err("Invalid expression", STATIC, e.r);
                    None
                }
            },
            Err(x) => {
                self.err(&x.summary, x.detail.clone(), real(x.range));
                None
            }
        };
        if keyword {
            self.warn("Quoted keywords are deprecated", "In this context, keywords are expected literally rather than in quotes. Terraform 0.11 and earlier required quotes, but quoted keywords are now deprecated and will be removed in a future version of Terraform. Remove the quotes surrounding this keyword to silence this warning.", e.r);
        } else {
            self.warn("Quoted references are deprecated", "In this context, references are expected literally rather than in quotes. Terraform 0.11 and earlier required quotes, but quoted references are now deprecated and will be removed in a future version of Terraform. Remove the quotes surrounding this reference to silence this warning.", e.r);
        }
        k.map_or_else(|| e.clone(), |k| Expr { k, r: e.r })
    }

    fn list(&mut self, e: &Expr) -> Vec<Expr> {
        match &e.k {
            Ek::Tuple(es) => es.clone(),
            _ => {
                self.err("Invalid expression", "A static list expression is required.", e.r);
                Vec::new()
            }
        }
    }

    /// A list of static references, as used by `depends_on`.
    pub fn refs(&mut self, b: &Body, name: &str) -> Vec<Expr> {
        let Some(a) = b.attr(name) else { return Vec::new() };
        let mut out = Vec::new();
        for e in self.list(&a.expr) {
            let e = self.unquote(&e, false);
            match traversal(&e) {
                Some((root, _)) if &*root == "action" && name == "depends_on" => self.err("Invalid depends_on Action Reference", "The depends_on attribute cannot reference action blocks directly. You must reference a resource or data source instead.", e.r),
                Some((root, steps)) => out.push(Expr { k: Ek::Ref(root, steps), r: e.r }),
                None if is_quoted(&e) => {}
                None => self.err("Invalid expression", STATIC, e.r),
            }
        }
        out
    }

    pub(crate) fn local_name(&mut self, name: &str, r: Range) -> bool {
        let d = match provider_part(name) {
            Ok(n) if n == name => return true,
            Ok(n) => format!("Provider names must be normalized. Replace {} with {} to fix this error.", go_quote(name), go_quote(&n)),
            Err(m) => format!("{name} is an invalid provider local name: {m}"),
        };
        self.err("Invalid provider local name", d, r);
        false
    }

    /// A provider and possibly its alias, and where its name stands.
    pub fn provider(&mut self, e: &Expr, arg: &str) -> Option<(ProviderKey, Range)> {
        const BAD: &str = "Invalid provider configuration reference";
        let before = self.errors();
        let x = self.unquote(e, false);
        let Some((name, steps)) = traversal(&x).filter(|(_, s)| s.len() < 2) else {
            let d = if is_quoted(&x) { "A provider configuration reference must not be given in quotes.".into() } else { format!("The {arg} argument requires a provider type name, optionally followed by a period and then a configuration alias.") };
            self.err(BAD, d, e.r);
            return None;
        };
        let r = if is_quoted(e) { Range { start: e.r.start + 1, ..e.r } } else { e.r };
        let r = if is_json(e.r) { e.r } else { root_range(&name, r) };
        self.local_name(&name, r);
        if self.errors() > before {
            return None;
        }
        match steps.first() {
            None => Some(((name, None), r)),
            Some(Step::Attr(a, _)) => Some(((name, Some(a.clone())), r)),
            Some(Step::Index(_, at)) => {
                self.err(BAD, "Provider name must either stand alone or be followed by a period and then a configuration alias.", *at);
                None
            }
        }
    }

    /// Like `provider`, but also takes `name.alias[key]`, which picks one
    /// instance of a configuration that has `for_each`.
    fn keyed_provider(&mut self, e: &Expr, arg: &str) -> Option<(ProviderKey, Range, Option<Expr>)> {
        let written = match &e.k {
            Ek::Index(base, key) => Some(((**base).clone(), (**key).clone())),
            Ek::Ref(name, steps) => match steps.as_slice() {
                [alias @ Step::Attr(..), Step::Index(v, at)] => Some((Expr { k: Ek::Ref(name.clone(), vec![alias.clone()]), r: e.r }, Expr { k: Ek::Lit(v.clone()), r: *at })),
                _ => None,
            },
            _ => None,
        };
        match written {
            Some((base, key)) => {
                let (p, r) = self.provider(&base, arg)?;
                if p.1.is_none() {
                    self.err("Invalid provider configuration reference", "Only a provider configuration with an alias has instances to choose from.", key.r);
                    return None;
                }
                Some((p, r, Some(key)))
            }
            None => self.provider(e, arg).map(|(p, r)| (p, r, None)),
        }
    }

    fn count_and_each(&mut self, b: &Body, detail: &str) -> (Option<Expr>, Option<Expr>) {
        let (count, each) = (b.attr("count"), b.attr("for_each"));
        if let (Some(_), Some(a)) = (count, each) {
            self.err(BOTH, detail, a.name_r);
        }
        (count.map(|a| a.expr.clone()), each.map(|a| a.expr.clone()))
    }

    // ---- Conditions ----

    pub fn conditions(&mut self, b: &Body, kind: &str) -> Vec<Validation> {
        let mut out = Vec::new();
        for c in b.blocks.iter().filter(|c| &*c.ty == kind) {
            if self.over {
                self.err(&format!("Can't override {kind} blocks"), format!("Override files cannot override {} blocks.", go_quote(kind)), c.header());
                continue;
            }
            let before = self.errors();
            self.labels(c, &[]);
            self.only(&c.body, &["condition", "error_message"], &[]);
            self.needs(&c.body, &["condition", "error_message"]);
            if let Some(x) = c.body.attr("condition") {
                if !early::dynamic(&x.expr) {
                    self.err(&format!("Invalid {kind} expression"), "The condition expression must refer to at least one object from elsewhere in the configuration, or else its result would not be checking anything.", x.expr.r);
                }
            }
            if let (Some(x), Some(y), true) = (c.body.attr("condition"), c.body.attr("error_message"), self.errors() == before) {
                out.push(Validation { range: c.ty_r, cond: x.expr.clone(), message: y.expr.clone() });
            }
        }
        out
    }

    /// Conditions of a resource, which must not look at itself by name.
    fn own_conditions(&mut self, b: &Body, kind: &str, me: &Subject) -> Vec<Validation> {
        let over = self.over;
        for a in b.blocks.iter().filter(|c| &*c.ty == kind && !over).flat_map(|c| ["condition", "error_message"].map(|n| c.body.attr(n))).flatten() {
            let mut own = false;
            refs::all(&a.expr, &mut |x| own |= x.is_ok_and(|x| x.to == *me));
            if own {
                let Subject::Object(mode, ty, name) = me else { continue };
                self.err(&format!("Invalid reference in {kind}"), format!("Configuration for {}{ty}.{name} may not refer to itself.", mode.prefix()), a.expr.r);
            }
        }
        self.conditions(b, kind)
    }

    // ---- Top-level blocks ----

    pub fn block(&mut self, b: Block) {
        match &*b.ty {
            "terraform" => self.terraform(b),
            "required_providers" => self.err("Invalid required_providers block", "A \"required_providers\" block must be nested inside a \"terraform\" block.", b.ty_r),
            "locals" => self.locals(b),
            "variable" => {
                if self.labels(&b, &["name"]) {
                    let r = b.header();
                    self.variable(b, r)
                }
            }
            "output" => {
                if self.labels(&b, &["name"]) {
                    self.output(b)
                }
            }
            "provider" => {
                if self.labels(&b, &["name"]) {
                    self.provider_block(b)
                }
            }
            "resource" | "data" | "ephemeral" => {
                if self.labels(&b, &["type", "name"]) {
                    let mode = match &*b.ty {
                        "data" => Mode::Data,
                        "ephemeral" => Mode::Ephemeral,
                        _ => Mode::Managed,
                    };
                    let key = (b.labels[0].0.clone(), b.labels[1].0.clone());
                    let (res, given) = self.resource(b, mode, false);
                    self.add_resource(mode, key, res, given);
                }
            }
            "action" => {
                if self.labels(&b, &["type", "name"]) {
                    self.action(b)
                }
            }
            "module" => {
                if self.labels(&b, &["name"]) {
                    self.call(b)
                }
            }
            "moved" => self.moved(b),
            "removed" => self.removed(b),
            "import" => self.import(b),
            "check" => {
                if self.labels(&b, &["name"]) {
                    self.check(b)
                }
            }
            _ => {}
        }
    }

    fn terraform(&mut self, b: Block) {
        self.labels(&b, &[]);
        let mut blocks = vec!["backend", "cloud", "required_providers", "provider_meta"];
        if cfg!(feature = "experiments") {
            blocks.push("state_store");
        }
        self.only(&b.body, &["required_version", "experiments", "language"], &blocks);
        if let Some(a) = b.body.attr("required_version") {
            if let Some(c) = self.version(a) {
                if self.over && !std::mem::replace(&mut self.versions_replaced, true) {
                    self.m.core.clear();
                }
                self.m.core.push((c, whole(a)));
            }
        }
        self.features(&b.body);
        for c in b.body.blocks {
            let r = c.header();
            match &*c.ty {
                "backend" => {
                    if self.labels(&c, &["type"]) {
                        self.backend(c, r)
                    }
                }
                "state_store" if cfg!(feature = "experiments") => {
                    if self.labels(&c, &["type"]) {
                        self.state_store(c, r)
                    }
                }
                "cloud" => {
                    if self.labels(&c, &[]) {
                        self.cloud(c, r)
                    }
                }
                "required_providers" => {
                    if !self.labels(&c, &[]) {
                        continue;
                    }
                    if let (Some(at), false) = (self.required_at, self.over) {
                        self.err("Duplicate required providers configuration", format!("A module may have only one required providers configuration. The required providers were previously configured at {}.", place(at)), r);
                    } else if self.just_attributes(&c.body) {
                        self.required_at = self.required_at.or(Some(r).filter(|_| !self.over));
                        c.body.attrs.iter().for_each(|a| self.requirement(a));
                    }
                }
                "provider_meta" => {
                    if self.labels(&c, &["provider"]) && self.just_attributes(&c.body) {
                        self.provider_meta(c, r)
                    }
                }
                _ => {}
            }
        }
    }

    fn backend(&mut self, c: Block, r: Range) {
        if self.over {
            if let Some(at) = self.storage.0 {
                return self.err("Duplicate backend configuration", format!("Each override file may have only one backend configuration. A backend was previously configured at {}.", place(at)), r);
            }
            self.storage.0 = Some(r);
            self.m.cloud = None;
        } else if let Some(old) = &self.m.backend {
            let at = place(old.header());
            return self.err("Duplicate 'backend' configuration block", format!("A module may have only one 'backend' configuration block. The backend was previously configured at {at}."), r);
        }
        self.m.backend = Some(c);
        self.one_storage();
    }

    fn cloud(&mut self, c: Block, r: Range) {
        let old = if self.over { self.storage.1.replace(r) } else { self.m.cloud.as_ref().map(Block::header) };
        if let Some(at) = old {
            return self.err("Duplicate HCP Terraform configurations", format!("A module may have only one 'cloud' block configuring HCP Terraform or Terraform Enterprise. The 'cloud' block was previously configured at {}.", place(at)), r);
        }
        if self.over {
            self.m.backend = None;
        }
        self.m.cloud = Some(c);
        self.one_storage();
    }

    fn state_store(&mut self, c: Block, r: Range) {
        let providers: Vec<&Block> = c.body.blocks.iter().filter(|b| &*b.ty == "provider").collect();
        let wrong = match providers.as_slice() {
            [] => Some(("Missing provider block", "A 'provider' block is required in 'state_store' blocks", c.body.open)),
            [p] => match p.body.attr("alias") {
                Some(a) => Some(("Unexpected provider alias", "Aliases are disallowed in the 'provider' block in the 'state_store' block", a.expr.r)),
                None if p.labels.is_empty() => Some(("Missing type for provider", "All provider blocks must have 1 labels (type).", p.body.open)),
                None => None,
            },
            [_, second, ..] => Some(("Duplicate provider block", "Only one 'provider' block should be present in a 'state_store' block", second.header())),
        };
        if let Some((summary, detail, at)) = wrong {
            return self.err(summary, detail, at);
        }
        if let Some(old) = self.m.state_store.as_ref().filter(|_| !self.over) {
            let at = place(old.header());
            return self.err("Duplicate 'state_store' configuration block", format!("A module may have only one 'state_store' configuration block. The state_store was previously configured at {at}."), r);
        }
        if self.over {
            if let Some(at) = self.storage_store {
                let at = place(at);
                return self.err("Duplicate state storage configuration", format!("Each override file may have only one state storage configuration. A state storage was previously configured at {at}."), r);
            }
            self.storage_store = Some(r);
            (self.m.backend, self.m.cloud) = (None, None);
        }
        self.m.state_store = Some(c);
        self.one_storage();
    }

    fn one_storage(&mut self) {
        if let (Some(b), Some(s)) = (&self.m.backend, &self.m.state_store) {
            let (b, s) = (b.header(), s.header());
            return self.err("Conflicting 'state_store' and 'backend' configuration blocks are present", format!("A module may declare either one 'state_store' block OR one 'backend' block when configuring state storage. A 'state_store' block is configured at {}; a 'backend' is configured at {}. Remove one of these blocks.", place(s), place(b)), b);
        }
        if let (Some(c), Some(s)) = (&self.m.cloud, &self.m.state_store) {
            let (c, s) = (c.header(), s.header());
            return self.err("Conflicting 'cloud' and 'state_store' configuration blocks are present", format!("A module may declare either one 'cloud' block OR one 'state_store' block for configuring state storage. A 'cloud' block is configured at {}; a 'state_store' is configured at {}. Remove the 'state_store' block to configure HCP Terraform or Terraform Enterprise.", place(c), place(s)), s);
        }
        if let (Some(b), Some(c)) = (&self.m.backend, &self.m.cloud) {
            let (b, c) = (b.header(), c.header());
            self.err("Conflicting 'cloud' and 'backend' configuration blocks are present", format!("A module may declare either one 'cloud' block OR one 'backend' block for configuring state storage. The 'cloud' block is configured at {}; a 'backend' is configured at {}. Remove the 'backend' block to configure HCP Terraform or Terraform Enterprise.", place(c), place(b)), b);
        }
    }

    /// Checks the language edition and the experiments a module asks for.
    fn features(&mut self, b: &Body) {
        if let Some(a) = b.attr("language") {
            match word(&a.expr) {
                Some(k) if &*k == "TF2021" => {}
                Some(k) => self.err("Unsupported language edition", format!("Terraform v{VERSION} only supports language edition TF2021. This module requires a {} version of Terraform CLI.", if &*k > "TF2021" { "newer" } else { "different" }), a.expr.r),
                None => self.err("Invalid language edition", format!("The language argument expects a bare language edition keyword. Terraform {VERSION} supports only language edition TF2021, which is the default."), a.expr.r),
            }
        }
        if let Some(a) = b.attr("experiments") {
            self.err("Module uses experimental features", "Experimental features are intended only for gathering early feedback on new language designs, and so are available only in alpha releases of Terraform.", a.name_r);
        }
    }

    fn requirement(&mut self, a: &Attr) {
        self.m.later.retain(|l| l.name != a.name);
        let Ek::Object(items) = &a.expr.k else {
            if early::dynamic(&a.expr) || !matches!(&a.expr.k, Ek::Lit(_) | Ek::Neg(_) | Ek::Paren(_)) {
                if self.local_name(&a.name, a.expr.r) {
                    self.err("Invalid required_providers object", "required_providers entries must be strings or objects.", a.expr.r);
                }
                return;
            }
            return self.required(a);
        };
        // Settings that depend on constants wait until those are known.
        let wait = items.iter().any(|(k, v)| matches!(word(k).as_deref(), Some("source" | "version")) && early::dynamic(v));
        if wait { self.m.later.push(a.clone()) } else { self.required(a) }
    }

    /// One provider requirement without anything left to evaluate.
    pub fn required(&mut self, a: &Attr) {
        let before = self.errors();
        let mut found = (None, None);
        let mut aliases = Vec::new();
        match &a.expr.k {
            Ek::Object(items) => {
                if !self.local_name(&a.name, a.expr.r) {
                    return;
                }
                for (k, v) in items {
                    let key = word(k).or_else(|| match &k.k { Ek::Lit(l) => l.as_str().map(Str::from), _ => None });
                    match key.as_deref() {
                        Some("source") => found.0 = self.setting(v, "provider source").map(|x| (x, v.r)),
                        Some("version") => found.1 = self.setting(v, "provider version").map(|x| (x, v.r)),
                        Some("configuration_aliases") => {
                            for x in self.list(v) {
                                match traversal(&x) {
                                    None => self.err("Invalid expression", STATIC, x.r),
                                    Some((_, s)) if s.len() > 1 || matches!(s.first(), Some(Step::Index(..))) => self.err("Invalid configuration_aliases value", "Configuration aliases can only contain references to local provider configuration names in the format of provider.alias", v.r),
                                    Some((n, _)) if n != a.name => self.err("Invalid configuration_aliases value", format!("Configuration aliases must be prefixed with the provider name. Expected {}, but found {}.", go_quote(&a.name), go_quote(&n)), v.r),
                                    Some((n, s)) => aliases.push((n, s.into_iter().find_map(|s| match s { Step::Attr(al, _) => Some(al), _ => None }), x.r)),
                                }
                            }
                        }
                        None if matches!(k.k, Ek::Lit(_)) => self.err("Invalid Attribute", "Invalid attribute value for provider requirement: a string is required.", k.r),
                        None if self.literal(k).is_none() => {}
                        _ => {
                            self.err("Invalid required_providers object", "required_providers objects can only contain \"version\", \"source\" and \"configuration_aliases\" attributes. To configure a provider, use a \"provider\" block.", k.r);
                            break;
                        }
                    }
                }
            }
            _ => match self.literal(&a.expr).map(|v| v.convert(&Type::Str)) {
                Some(Ok(v)) => found.1 = v.as_str().map(|s| (s.to_string(), a.expr.r)),
                Some(Err(_)) => self.err("Invalid version constraint", format!("A string value is required for {}.", a.name), a.expr.r),
                None => {}
            },
        }
        let addr = match found.0 {
            Some((s, r)) => ProviderAddr::source(&s).map_err(|(s, d)| self.err(&s, d, r)).ok(),
            None => match provider_part(&a.name) {
                Ok(n) => Some(Module::default().provider_addr(&n)),
                Err(m) => {
                    self.err("Invalid provider name", m, a.expr.r);
                    None
                }
            },
        };
        let c = found.1.and_then(|(v, r)| Constraint::parse(&v).map_err(|_| self.err("Invalid version constraint", VERSION_SYNTAX, r)).ok());
        if let (Some(addr), true) = (addr, self.errors() == before) {
            self.m.expects.retain(|x| x.0 != a.name);
            self.m.expects.extend(aliases.into_iter().filter(|x| x.1.is_some()));
            self.m.required.insert(a.name.clone(), (addr, c));
            self.m.required_r.insert(a.name.clone(), a.expr.r);
        }
    }

    /// Text needed before anything is installed.
    fn setting(&mut self, e: &Expr, what: &str) -> Option<String> {
        let v = self.literal(e)?;
        match v.convert(&Type::Str) {
            Ok(v) if v.is_null() && what == "provider version" => None,
            Ok(v) if v.is_null() => {
                self.err(&format!("Unsuitable {what}"), "Unsuitable value: null value is not allowed.", e.r);
                None
            }
            Ok(v) => v.as_str().map(String::from),
            Err(m) => {
                self.err(&format!("Unsuitable {what}"), format!("Unsuitable value: {m}"), e.r);
                None
            }
        }
    }

    fn provider_meta(&mut self, c: Block, r: Range) {
        let name = c.labels[0].0.clone();
        for a in &c.body.attrs {
            self.literal(&a.expr);
        }
        if !self.local_name(&name, r) || self.over {
            return;
        }
        if let Some((_, _, at)) = self.m.metas.iter().find(|x| x.0 == name) {
            let at = place(*at);
            return self.err("Duplicate provider_meta block", format!("A provider_meta block for provider {} was already declared at {at}. Providers may only have one provider_meta block per module.", go_quote(&name)), r);
        }
        self.m.metas.push((name, c.body, r));
    }

    fn locals(&mut self, b: Block) {
        self.labels(&b, &[]);
        self.just_attributes(&b.body);
        for a in b.body.attrs {
            if !hcl::valid_identifier(&a.name) {
                self.err("Invalid local value name", BAD_NAME, a.name_r);
            }
            let r = whole(&a);
            match self.m.locals.get(&a.name) {
                Some(old) if !self.over => {
                    let at = place(whole(old));
                    self.err("Duplicate local value definition", format!("A local value named {} was already defined at {at}. Local value names must be unique within a module.", go_quote(&a.name)), r);
                }
                None if self.over => {
                    self.err("Missing base local value definition to override", format!("There is no local value named {}. An override file can only override a local value that was already defined in a primary configuration file.", go_quote(&a.name)), r);
                    continue;
                }
                _ => {}
            }
            self.m.locals.insert(a.name.clone(), a);
        }
    }

    /// The type of a variable, for which very old forms get their own errors.
    fn variable_type(&mut self, e: &Expr) -> (Type, Defaults) {
        if is_quoted(e) {
            let old = |t: &str, more: &str| format!("Terraform 0.11 and earlier required type constraints to be given in quotes, but that form is now deprecated and will be removed in a future version of Terraform. Remove the quotes around \"{t}\"{more}.");
            if let Some(v) = self.literal(e) {
                match v.as_str() {
                    Some("string") => self.err("Invalid quoted type constraints", old("string", ""), e.r),
                    Some("list") => self.err("Invalid quoted type constraints", old("list", " and write list(string) instead to explicitly indicate that the list elements are strings"), e.r),
                    Some("map") => self.err("Invalid quoted type constraints", old("map", " and write map(string) instead to explicitly indicate that the map elements are strings"), e.r),
                    _ => self.err("Invalid legacy variable type hint", "To provide a full type expression, remove the surrounding quotes and give the type expression directly.", e.r),
                }
            }
            return (Type::Dyn, Defaults::default());
        }
        match word(e).as_deref() {
            Some("list") => (Type::list(Type::Dyn), Defaults::default()),
            Some("map") => (Type::map(Type::Dyn), Defaults::default()),
            _ => {
                let before = self.diags.len();
                let t = typeexpr::parse(e, self.diags);
                if self.diags.len() > before { (Type::Dyn, Defaults::default()) } else { t }
            }
        }
    }

    pub fn variable(&mut self, b: Block, r: Range) {
        let name = b.labels[0].0.clone();
        self.only(&b.body, &["description", "default", "type", "sensitive", "ephemeral", "nullable", "deprecated", "const"], &["validation"]);
        if matches!(&*name, "source" | "version" | "count" | "for_each" | "depends_on" | "providers" | "ignore_nested_deprecations" | "_" | "lifecycle" | "locals" | "provider") {
            self.err("Invalid variable name", format!("The variable name {} is reserved due to its special meaning inside module blocks.", go_quote(&name)), b.labels[0].1);
        }
        // Without a type, or with a primitive one, text is taken literally.
        let literal = b.body.attr("type").map(|a| !matches!(word(&a.expr).as_deref(), Some("list" | "map")) && (is_quoted(&a.expr) || matches!(word(&a.expr).as_deref(), Some("string" | "number" | "bool"))));
        let given_ty = b.body.attr("type").map(|a| self.variable_type(&a.expr));
        let nullable = b.body.attr("nullable").map(|_| self.flag(&b.body, "nullable", false));
        let mut given = None;
        if let Some(a) = b.body.attr("default") {
            let v = self.literal(&a.expr).unwrap_or(Value::unknown(Type::Dyn));
            // An override file that gives no type is checked against the
            // type it overrides further down.
            let v = match &given_ty {
                None => v,
                Some((ty, defaults)) => defaults.apply(&v).convert(ty).unwrap_or_else(|m| {
                    self.err("Invalid default value for variable", format!("This default value is not compatible with the variable's type constraint: {m}."), a.expr.r);
                    Value::unknown(Type::Dyn)
                }),
            };
            if nullable == Some(false) && v.is_null() {
                self.err("Invalid default value for variable", "A null default value is not valid when nullable=false.", a.expr.r);
            }
            given = Some(v);
        }
        let validations = self.conditions(&b.body, "validation");
        let over = self.over;
        for c in b.body.blocks.iter().filter(|c| &*c.ty == "validation" && !over) {
            let Some(c) = c.body.attr("condition") else { continue };
            let mut own = false;
            refs::all(&c.expr, &mut |x| own |= matches!(x, Ok(x) if x.to == Subject::Part("var", name.clone())));
            if !own {
                self.err("Invalid variable validation condition", format!("The condition for variable {} must refer to var.{name} in order to test incoming values.", go_quote(&name)), c.expr.r);
            }
        }
        let (mut flags, body) = ([false; 3], &b.body);
        for (f, n) in flags.iter_mut().zip(["sensitive", "ephemeral", "const"]) {
            *f = self.flag(body, n, false);
        }
        for (on, what) in [(flags[0], "sensitive"), (flags[1], "ephemeral")] {
            if flags[2] && on {
                self.err(&format!("Const variable cannot be {what}"), format!("A variable that is marked as \"const\" cannot also be marked as \"{what}\"."), r);
            }
        }
        let (description, deprecated) = (self.string(body, "description"), self.string(body, "deprecated"));
        let deprecated_r = body.attr("deprecated").map_or(r, |a| Range { end: a.expr.r.end, ..a.name_r });
        let old = self.m.vars.get(&name);
        if !self.over {
            if let Some(o) = old {
                let at = place(o.range);
                self.err("Duplicate variable declaration", format!("A variable named {} was already declared at {at}. Variable names must be unique within a module.", go_quote(&name)), r);
            }
            let (ty, defaults) = given_ty.unwrap_or((Type::Dyn, Defaults::default()));
            let v = Variable {
                name: name.clone(), ty, literal: literal.unwrap_or(true), defaults, default: given, sensitive: flags[0], ephemeral: flags[1], constant: flags[2], deprecated, deprecated_r,
                nullable: nullable.unwrap_or(true), description: description.unwrap_or_default(), validations, range: r,
            };
            self.m.vars.insert(name, v);
            return;
        }
        let Some(mut v) = old.cloned() else {
            return self.err("Missing base variable declaration to override", format!("There is no variable named {}. An override file can only override a variable that was already declared in a primary configuration file.", go_quote(&name)), r);
        };
        let set = |n: &str| body.attr(n).is_some();
        v.sensitive = if set("sensitive") { flags[0] } else { v.sensitive };
        v.ephemeral = if set("ephemeral") { flags[1] } else { v.ephemeral };
        v.constant = if set("const") { flags[2] } else { v.constant };
        v.nullable = nullable.unwrap_or(v.nullable);
        v.literal = literal.unwrap_or(v.literal);
        v.description = description.unwrap_or(v.description);
        let told = match (given_ty.is_some(), given.is_some()) {
            (true, false) => "Overriding this variable's type constraint has made its default value invalid",
            (false, true) => "The overridden default value for this variable is not compatible with the variable's type constraint",
            _ => "This variable's default value is not compatible with its type constraint",
        };
        if let Some((ty, defaults)) = given_ty {
            (v.ty, v.defaults) = (ty, defaults);
        }
        if let Some(d) = given.or(v.default.take()) {
            match v.defaults.apply(&d).convert(&v.ty) {
                Ok(d) => v.default = Some(d),
                Err(m) => self.err("Invalid default value for variable", format!("{told}: {m}."), r),
            }
            if !v.nullable && v.default.as_ref().is_some_and(Value::is_null) {
                self.err("Invalid default value for variable", "A null default value is not valid when nullable=false.", r);
            }
        }
        self.m.vars.insert(name, v);
    }

    fn output(&mut self, b: Block) {
        let r = b.header();
        let name = b.labels[0].0.clone();
        self.only(&b.body, &["description", "value", "depends_on", "sensitive", "ephemeral", "deprecated", "type"], &["precondition", "postcondition"]);
        if !self.over {
            self.needs(&b.body, &["value"]);
        }
        let ty = b.body.attr("type").map(|a| typeexpr::parse(&a.expr, self.diags));
        let (sensitive, ephemeral) = (self.flag(&b.body, "sensitive", false), self.flag(&b.body, "ephemeral", false));
        let (deprecated, description) = (self.string(&b.body, "deprecated"), self.string(&b.body, "description"));
        let depends_on = self.refs(&b.body, "depends_on");
        let preconditions = self.conditions(&b.body, "precondition");
        for p in b.body.blocks.iter().filter(|p| &*p.ty == "postcondition") {
            self.err("Postconditions are not allowed", "Output values can only have preconditions, not postconditions.", p.ty_r);
        }
        let expr = b.body.attr("value").map(|a| a.expr.clone());
        if self.over {
            let Some(o) = self.m.outputs.get_mut(&name) else {
                return self.err("Missing base output definition to override", format!("There is no output named {}. An override file can only override an output that was already defined in a primary configuration file.", go_quote(&name)), r);
            };
            let set = |n: &str| b.body.attr(n).is_some();
            o.expr = expr.unwrap_or_else(|| o.expr.clone());
            o.sensitive = if set("sensitive") { sensitive } else { o.sensitive };
            o.ephemeral = if set("ephemeral") { ephemeral } else { o.ephemeral };
            o.ty = ty.or(o.ty.take());
            // Neither a deprecation nor an empty description is taken over.
            if let Some(d) = description.filter(|d| !d.is_empty()) {
                o.description = d;
            }
            return self.no_deps(&depends_on);
        }
        if let Some(old) = self.m.outputs.get(&name) {
            let at = place(old.range);
            self.err("Duplicate output definition", format!("An output named {} was already defined at {at}. Output names must be unique within a module.", go_quote(&name)), r);
        }
        let expr = expr.unwrap_or(Expr { k: Ek::Lit(Value::null(Type::Dyn)), r });
        self.m.outputs.insert(name, Output { expr, sensitive, ephemeral, deprecated, ty, description: description.unwrap_or_default(), depends_on, preconditions, range: r });
    }

    fn no_deps(&mut self, deps: &[Expr]) {
        if let Some(d) = deps.first() {
            self.err("Unsupported override", NO_DEPS, d.r);
        }
    }

    fn provider_block(&mut self, b: Block) {
        let r = b.header();
        let name = b.labels[0].0.clone();
        if !self.local_name(&name, r) {
            return;
        }
        let alias = self.string(&b.body, "alias").map(|a| Str::from(a.as_str()));
        if let (Some(_), false) = (b.body.attr("alias"), alias.as_deref().is_some_and(hcl::valid_identifier)) {
            self.diags.push(Diag::error("Invalid provider configuration alias", format!("An alias must be a valid name. {BAD_NAME}")));
        }
        let versioned = b.body.attr("version").is_some_and(|a| {
            self.warn("Version constraints inside provider configuration blocks are deprecated", "Terraform 0.13 and earlier allowed provider version constraints inside the provider configuration block, but that is now deprecated and will be removed in a future version of Terraform. To silence this warning, move the provider version constraint into the required_providers block.", a.expr.r);
            let c = self.version(a);
            let some = c.is_some();
            self.m.old_versions.extend(c.map(|c| (name.clone(), c)));
            some
        });
        // Only a configuration with an alias can be repeated.
        let for_each = b.body.attr("for_each").filter(|_| alias.as_ref().is_some_and(|a| !a.is_empty())).map(|a| a.expr.clone());
        for a in b.body.attrs.iter().filter(|a| matches!(&*a.name, "count" | "depends_on" | "source") || (&*a.name == "for_each" && for_each.is_none())) {
            self.err("Reserved argument name in provider block", format!("The provider argument name {} is reserved for use by Terraform in a future version.", go_quote(&a.name)), a.name_r);
        }
        let mut body = b.body;
        body.attrs.retain(|a| !matches!(&*a.name, "alias" | "version" | "count" | "depends_on" | "for_each" | "source"));
        let mut seen = None;
        for x in std::mem::take(&mut body.blocks) {
            match &*x.ty {
                "_" => self.escape(x, &mut seen, &mut body, "provider-specific", "provider"),
                "lifecycle" | "locals" => self.reserved(&x, "provider"),
                _ => body.blocks.push(x),
            }
        }
        let key = (name.clone(), alias.filter(|a| !a.is_empty()));
        match (self.m.providers.get_mut(&key), &key.1) {
            (Some(p), _) if self.over => {
                p.versioned |= versioned;
                return merge_body(&mut p.body, body);
            }
            (None, Some(a)) if self.over => {
                return self.err("Missing base provider configuration for override", format!("There is no {name} provider configuration with the alias {}. An override file can only override an aliased provider configuration that was already defined in a primary configuration file.", go_quote(a)), r);
            }
            (Some(p), a) => {
                let at = place(p.range);
                let d = match a {
                    Some(a) => format!("A provider configuration for {} with alias {} was already given at {at}. Each configuration for the same provider must have a distinct alias.", go_quote(&name), go_quote(a)),
                    None => format!("A default (non-aliased) provider configuration for {} was already given at {at}. If multiple configurations are required, set the \"alias\" argument for alternative configurations.", go_quote(&name)),
                };
                return self.err("Duplicate provider configuration", d, r);
            }
            _ => {}
        }
        self.m.providers.insert(key, ProviderConf { for_each, body, test: false, versioned, range: r });
    }

    // ---- Resources ----

    fn resource(&mut self, b: Block, mode: Mode, nested: bool) -> (Resource, Given) {
        let r = b.header();
        let me = Subject::Object(mode, b.labels[0].0.clone(), b.labels[1].0.clone());
        let mut res = Resource::bare(r);
        let mut given = Given::default();
        let mut body = b.body;
        if nested {
            for a in body.attrs.iter().filter(|a| matches!(&*a.name, "count" | "for_each")) {
                self.err(&format!("Invalid {} attribute", go_quote(&a.name)), "The \"count\" and \"for_each\" meta-arguments are not supported within nested data blocks.", a.name_r);
            }
        } else {
            (res.count, res.for_each) = self.count_and_each(&body, BOTH_DETAIL);
        }
        if let Some((p, _, key)) = body.attr("provider").and_then(|a| self.keyed_provider(&a.expr, "provider")) {
            (res.provider, res.provider_key) = (Some(p), key);
        }
        res.depends_on = self.refs(&body, "depends_on");
        body.attrs.retain(|a| !matches!(&*a.name, "count" | "for_each" | "provider" | "depends_on"));
        let (mut lifecycle, mut escaped): (Option<Range>, Option<Range>) = (None, None);
        for x in std::mem::take(&mut body.blocks) {
            let at = x.header();
            match &*x.ty {
                "lifecycle" => {
                    self.labels(&x, &[]);
                    if nested {
                        self.err("Invalid lifecycle block", "Nested data blocks do not support \"lifecycle\" blocks as the lifecycle is managed by the containing block.", at);
                    }
                    if let Some(first) = lifecycle {
                        self.err("Duplicate lifecycle block", format!("This resource already has a lifecycle block at {}.", place(first)), at);
                        continue;
                    }
                    lifecycle = Some(at);
                    given = self.lifecycle(&x.body, &mut res, mode, &me);
                }
                "connection" if mode == Mode::Managed => {
                    self.labels(&x, &[]);
                    if let Some((_, first)) = &res.connection {
                        let first = place(*first);
                        self.err("Duplicate connection block", format!("This resource already has a connection block at {first}."), at);
                        continue;
                    }
                    res.connection = Some((x.body, at));
                }
                "provisioner" if mode == Mode::Managed => {
                    if self.labels(&x, &["type"]) {
                        res.provisioners.extend(self.provisioner(x));
                    }
                }
                "locals" => self.reserved(&x, match mode { Mode::Data => "data", Mode::Ephemeral => "ephemeral", _ => "resource" }),
                "_" => self.escape(x, &mut escaped, &mut body, "resource-type-specific", if mode == Mode::Managed { "resource" } else { "data" }),
                _ => body.blocks.push(x),
            }
        }
        res.body = body;
        self.connect(&mut res);
        (res, given)
    }

    /// Gives every provisioner its connection settings.
    fn connect(&mut self, res: &mut Resource) {
        if let (Some((c, _)), true) = (&res.connection, res.provisioners.iter().any(|p| p.on_destroy)) {
            self.only_self(c);
        }
        for p in &mut res.provisioners {
            p.conn = match (&res.connection, &p.own) {
                (Some((base, r)), Some((own, _))) => {
                    let mut base = base.clone();
                    merge_body(&mut base, own.clone());
                    Some((base, *r))
                }
                (a, b) => b.clone().or(a.clone()),
            };
        }
    }

    fn add_resource(&mut self, mode: Mode, key: (Str, Str), res: Resource, given: Given) {
        let (word, noun) = match mode {
            Mode::Data => ("data", "data resource"),
            Mode::Ephemeral => ("ephemeral", "ephemeral resource"),
            _ => ("resource", "resource"),
        };
        let (ty, name) = key.clone();
        let r = res.range;
        let rkey = ResKey { data: mode == Mode::Data, ty: ty.clone(), name: name.clone() };
        let old = if mode == Mode::Ephemeral { self.m.ephemerals.get_mut(&key) } else { self.m.resources.get_mut(&rkey) };
        match (old, self.over) {
            (Some(old), false) => {
                let at = place(old.range);
                self.err(&format!("Duplicate {word} {} configuration", go_quote(&ty)), format!("A {ty} {noun} named {} was already declared at {at}. Resource names must be unique per type in each module.", go_quote(&name)), r);
            }
            // Overrides of ephemeral resources are dropped without a word.
            (_, true) if mode == Mode::Ephemeral => {}
            (None, true) => {
                let block = if mode == Mode::Managed { "resource" } else { word };
                self.err(&format!("Missing {noun} to override"), format!("There is no {ty} {noun} named {}. An override file can only override a {block} block defined in a primary configuration file.", go_quote(&name)), r);
            }
            (Some(old), true) => {
                merge_body(&mut old.body, res.body);
                old.count = res.count.or(old.count.take());
                old.for_each = res.for_each.or(old.for_each.take());
                old.enabled = res.enabled.or(old.enabled.take());
                old.provider = res.provider.or(old.provider.take());
                old.connection = res.connection.or(old.connection.take());
                if given.before {
                    old.create_before_destroy = res.create_before_destroy;
                }
                if given.prevent {
                    old.prevent_destroy = res.prevent_destroy;
                    old.prevent_if = res.prevent_if;
                }
                if !res.ignore.is_empty() {
                    old.ignore = res.ignore;
                }
                old.ignore_all |= res.ignore_all;
                if !res.provisioners.is_empty() {
                    old.provisioners = res.provisioners;
                }
                if !res.triggers.is_empty() {
                    old.triggers = res.triggers;
                }
                let mut whole = std::mem::replace(old, Resource::bare(r));
                self.connect(&mut whole);
                if let Some(o) = self.m.resources.get_mut(&rkey) {
                    *o = whole;
                }
                self.no_deps(&res.depends_on);
            }
            (None, false) if mode == Mode::Ephemeral => drop(self.m.ephemerals.insert(key, res)),
            (None, false) => drop(self.m.resources.insert(rkey, res)),
        }
    }

    fn lifecycle(&mut self, b: &Body, res: &mut Resource, mode: Mode, me: &Subject) -> Given {
        self.only(b, &["create_before_destroy", "prevent_destroy", "ignore_changes", "replace_triggered_by", "destroy", "enabled"], &["precondition", "postcondition", "action_trigger"]);
        if let Some(a) = b.attr("enabled") {
            if res.count.is_some() || res.for_each.is_some() {
                self.err("Invalid combination of \"enabled\" and repetition", "The lifecycle argument enabled cannot be used together with count or for_each.".to_string(), a.name_r);
            } else {
                res.enabled = Some(a.expr.clone());
            }
        }
        res.pre = self.own_conditions(b, "precondition", me);
        res.post = self.own_conditions(b, "postcondition", me);
        let triggers = b.blocks.iter().filter(|b| &*b.ty == "action_trigger");
        if mode != Mode::Managed {
            let kind = if mode == Mode::Data { "data" } else { "ephemeral" };
            for a in b.attrs.iter().filter(|a| matches!(&*a.name, "create_before_destroy" | "prevent_destroy" | "ignore_changes" | "replace_triggered_by" | "destroy")) {
                self.err(&format!("Invalid {kind} resource lifecycle argument"), format!("The lifecycle argument {} is defined only for managed resources (\"resource\" blocks), and is not valid for {kind} resources.", go_quote(&a.name)), a.name_r);
            }
            for t in triggers {
                self.err(&format!("Invalid {kind} resource lifecycle nested block"), format!("The lifecycle nested block {} is defined only for managed resources (\"resource\" blocks), and is not valid for {kind} resources.", go_quote(&t.ty)), t.ty_r);
            }
            return Given::default();
        }
        for t in triggers {
            let t = self.trigger(t);
            res.triggers.push(t);
        }
        res.create_before_destroy = self.flag(b, "create_before_destroy", false);
        res.prevent_if = b.attr("prevent_destroy").map(|a| &a.expr).filter(|e| {
            let mut named = false;
            e.refs(&mut |root, _, _| named |= matches!(&**root, "var" | "local"));
            named
        }).cloned();
        res.prevent_destroy = res.prevent_if.is_none() && self.flag(b, "prevent_destroy", false);
        res.forget = !self.flag(b, "destroy", true);
        if let Some(a) = b.attr("replace_triggered_by") {
            res.triggered_by = self.list(&a.expr);
            // Once one is wrong, the official program leaves out the rest.
            let _ = res.triggered_by.iter().all(|e| {
                let before = self.diags.len();
                self.replacement(e);
                self.diags.len() == before
            });
        }
        if let Some(a) = b.attr("ignore_changes") {
            self.ignored(&a.expr, res);
        }
        let set = |n: &str| b.attr(n).is_some();
        Given { before: set("create_before_destroy"), prevent: set("prevent_destroy") }
    }

    fn ignored(&mut self, e: &Expr, res: &mut Resource) {
        if word(e).as_deref() == Some("all") {
            res.ignore_all = true;
            return;
        }
        let mut star = None;
        for x in self.list(e) {
            if matches!(&x.k, Ek::Lit(v) if v.as_str() == Some("*")) {
                res.ignore_all = true;
                star = Some(x.r);
                self.err("Invalid ignore_changes wildcard", "The [\"*\"] form of ignore_changes wildcard is was deprecated and is now invalid. Use \"ignore_changes = all\" to ignore changes to all attributes.", e.r);
                continue;
            }
            let x = self.unquote(&x, false);
            match traversal(&x) {
                Some((root, steps)) => {
                    use crate::render::PStep;
                    let more = steps.into_iter().map(|s| match s {
                        Step::Attr(n, _) => PStep::Attr(n),
                        Step::Index(v, _) => PStep::Index(v),
                    });
                    res.ignore.push(std::iter::once(PStep::Attr(root)).chain(more).collect());
                    res.ignore_r.push(x.r);
                }
                None if is_quoted(&x) => {}
                None => self.err("Invalid expression", STATIC, x.r),
            }
        }
        if let (Some(r), false) = (star, res.ignore.is_empty()) {
            self.err("Invalid ignore_changes ruleset", "Cannot mix wildcard string \"*\" with non-wildcard references.", r);
        }
    }

    /// Checks one entry of `replace_triggered_by`.
    fn replacement(&mut self, e: &Expr) {
        const BAD: &str = "Invalid replace_triggered_by expression";
        let (mut found, mut broken, mut own) = (Vec::new(), false, 0);
        refs::all(e, &mut |x| match x.map(|x| x.to) {
            Err(d) => {
                broken = true;
                found.push(d.at(e.r));
            }
            Ok(Subject::Object(..)) => own += 1,
            Ok(Subject::Part("each", n)) if &*n == "key" => {}
            Ok(Subject::Part("count", n)) if &*n == "index" => {}
            Ok(Subject::Part("each", _)) => found.push(Diag::error("Invalid each reference in replace_triggered_by expression", "Only each.key may be used in replace_triggered_by.").at(e.r)),
            Ok(Subject::Part("count", _)) => found.push(Diag::error("Invalid count reference in replace_triggered_by expression", "Only count.index may be used in replace_triggered_by.").at(e.r)),
            Ok(_) => found.push(Diag::error("Invalid reference in replace_triggered_by expression", "Only resources, count.index, and each.key may be used in replace_triggered_by.").at(e.r)),
        });
        self.diags.extend(found);
        match own {
            _ if broken => {}
            0 => self.err(BAD, "Missing resource reference in replace_triggered_by expression.", e.r),
            1 => {}
            _ => self.err(BAD, "Multiple resource references in replace_triggered_by expression.", e.r),
        }
    }

    /// While something is destroyed, nothing else can be relied on.
    fn only_self(&mut self, b: &Body) {
        for a in &b.attrs {
            let mut bad = 0;
            a.expr.refs(&mut |root, steps, _| {
                bad += !match &**root {
                    "self" | "path" | "terraform" => true,
                    "count" => is_part(steps, "index"),
                    "each" => is_part(steps, "key"),
                    _ => false,
                } as usize;
            });
            for _ in 0..bad {
                self.err("Invalid reference from destroy provisioner", "Destroy-time provisioners and their connection configurations may only reference attributes of the related resource, via 'self', 'count.index', or 'each.key'.\n\nReferences to other resources during the destroy phase can cause dependency cycles and interact poorly with create_before_destroy.", a.expr.r);
            }
        }
    }

    fn provisioner(&mut self, l: Block) -> Option<Provisioner> {
        let range = l.header();
        let (ty, ty_r) = l.labels[0].clone();
        if matches!(&*ty, "chef" | "habitat" | "puppet" | "salt-masterless") {
            self.err(&format!("The \"{ty}\" provisioner has been removed"), format!("The \"{ty}\" provisioner was deprecated in Terraform 0.13.4 has been removed from Terraform. Visit https://learn.hashicorp.com/collections/terraform/provision for alternatives to using provisioners that are a better fit for the Terraform workflow."), ty_r);
            return None;
        }
        let mut p = Provisioner { ty, body: l.body, conn: None, own: None, on_destroy: false, continue_on_failure: false, range };
        if let Some(a) = p.body.attr("when") {
            let e = self.unquote(&a.expr, true);
            match word(&e).as_deref() {
                Some("create") => {}
                Some("destroy") => p.on_destroy = true,
                _ => self.err("Invalid \"when\" keyword", "The \"when\" argument requires one of the following keywords: create or destroy.", e.r),
            }
        }
        if let Some(a) = p.body.attr("on_failure") {
            let e = self.unquote(&a.expr, true);
            match word(&e).as_deref() {
                Some("continue") => p.continue_on_failure = true,
                Some("fail") => {}
                _ => self.err("Invalid \"on_failure\" keyword", "The \"on_failure\" argument requires one of the following keywords: continue or fail.", e.r),
            }
        }
        p.body.attrs.retain(|a| !matches!(&*a.name, "when" | "on_failure"));
        if p.on_destroy {
            self.only_self(&p.body);
        }
        let mut escaped = None;
        for x in std::mem::take(&mut p.body.blocks) {
            let at = x.header();
            match &*x.ty {
                "_" => self.escape(x, &mut escaped, &mut p.body, "provisioner-typpe-specific", "provisioner"),
                "connection" => {
                    if let Some((_, first)) = &p.own {
                        let first = place(*first);
                        self.err("Duplicate connection block", format!("This provisioner already has a connection block at {first}."), at);
                        continue;
                    }
                    if p.on_destroy {
                        self.only_self(&x.body);
                    }
                    p.own = Some((x.body, at));
                }
                "lifecycle" => self.reserved(&x, "provisioner"),
                _ => p.body.blocks.push(x),
            }
        }
        Some(p)
    }

    fn trigger(&mut self, b: &Block) -> Trigger {
        let r = b.header();
        self.labels(b, &[]);
        self.only(&b.body, &["events", "condition", "actions", "on_failure"], &[]);
        self.needs(&b.body, &["events", "actions"]);
        let mut t = Trigger { cond: b.body.attr("condition").map(|a| a.expr.clone()), events: Vec::new(), actions: Vec::new(), on_failure: OnFailure::Halt };
        let key = |e: &Expr| traversal(e).filter(|(_, s)| s.is_empty()).map_or(Str::from(""), |(n, _)| n);
        for e in b.body.attr("events").map_or(Vec::new(), |a| self.list(&a.expr)) {
            let w = key(&e);
            match EVENTS.iter().find(|x| *x.1 == *w) {
                None => self.err(&format!("Invalid \"event\" value {w}"), "The \"event\" argument supports the following values: before_create, after_create, before_update, after_update, before_destroy, after_destroy.", e.r),
                Some(x) if t.events.contains(&x.0) => self.err(&format!("Duplicate {} event", go_quote(&w)), "The event is already defined in this action_trigger block.", e.r),
                Some(x) => t.events.push(x.0),
            }
        }
        for e in b.body.attr("actions").map_or(Vec::new(), |a| self.list(&a.expr)) {
            let e = match &e.k {
                Ek::Lit(_) if is_json(e.r) => traversal(&e).map_or(e.clone(), |(n, s)| Expr { k: Ek::Ref(n, s), r: e.r }),
                _ => e,
            };
            let (mut found, mut own, mut wrong) = (Vec::new(), 0, None);
            refs::all(&e, &mut |x| match x.map(|x| x.to) {
                Err(d) => found.push(d.at(e.r)),
                Ok(Subject::Action(..)) => own += 1,
                Ok(Subject::Part("count" | "each", _)) => {}
                Ok(Subject::Module(_)) if wrong.is_none() => wrong = Some(("Invalid reference to action outside this module", "Actions can only be referenced in the module they are declared in.")),
                Ok(_) if wrong.is_none() => wrong = Some(("Invalid action argument inside action_triggers", "action_triggers.actions must only refer to actions in the current module, count.index, or each.key.")),
                Ok(_) => {}
            });
            if found.is_empty() {
                let bad = wrong.or(match own {
                    0 => Some(("No actions specified", "At least one action must be specified for an action_trigger.")),
                    1 => None,
                    _ => Some(("Invalid action expression", "Multiple action references in actions expression.")),
                });
                found.extend(bad.map(|(s, d)| Diag::error(s, d).at(e.r)));
            }
            t.actions.push(e);
            if !found.is_empty() {
                self.diags.extend(found);
                break;
            }
        }
        if let Some(a) = b.body.attr("on_failure") {
            let w = key(&a.expr);
            match FAILURES.iter().find(|f| *f.1 == *w) {
                Some(f) => t.on_failure = f.0,
                None => self.err("Invalid \"on_failure\" keyword", "The \"on_failure\" argument requires one of the following keywords: halt, taint or continue.", a.expr.r),
            }
        }
        if t.actions.is_empty() {
            self.err("No actions specified", "At least one action must be specified for an action_trigger.", r);
        }
        if t.events.is_empty() {
            self.err("No events specified", "At least one event must be specified for an action_trigger.", r);
        }
        t
    }

    fn action(&mut self, b: Block) {
        let r = b.header();
        let key = (b.labels[0].0.clone(), b.labels[1].0.clone());
        self.only(&b.body, &["count", "for_each", "provider"], &["config"]);
        let (count, for_each) = self.count_and_each(&b.body, "The \"count\" and \"for_each\" meta-arguments are mutually-exclusive, only one should be used.");
        let provider = b.body.attr("provider").and_then(|a| self.provider(&a.expr, "provider")).map(|p| p.0);
        if let Some(extra) = b.body.blocks.iter().filter(|b| &*b.ty == "config").nth(1) {
            return self.err("Duplicate config block", "An action must contain only one nested \"config\" block.", extra.header());
        }
        let mut res = Resource { count, for_each, provider, ..Resource::bare(r) };
        res.body = Body { attrs: Vec::new(), ..b.body };
        match self.m.actions.get_mut(&key) {
            Some(old) if self.over => {
                match (old.body.blocks.first_mut(), res.body.blocks.pop()) {
                    (Some(a), Some(b)) => merge_body(&mut a.body, b.body),
                    (None, Some(b)) => old.body.blocks.push(b),
                    _ => {}
                }
                old.count = res.count.or(old.count.take());
                old.for_each = res.for_each.or(old.for_each.take());
                old.provider = res.provider.or(old.provider.take());
            }
            None if self.over => self.err("Missing resource to override", format!("There is no action named {}. An override file can only override a resource block defined in a primary configuration file.", go_quote(&key.1)), r),
            Some(old) => {
                let at = place(old.range);
                self.err(&format!("Duplicate action {} configuration", go_quote(&key.0)), format!("An action named {} was already declared at {at}. Resource names must be unique per type in each module.", go_quote(&key.1)), r);
            }
            None => drop(self.m.actions.insert(key, res)),
        }
    }

    pub fn list_block(&mut self, b: Block) {
        let r = b.header();
        if !self.labels(&b, &["type", "name"]) {
            return;
        }
        let ((ty, ty_r), name) = (b.labels[0].clone(), b.labels[1].0.clone());
        let get = |n: &str| b.body.attr(n).map(|a| a.expr.clone());
        let (count, for_each) = self.count_and_each(&b.body, "The \"count\" and \"for_each\" meta-arguments are mutually-exclusive.");
        let mut res = Resource { count, for_each, ..Resource::bare(r) };
        match get("provider") {
            Some(e) => res.provider = self.provider(&e, "provider").map(|p| p.0),
            None => self.err("Missing \"provider\" attribute", "You must specify a provider attribute when defining a list block.", r),
        }
        self.only(&b.body, &["count", "for_each", "provider", "include_resource", "limit"], &["config"]);
        for extra in b.body.blocks.iter().filter(|b| &*b.ty == "config").skip(1) {
            self.err("Duplicate config block", "A list block must contain only one nested \"config\" block.", extra.header());
        }
        if let Some(old) = self.m.lists.iter().find(|l| l.ty == ty && l.name == name) {
            let at = place(old.res.range);
            return self.err("Duplicate \"list\" block names", format!("This query file already has a list block named {ty}.{name} defined at {at}."), r);
        }
        let (limit, include) = (get("limit"), get("include_resource"));
        res.body = Body { attrs: Vec::new(), ..b.body };
        self.m.lists.push(List { ty, ty_r, name, res, limit, include });
    }

    // ---- Modules ----

    fn call(&mut self, b: Block) {
        const HUSH: &str = "ignore_nested_deprecations";
        let r = b.header();
        let name = b.labels[0].0.clone();
        if !self.over {
            self.needs(&b.body, &["source"]);
        }
        let mut c = Call { source: String::new(), source_r: r, version: None, version_r: r, dynamic: (None, None), child: 0, stray: Vec::new(), provider_keys: Default::default(), args: Vec::new(), count: None, for_each: None, depends_on: Vec::new(), hush: false, providers: BTreeMap::new(), passed: Vec::new(), range: r };
        if let Some(a) = b.body.attr("source") {
            c.source_r = a.expr.r;
            if early::dynamic(&a.expr) { c.dynamic.0 = Some(a.expr.clone()) } else { c.source = self.setting(&a.expr, "module source").unwrap_or_default() }
        }
        if let Some(a) = b.body.attr("version") {
            c.version_r = a.expr.r;
            if early::dynamic(&a.expr) {
                c.dynamic.1 = Some(a.expr.clone());
            } else {
                c.version = self.setting(&a.expr, "provider version");
            }
        }
        (c.count, c.for_each) = self.count_and_each(&b.body, BOTH_DETAIL);
        c.depends_on = self.refs(&b.body, "depends_on");
        if let Some(a) = b.body.attr("providers") {
            self.passed(&a.expr, &mut c);
        }
        if let Some(a) = b.body.attr(HUSH) {
            match eval::eval(&a.expr, &Static) {
                Ok(v) if v.as_bool().is_some() => c.hush = v.as_bool() == Some(true),
                Ok(v) => self.err("Invalid type for ignore_nested_deprecations", format!("The value for ignore_nested_deprecations must be a boolean (true or false), but the given value has type {}.", v.ty.friendly()), a.expr.r),
                Err(_) => self.err("Invalid value for ignore_nested_deprecations", "The value for ignore_nested_deprecations must be a static boolean (true or false).", a.expr.r),
            }
        }
        let mut body = b.body;
        body.attrs.retain(|a| !matches!(&*a.name, "source" | "version" | "count" | "for_each" | "depends_on" | "providers" | HUSH));
        let mut seen = None;
        for x in std::mem::take(&mut body.blocks) {
            match &*x.ty {
                "_" => self.escape(x, &mut seen, &mut body, "module input variables", "module"),
                "lifecycle" | "locals" | "provider" => self.reserved(&x, "module"),
                _ => body.blocks.push(x),
            }
        }
        c.stray = body.blocks.iter().map(|b| (b.ty.clone(), b.ty_r)).collect();
        c.args = body.attrs;
        if self.over {
            let Some(old) = self.m.calls.get_mut(&name) else {
                return self.err("Missing module call to override", format!("There is no module call named {}. An override file can only override a module call that was defined in a primary configuration file.", go_quote(&name)), r);
            };
            if !c.source.is_empty() || c.dynamic.0.is_some() {
                (old.source, old.source_r, old.dynamic.0) = (c.source, c.source_r, c.dynamic.0);
            }
            if c.version.is_some() || c.dynamic.1.is_some() {
                (old.version, old.version_r, old.dynamic.1) = (c.version, c.version_r, c.dynamic.1);
            }
            old.count = c.count.or(old.count.take());
            old.for_each = c.for_each.or(old.for_each.take());
            for a in c.args {
                old.args.retain(|o| o.name != a.name);
                old.args.push(a);
            }
            if !c.providers.is_empty() {
                (old.providers, old.passed) = (c.providers, c.passed);
            }
            return self.no_deps(&c.depends_on);
        }
        if let Some(old) = self.m.calls.get(&name) {
            let at = place(old.range);
            self.err("Duplicate module call", format!("A module call named {} was already defined at {at}. Module calls must have unique names within a module.", go_quote(&name)), r);
        }
        self.m.calls.insert(name, c);
    }

    /// Provider configurations handed to a module.
    fn passed(&mut self, e: &Expr, c: &mut Call) {
        let Ek::Object(items) = &e.k else {
            return self.err("Invalid expression", "A static map expression is required.", e.r);
        };
        let mut seen: Vec<(ProviderKey, Range)> = Vec::new();
        for (k, v) in items {
            let (Some((child, child_r)), Some((parent, parent_r, key))) = (self.provider(k, "providers"), self.keyed_provider(v, "providers")) else { continue };
            c.provider_keys.extend(key.map(|key| (child.clone(), key)));
            if let Some((_, at)) = seen.iter().find(|s| s.0 == child) {
                let at = place(*at);
                self.err("Duplicate provider address", format!("A provider configuration was already passed to {} at {at}. Each child provider configuration can be assigned only once.", key_text(&child)), v.r);
                continue;
            }
            seen.push((child.clone(), k.r.to(v.r)));
            c.providers.insert(child.clone(), parent.clone());
            c.passed.push(Passed { child, child_r, parent, parent_r });
        }
    }

    // ---- Moves ----

    /// A static address in an argument, with where it stands.
    fn target(&mut self, b: &Body, name: &str, plain: bool) -> Option<(Address, Range)> {
        let a = b.attr(name)?;
        let Some((root, steps)) = traversal(&a.expr) else {
            self.err("Invalid expression", STATIC, a.expr.r);
            return None;
        };
        refs::address(&root, &steps, a.expr.r, plain).map_err(|d| self.diags.push(d)).ok().map(|t| (t, a.expr.r))
    }

    fn moved(&mut self, b: Block) {
        let r = b.header();
        self.labels(&b, &[]);
        self.only(&b.body, &["from", "to"], &[]);
        self.needs(&b.body, &["from", "to"]);
        let (from, to) = (self.target(&b.body, "from", false), self.target(&b.body, "to", false));
        if self.over {
            return self.err("Cannot override 'moved' blocks", "Records of moved objects can appear only in normal files, not in override files.", r);
        }
        if let (Some((from, _)), Some((to, _))) = (from, to) {
            if from.res.is_some() != to.res.is_some() {
                return self.err("Invalid \"moved\" addresses", "The \"from\" and \"to\" addresses must either both refer to resources or both refer to modules.", r);
            }
            self.m.moved.push(Moved { from: from.to_string(), to: to.to_string(), range: r });
        }
    }

    fn removed(&mut self, b: Block) {
        let r = b.header();
        self.labels(&b, &[]);
        self.only(&b.body, &["from"], &["lifecycle", "connection", "provisioner"]);
        self.needs(&b.body, &["from"]);
        let from = self.target(&b.body, "from", true);
        if let Some((Address { res: Some((Mode::Data, ..)), .. }, at)) = &from {
            self.err("Data source address not allowed", "Data sources are never destroyed, so they are not valid targets of removed blocks. To remove the data source from state, remove the data source block from configuration.", *at);
        }
        let managed = matches!(&from, Some((Address { res: Some((Mode::Managed, ..)), .. }, _)));
        let mut res = Resource::bare(r);
        let mut destroy = true;
        for x in b.body.blocks {
            let at = x.header();
            match &*x.ty {
                "lifecycle" => {
                    self.labels(&x, &[]);
                    self.only(&x.body, &["destroy"], &[]);
                    destroy = self.flag(&x.body, "destroy", destroy);
                }
                "connection" => {
                    if !managed {
                        self.err("Invalid connection block", "Provisioner connection configuration is valid only when a removed block targets a managed resource.", at);
                    } else if let Some((_, first)) = &res.connection {
                        let first = place(*first);
                        self.err("Duplicate connection block", format!("This \"removed\" block already has a connection block at {first}."), at);
                    } else {
                        res.connection = Some((x.body, at));
                    }
                }
                "provisioner" => {
                    if !managed {
                        self.err("Invalid provisioner block", "Provisioners are valid only when a removed block targets a managed resource.", at);
                    } else if self.labels(&x, &["type"]) {
                        let p = self.provisioner(x);
                        if p.as_ref().is_some_and(|p| !p.on_destroy) {
                            self.err("Invalid provisioner block", "Only destroy-time provisioners are valid in \"removed\" blocks. To declare a destroy-time provisioner, use:\n    when = destroy", at);
                        }
                        res.provisioners.extend(p);
                    }
                }
                _ => {}
            }
        }
        self.connect(&mut res);
        if let (Some((from, _)), false) = (from, self.over) {
            self.m.removed.push(Removed { from: from.to_string(), destroy, provisioners: res.provisioners, range: r });
        }
    }

    fn import(&mut self, b: Block) {
        let r = b.header();
        let before = self.errors();
        self.labels(&b, &[]);
        let b = &b.body;
        self.only(b, &["provider", "for_each", "id", "to", "identity"], &[]);
        self.needs(b, &["to"]);
        if self.over {
            return self.err("Cannot override 'import' blocks", "Import blocks can appear only in normal files, not in override files.", r);
        }
        let get = |n: &str| b.attr(n).map(|a| a.expr.clone());
        let mut to = None;
        if let Some(a) = b.attr("to") {
            if self.errors() > before {
                return;
            }
            let e = match &a.expr.k {
                Ek::Lit(_) if is_json(a.expr.r) => traversal(&a.expr).map_or(a.expr.clone(), |(n, s)| Expr { k: Ek::Ref(n, s), r: a.expr.r }),
                _ => a.expr.clone(),
            };
            match self.import_target(&e) {
                Some(t) if t.1.is_some() => to = Some((e, t.0, t.1)),
                _ => self.err("Invalid import address", "Only managed resources can be imported.", whole(a)),
            }
        }
        let mut provider = None;
        let mut provider_r = r;
        if let Some(p) = b.attr("provider") {
            provider_r = whole(p);
            if to.as_ref().is_some_and(|t| !t.1.is_empty()) {
                self.err("Invalid import provider argument", "The provider argument can only be specified in import blocks that will generate configuration.\n\nUse the providers argument within the module block to configure providers for all resources within a module, including imported resources.", provider_r);
            }
            provider = self.provider(&p.expr, "provider").map(|p| p.0);
        }
        let (id, identity) = (get("id"), get("identity"));
        match (&id, &identity) {
            (None, None) => self.err("Invalid import block", "At least one of 'id' or 'identity' must be specified.", r),
            (Some(_), Some(_)) => self.err("Invalid import block", "Only one of 'id' or 'identity' can be specified.", r),
            _ => {}
        }
        let Some((to, module, Some(res))) = to else { return };
        let keyed = crate::imports::target(&to).is_some_and(|t| t.2);
        let me = address(&to);
        if let Some(old) = self.m.imports.iter().find(|i| me.is_some() && address(&i.to) == me) {
            let at = place(old.range);
            let name = go_quote(&module.iter().map(|m| format!("module.{m}.")).chain([res.to_string()]).collect::<String>());
            self.err(&format!("Duplicate import configuration for {name}"), format!("An import block for the resource {name} was already declared at {at}. A resource can have only one import block."), to.r);
        }
        self.m.imports.push(Import { to, module, res, keyed, id, identity, for_each: get("for_each"), provider, provider_r, range: r });
    }

    /// The module and managed resource an import goes to. Instance keys may be
    /// computed, so they are left out.
    fn import_target(&mut self, e: &Expr) -> Option<(Vec<Str>, Option<ResKey>)> {
        fn flat(e: &Expr) -> Option<(Str, Vec<Step>)> {
            match &e.k {
                Ek::Index(b, _) => flat(b),
                Ek::Rel(b, s) if !matches!(b.k, Ek::Lit(_)) => {
                    let (n, mut all) = flat(b)?;
                    all.extend(s.iter().cloned());
                    Some((n, all))
                }
                _ => names(e),
            }
        }
        let Some((root, steps)) = flat(e) else {
            self.err("Invalid expression", STATIC, e.r);
            return None;
        };
        let a = refs::address(&root, &steps, e.r, false).map_err(|d| self.diags.push(d)).ok()?;
        let module = a.module.into_iter().map(|m| m.0).collect();
        match a.res {
            None => {
                self.err("Invalid address", "A resource instance address is required here. The module path must be followed by a resource instance specification.", e.r);
                None
            }
            Some((Mode::Managed, ty, name, _)) => Some((module, Some(ResKey { data: false, ty, name }))),
            Some(_) => Some((module, None)),
        }
    }

    // ---- Checks ----

    fn check(&mut self, b: Block) {
        let r = b.header();
        let name = b.labels[0].0.clone();
        if self.over {
            return self.err("Can't override check blocks", "Override files cannot override check blocks.", r);
        }
        self.only(&b.body, &[], &["data", "assert"]);
        let asserts = self.conditions(&b.body, "assert");
        if asserts.is_empty() {
            self.err("Zero assert blocks", "Check blocks must have at least one assert block.", r);
        }
        let mut data: Option<(ResKey, Resource)> = None;
        for d in b.body.blocks.into_iter().filter(|d| &*d.ty == "data") {
            let before = self.errors();
            if !self.labels(&d, &["type", "name"]) {
                continue;
            }
            if let Some((_, first)) = &data {
                let at = place(first.range);
                self.err("Multiple data resource blocks", format!("This check block already has a data resource defined at {at}."), d.header());
                continue;
            }
            let key = ResKey { data: true, ty: d.labels[0].0.clone(), name: d.labels[1].0.clone() };
            let res = self.resource(d, Mode::Data, true).0;
            if self.errors() == before {
                data = Some((key, res));
            }
        }
        let key = data.as_ref().map(|d| d.0.clone());
        if let Some((key, res)) = data {
            if let Some(old) = self.m.resources.get(&key) {
                let at = place(old.range);
                return self.err(&format!("Duplicate data {} configuration", go_quote(&key.ty)), format!("A {} data resource named {} was already declared at {at}. Resource names must be unique per type in each module, including within check blocks.", key.ty, go_quote(&key.name)), res.range);
            }
            self.m.resources.insert(key, res);
        }
        if let Some(old) = self.m.checks.iter().find(|c| c.name == name) {
            let at = place(old.range);
            return self.err(&format!("Duplicate check {} configuration", go_quote(&name)), format!("A check block named {} was already declared at {at}. Check blocks must be unique within each module.", go_quote(&name)), r);
        }
        self.m.checks.push(Check { name, data: key, asserts, range: r });
    }
}

/// How a provider configuration is referred to, like `aws.west`.
pub fn key_text(k: &ProviderKey) -> String {
    k.1.as_ref().map_or(k.0.to_string(), |a| format!("{}.{a}", k.0))
}

pub fn merge_body(old: &mut Body, new: Body) {
    for a in new.attrs {
        old.attrs.retain(|o| o.name != a.name);
        old.attrs.push(a);
    }
    let kind = |b: &Block| match b.labels.first() {
        Some((l, _)) if &*b.ty == "dynamic" => l.clone(),
        _ => b.ty.clone(),
    };
    let kinds: BTreeSet<Str> = new.blocks.iter().map(kind).collect();
    old.blocks.retain(|b| !kinds.contains(&kind(b)));
    old.blocks.extend(new.blocks);
}
