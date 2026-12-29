//! Reading stack configurations: every `.tfcomponent.hcl` file of the main
//! stack and of the stacks embedded in it.

use super::addr::{self, StackPath};
use super::source::{Final, Source};
use crate::diag::{Diag, Diags};
use crate::hcl::{self, Block, Body, Ek, Expr, Range, Step};
use crate::loader::Loader;
use crate::registry::ProviderAddr;
use crate::rpcapi::bundle::Bundle;
use crate::typeexpr::Defaults;
use crate::value::{go_quote, Str, Type, Value};
use crate::version::{Constraint, Version};
use std::collections::BTreeMap;

const MAX_NESTING: usize = 20;
const BAD_NAME: &str = "Names must be valid identifiers: beginning with a letter or underscore, followed by zero or more letters, digits, or underscores.";
const EDITION: &str = "TFStack2023";

/// A provider configuration's local name and alias.
pub type Local = (String, String);

/// Where a module or embedded stack comes from.
#[derive(Clone, Debug)]
pub struct From {
    pub source: Source,
    pub versions: Constraint,
    pub source_r: Range,
    /// Filled in once the whole stack has been read.
    pub resolved: Option<Final>,
}

#[derive(Clone, Debug)]
pub struct Component {
    pub name: String,
    pub from: From,
    pub for_each: Option<Expr>,
    pub inputs: Option<Expr>,
    pub providers: Vec<(Local, Expr)>,
    pub depends_on: Vec<Expr>,
    pub decl: Range,
}

#[derive(Clone, Debug)]
pub struct Embedded {
    pub name: String,
    pub from: From,
    pub for_each: Option<Expr>,
    pub inputs: Option<Expr>,
    pub depends_on: Vec<Expr>,
    pub decl: Range,
}

/// One step of a `from` address and the expression that picks its instance.
#[derive(Clone, Debug)]
pub struct Target {
    pub name: String,
    pub index: Option<Expr>,
}

#[derive(Clone, Debug)]
pub struct Removed {
    pub stacks: Vec<Target>,
    pub component: Option<Target>,
    pub from: From,
    pub for_each: Option<Expr>,
    pub providers: Vec<(Local, Expr)>,
    pub inputs: Option<Expr>,
    pub destroy: bool,
    pub decl: Range,
}

impl Removed {
    pub fn stack_path(&self) -> StackPath {
        self.stacks.iter().map(|t| t.name.clone()).collect()
    }
}

#[derive(Clone, Debug)]
pub struct Rule {
    pub condition: Expr,
    pub message: Expr,
    pub decl: Range,
}

#[derive(Clone, Debug)]
pub struct TypeSpec {
    pub expr: Expr,
    pub ty: Type,
    pub defaults: Defaults,
}

#[derive(Clone, Debug)]
pub struct Variable {
    pub name: String,
    pub ty: Option<TypeSpec>,
    pub default: Option<Value>,
    pub description: String,
    pub sensitive: bool,
    pub ephemeral: bool,
    pub validations: Vec<Rule>,
    pub decl: Range,
}

#[derive(Clone, Debug)]
pub struct Output {
    pub name: String,
    pub ty: Option<TypeSpec>,
    pub value: Option<Expr>,
    pub sensitive: bool,
    pub ephemeral: bool,
    pub decl: Range,
}

#[derive(Clone, Debug)]
pub struct LocalValue {
    pub name: String,
    pub value: Expr,
    pub decl: Range,
}

#[derive(Clone, Debug)]
pub struct Requirement {
    pub local: String,
    pub provider: ProviderAddr,
    pub versions: Constraint,
    pub decl: Option<Range>,
}

#[derive(Clone, Debug)]
pub struct Requirements {
    pub list: BTreeMap<String, Requirement>,
    pub decl: Option<Range>,
}

#[derive(Clone, Debug)]
pub struct ProviderConfig {
    pub local: Local,
    pub provider: Option<ProviderAddr>,
    pub for_each: Option<Expr>,
    pub config: Option<Body>,
    pub decl: Range,
}

#[derive(Default)]
pub struct Stack {
    pub components: BTreeMap<String, Component>,
    pub embedded: BTreeMap<String, Embedded>,
    pub variables: BTreeMap<String, Variable>,
    pub locals: BTreeMap<String, LocalValue>,
    pub outputs: BTreeMap<String, Output>,
    pub required: Option<Requirements>,
    pub providers: BTreeMap<Local, ProviderConfig>,
    /// Keyed by the address of the removed component, and of the stack.
    pub removed_components: BTreeMap<String, Vec<Removed>>,
    pub removed_stacks: BTreeMap<String, Vec<Removed>>,
}

pub struct Node {
    pub source: Final,
    pub stack: Stack,
    pub children: BTreeMap<String, Node>,
}

/// `file:line,column-column`, as HCL writes a range.
pub(super) fn at(r: Range) -> String {
    let Some(s) = hcl::source(r.file) else { return String::new() };
    let (l1, c1) = hcl::line_col(&s.text, r.start);
    let (l2, c2) = hcl::line_col(&s.text, r.end);
    if l1 == l2 { format!("{}:{l1},{c1}-{c2}", s.name) } else { format!("{}:{l1},{c1}-{l2},{c2}", s.name) }
}

/// Checks the labels of a block and that each is a name.
fn named(l: &mut Loader, b: &Block, want: &[&str], what: &str) -> bool {
    if !l.labels(b, want) {
        return false;
    }
    match b.labels.iter().find(|(n, _)| !hcl::valid_identifier(n)) {
        Some((_, r)) => {
            l.err(what, BAD_NAME, *r);
            false
        }
        None => true,
    }
}

/// Checks a body against its schema; false if decoding should not go on.
fn schema(l: &mut Loader, b: &Body, attrs: &[&str], required: &[&str], blocks: &[&str]) -> bool {
    let before = l.error_count();
    l.only(b, attrs, blocks);
    l.needs(b, required);
    l.error_count() == before
}

fn expr_of(b: &Body, name: &str) -> Option<Expr> {
    b.attr(name).map(|a| a.expr.clone())
}

/// The `source` and `version` arguments.
fn from(l: &mut Loader, b: &Body) -> Option<From> {
    let before = l.error_count();
    let attr = b.attr("source")?;
    let text = l.string(b, "source")?;
    let source = match Source::parse(&text) {
        Ok(s) => s,
        Err(e) => {
            l.err("Invalid source address", format!("Cannot parse {} as a source address: {e}.", go_quote(&text)), attr.expr.r);
            return None;
        }
    };
    let mut versions = Constraint::default();
    if source.takes_version() {
        let Some(v) = b.attr("version") else {
            l.err("Missing required version constraints", "The specified source address requires version constraints specified in a separate \"version\" argument.", attr.expr.r);
            return None;
        };
        let text = l.string(b, "version")?;
        match Constraint::parse(&text) {
            Ok(c) => versions = c,
            Err(e) => {
                l.err("Invalid version constraints", format!("Cannot parse {} as source package version constraints: {e}.", go_quote(&text)), v.expr.r);
                return None;
            }
        }
    } else if let Some(v) = b.attr("version") {
        l.err("Unsupported version constraints", "The specified source address does not support version constraints.", v.name_r.to(v.expr.r));
        return None;
    }
    (l.error_count() == before).then(|| From { source, versions, source_r: attr.name_r.to(attr.expr.r), resolved: None })
}

fn providers(l: &mut Loader, b: &Body) -> Vec<(Local, Expr)> {
    let mut out: Vec<(Local, Expr)> = Vec::new();
    let Some(a) = b.attr("providers") else { return out };
    let Ek::Object(pairs) = &a.expr.k else {
        l.err("Invalid expression", "A static map expression is required.", a.expr.r);
        return out;
    };
    for (key, value) in pairs {
        let Some((root, steps)) = traversal(key) else {
            l.err("Invalid expression", "A single static variable reference is required: only attribute access and indexing with constant keys. No calculations, function calls, template expressions, etc are allowed here.", key.r);
            continue;
        };
        if steps.len() > 1 {
            l.err("Invalid provider configuration reference", "Each item in the providers argument requires a provider local name, optionally followed by a period and then a configuration alias, matching one of the provider configuration import slots declared by the component's root module.", key.r);
            continue;
        }
        let alias = match steps.first() {
            None => String::new(),
            Some(Step::Attr(n, _)) => n.to_string(),
            Some(Step::Index(_, r)) => {
                l.err("Invalid provider configuration reference", "Provider local name must either stand alone or be followed by a period and then a configuration alias.", *r);
                continue;
            }
        };
        let local = (root.to_string(), alias);
        if let Some((_, old)) = out.iter().find(|(k, _)| *k == local) {
            let name = if local.1.is_empty() { local.0.clone() } else { format!("{}.{}", local.0, local.1) };
            l.err("Duplicate provider configuration assignment", format!("A provider configuration for {name} was already assigned at {}.", at(old.r)), value.r);
            continue;
        }
        out.push((local, value.clone()));
    }
    out
}

/// The root name and constant steps of an expression that is only an address.
fn traversal(e: &Expr) -> Option<(Str, Vec<Step>)> {
    match &e.k {
        Ek::Ref(root, steps) => Some((root.clone(), steps.clone())),
        Ek::Rel(src, more) => traversal(src).map(|(r, mut s)| {
            s.extend(more.iter().cloned());
            (r, s)
        }),
        // HCL reads these words as names where a name is wanted.
        Ek::Lit(v) if v.is_null() => Some(("null".into(), Vec::new())),
        Ek::Lit(v) => v.as_bool().map(|b| (if b { "true" } else { "false" }.into(), Vec::new())),
        _ => None,
    }
}

/// The steps of a `from` address, whose indexes may be any expression.
fn address(e: &Expr, out: &mut Vec<Result<String, Expr>>) -> bool {
    let steps = |steps: &[Step], out: &mut Vec<Result<String, Expr>>| {
        for s in steps {
            out.push(match s {
                Step::Attr(n, _) => Ok(n.to_string()),
                Step::Index(v, r) => Err(Expr { k: Ek::Lit(v.clone()), r: *r }),
            });
        }
    };
    match &e.k {
        Ek::Ref(root, more) => {
            out.push(Ok(root.to_string()));
            steps(more, out);
            true
        }
        Ek::Rel(src, more) => {
            let ok = address(src, out);
            steps(more, out);
            ok
        }
        Ek::Index(src, key) => {
            let ok = address(src, out);
            out.push(Err((**key).clone()));
            ok
        }
        _ => false,
    }
}

fn removed_from(l: &mut Loader, e: &Expr) -> Option<(Vec<Target>, Option<Target>)> {
    let bad = |l: &mut Loader| {
        l.err("Invalid 'from' attribute", "The 'from' attribute must designate a component or stack that has been removed, in the form of an address such as `component.component_name` or `stack.stack_name`.", e.r);
        None
    };
    let mut steps = Vec::new();
    if !address(e, &mut steps) {
        l.err("Invalid expression", "A static address expression is required.", e.r);
        return None;
    }
    let mut rest = steps.into_iter().peekable();
    let mut stacks = Vec::new();
    while let Some(kind) = rest.next() {
        let (Ok(kind), Some(Ok(name))) = (kind, rest.next()) else { return bad(l) };
        let index = if matches!(rest.peek(), Some(Err(_))) { rest.next().and_then(Result::err) } else { None };
        match kind.as_str() {
            "component" if rest.peek().is_none() => return Some((stacks, Some(Target { name, index }))),
            "stack" => stacks.push(Target { name, index }),
            _ => return bad(l),
        }
    }
    Some((stacks, None))
}

fn component(l: &mut Loader, b: &Block) -> Option<Component> {
    if !named(l, b, &["name"], "Invalid component name") || !schema(l, &b.body, &["source", "version", "for_each", "inputs", "providers", "depends_on"], &["source"], &[]) {
        return None;
    }
    let from = from(l, &b.body)?;
    Some(Component {
        name: b.labels[0].0.to_string(),
        from,
        for_each: expr_of(&b.body, "for_each"),
        inputs: expr_of(&b.body, "inputs"),
        providers: providers(l, &b.body),
        depends_on: l.refs(&b.body, "depends_on"),
        decl: b.header(),
    })
}

fn embedded(l: &mut Loader, b: &Block) -> Option<Embedded> {
    if !named(l, b, &["name"], "Invalid name for call to embedded stack") || !schema(l, &b.body, &["source", "version", "for_each", "inputs", "depends_on"], &["source"], &[]) {
        return None;
    }
    let from = from(l, &b.body)?;
    Some(Embedded { name: b.labels[0].0.to_string(), from, for_each: expr_of(&b.body, "for_each"), inputs: expr_of(&b.body, "inputs"), depends_on: l.refs(&b.body, "depends_on"), decl: b.header() })
}

fn removed(l: &mut Loader, b: &Block) -> Option<Removed> {
    if !l.labels(b, &[]) || !schema(l, &b.body, &["from", "source", "version", "for_each", "providers", "inputs"], &["from", "source"], &["lifecycle"]) {
        return None;
    }
    let (stacks, component) = removed_from(l, &b.body.attr("from")?.expr)?;
    let from = from(l, &b.body)?;
    let for_each = b.body.attr("for_each").map(|a| {
        let uses_each = stacks.iter().chain(&component).filter_map(|t| t.index.as_ref()).any(mentions_each);
        if !uses_each {
            l.err("Invalid for_each expression", "A removed block with a for_each expression must reference that expression within the `from` attribute.", a.name_r);
        }
        a.expr.clone()
    });
    if let Some(a) = b.body.attr("providers").filter(|_| component.is_none()) {
        l.err("Invalid providers attribute", "A removed block that does not target a component should not specify any providers.", a.name_r);
    }
    let providers = providers(l, &b.body);
    if let Some(a) = b.body.attr("inputs").filter(|_| component.is_some()) {
        l.err("Invalid inputs attribute", "A removed block that does not target an embedded stack should not specify any inputs.", a.name_r);
    }
    let mut destroy = true;
    for x in b.body.blocks.iter().filter(|x| &*x.ty == "lifecycle") {
        l.only(&x.body, &["destroy"], &[]);
        destroy = l.flag(&x.body, "destroy", destroy);
    }
    Some(Removed { stacks, component, from, for_each, providers, inputs: expr_of(&b.body, "inputs"), destroy, decl: b.header() })
}

fn mentions_each(e: &Expr) -> bool {
    let mut found = false;
    e.visit(&mut |x| found |= matches!(&x.k, Ek::Ref(root, _) if &**root == "each"));
    found
}

fn variable(l: &mut Loader, b: &Block) -> Option<Variable> {
    if !named(l, b, &["name"], "Invalid name for input variable") {
        return None;
    }
    schema(l, &b.body, &["type", "default", "description", "sensitive", "ephemeral"], &["type"], &["validation"]);
    let default = b.body.attr("default").map(|a| l.literal(&a.expr).unwrap_or_else(|| Value::unknown(Type::Dyn)));
    let mut validations = Vec::new();
    for x in b.body.blocks.iter().filter(|x| &*x.ty == "validation") {
        let before = l.error_count();
        schema(l, &x.body, &["condition", "error_message"], &["condition", "error_message"], &[]);
        if let Some(c) = x.body.attr("condition") {
            let mut refers = false;
            c.expr.visit(&mut |e| refers |= matches!(e.k, Ek::Ref(..)));
            if !refers {
                l.err("Invalid validation expression", "The condition expression must refer to at least one object from elsewhere in the configuration, or else its result would not be checking anything.", c.expr.r);
            }
        }
        if let (true, Some(condition), Some(message)) = (l.error_count() == before, expr_of(&x.body, "condition"), expr_of(&x.body, "error_message")) {
            validations.push(Rule { condition, message, decl: x.header() });
        }
    }
    Some(Variable {
        name: b.labels[0].0.to_string(),
        ty: expr_of(&b.body, "type").map(|expr| TypeSpec { expr, ty: Type::Dyn, defaults: Defaults::default() }),
        default,
        description: l.string(&b.body, "description").unwrap_or_default(),
        sensitive: l.flag(&b.body, "sensitive", false),
        ephemeral: l.flag(&b.body, "ephemeral", false),
        validations,
        decl: b.header(),
    })
}

fn output(l: &mut Loader, b: &Block) -> Option<Output> {
    if !named(l, b, &["name"], "Invalid name for output value") {
        return None;
    }
    schema(l, &b.body, &["type", "value", "description", "sensitive", "ephemeral"], &["type"], &["precondition"]);
    for x in &b.body.blocks {
        l.err("Preconditions not yet supported", "Output values for a stack configuration do not yet support preconditions.", x.header());
    }
    l.string(&b.body, "description");
    Some(Output {
        name: b.labels[0].0.to_string(),
        ty: expr_of(&b.body, "type").map(|expr| TypeSpec { expr, ty: Type::Dyn, defaults: Defaults::default() }),
        value: expr_of(&b.body, "value"),
        sensitive: l.flag(&b.body, "sensitive", false),
        ephemeral: l.flag(&b.body, "ephemeral", false),
        decl: b.header(),
    })
}

fn provider_config(l: &mut Loader, b: &Block) -> Option<ProviderConfig> {
    if !l.labels(b, &["type", "name"]) {
        return None;
    }
    for ((name, _), what) in b.labels.iter().zip(["Invalid provider local name", "Invalid provider configuration name"]) {
        if !hcl::valid_identifier(name) {
            l.err(what, BAD_NAME, b.labels[0].1);
            return None;
        }
    }
    schema(l, &b.body, &["for_each"], &[], &["config"]);
    // Only the first `config` block counts.
    let config = b.body.blocks.iter().find(|x| &*x.ty == "config").map(|x| x.body.clone());
    Some(ProviderConfig { local: (b.labels[0].0.to_string(), b.labels[1].0.to_string()), provider: None, for_each: expr_of(&b.body, "for_each"), config, decl: b.header() })
}

fn builtins(r: Option<Requirements>) -> Requirements {
    let mut r = r.unwrap_or(Requirements { list: BTreeMap::new(), decl: None });
    r.list.entry("terraform".into()).or_insert_with(|| Requirement {
        local: "terraform".into(),
        provider: ProviderAddr { host: "terraform.io".into(), namespace: "builtin".into(), name: "terraform".into() },
        versions: Constraint::default(),
        decl: None,
    });
    r
}

fn requirements(l: &mut Loader, b: &Block) -> Option<Requirements> {
    if !l.labels(b, &[]) {
        return None;
    }
    if let Some(x) = b.body.blocks.first() {
        l.err(&format!("Unexpected {} block", go_quote(&x.ty)), "Blocks are not allowed here.", x.ty_r);
    }
    if b.body.attrs.is_empty() {
        return Some(builtins(None));
    }
    let mut out = Requirements { list: BTreeMap::new(), decl: Some(b.header()) };
    let mut taken: BTreeMap<ProviderAddr, String> = BTreeMap::new();
    for a in &b.body.attrs {
        let name = a.name.to_string();
        let Ek::Object(pairs) = &a.expr.k else {
            l.err("Invalid expression", "A static map expression is required.", a.expr.r);
            continue;
        };
        let start = Range { end: a.expr.r.start + 1, ..a.expr.r };
        let mut given: Vec<(String, Expr, Expr)> = Vec::new();
        for (k, v) in pairs {
            let key = match &k.k {
                Ek::Ref(n, s) if s.is_empty() => n.to_string(),
                _ => {
                    l.err("Invalid provider requirement attribute", "All of the attributes of a required_providers entry must be simple keywords.", k.r);
                    continue;
                }
            };
            if let Some((_, old, _)) = given.iter().find(|(g, ..)| *g == key) {
                l.err("Duplicate attribute", format!("The attribute {} was already defined at {}.", go_quote(&key), at(old.r)), k.r);
                continue;
            }
            given.push((key, k.clone(), v.clone()));
        }
        let find = |n: &str| given.iter().find(|(g, ..)| g == n);
        let Some((_, _, source)) = find("source") else {
            l.err("Missing required attribute", "All required_providers entries must include the attribute \"source\", giving the qualified provider source address to use.", start);
            continue;
        };
        let text = |l: &mut Loader, e: &Expr| {
            let attr = crate::hcl::Attr { name: "value".into(), name_r: e.r, expr: e.clone() };
            l.string(&Body { attrs: vec![attr], blocks: Vec::new(), end: e.r, open: e.r }, "value")
        };
        let Some(address) = text(l, source) else { continue };
        let provider = match ProviderAddr::source(&address) {
            Ok(p) => p,
            Err((summary, detail)) => {
                l.err(&summary, detail, source.r);
                continue;
            }
        };
        let version = find("version");
        let mut versions = Constraint::default();
        if !provider.is_builtin() {
            let Some((_, _, v)) = version else {
                l.err("Missing required attribute", "Each required_providers entry for an installable provider must include the attribute \"version\", specifying the provider versions that this stack is compatible with.", start);
                continue;
            };
            for (extra, k, _) in given.iter().filter(|(g, ..)| g != "source" && g != "version") {
                l.err("Invalid provider requirement attribute", format!("An attribute named {} is not expected here.", go_quote(extra)), k.r);
            }
            let Some(t) = text(l, v) else { continue };
            match Constraint::parse(&t) {
                Ok(c) => versions = c,
                Err(e) => {
                    l.err("Invalid version constraint", format!("Cannot use {} as a version constraint: {e}.", go_quote(&t)), source.r);
                    continue;
                }
            }
        } else if version.is_some() {
            l.err("Unsupported attribute", format!("The provider {} is built in to Terraform, so does not support version constraints.", go_quote(&provider.display())), start);
            continue;
        }
        if let Some(existing) = taken.get(&provider) {
            let first = out.list[existing].decl.map_or(String::new(), |r| at(Range { end: r.start, ..r }).rsplit_once('-').map_or(String::new(), |s| s.0.into()));
            l.err("Duplicate provider local name", format!("A requirement for provider {provider} was already declared with local name {} at {first}.", go_quote(existing)), a.name_r);
            continue;
        }
        taken.insert(provider.clone(), name.clone());
        out.list.insert(name.clone(), Requirement { local: name, provider, versions, decl: Some(a.name_r) });
    }
    Some(builtins(Some(out)))
}

// ---- Declarations, which may be spread over files ----

macro_rules! unique {
    ($map:expr, $name:expr, $item:expr, $diags:expr, $summary:expr, $what:expr) => {{
        let (key, what) = ($name, $what);
        let item = $item;
        match $map.get(&key) {
            Some(old) => $diags.push(Diag::error($summary, format!("{what} was already declared at {}.", at(old.decl))).at(item.decl)),
            None => {
                $map.insert(key, item);
            }
        }
    }};
}

const GONE: &str = "was declared without an index, but a component block with the same name was declared at";

fn gone_but_there(diags: &mut Diags, component: bool, name: &str, there: Range, removed: Range) {
    let (summary, what) = if component { ("Component exists for removed block", "component") } else { ("Stack exists for removed block", "stack") };
    let gone = GONE.replace("a component block", if component { "a component block" } else { "a stack block" });
    diags.push(Diag::error(summary, format!("A removed block for {what} {} {gone} {}.\n\nA removed block without an index indicates that the {what} and all instances were removed from the configuration, and this is not the case.", go_quote(name), at(there))).at(removed));
}

impl Stack {
    fn add_component(&mut self, c: Component, diags: &mut Diags) {
        if let Some(old) = self.components.get(&c.name) {
            diags.push(Diag::error("Duplicate component declaration", format!("An component named {} was already declared at {}.", go_quote(&c.name), at(old.decl))).at(c.decl));
            return;
        }
        let key = format!("component.{}", c.name);
        if let Some(r) = self.removed_components.get(&key).into_iter().flatten().find(|r| r.component.as_ref().is_some_and(|t| t.index.is_none())) {
            gone_but_there(diags, true, &c.name, c.decl, r.decl);
            return;
        }
        self.components.insert(c.name.clone(), c);
    }

    fn add_embedded(&mut self, c: Embedded, diags: &mut Diags) {
        if let Some(old) = self.embedded.get(&c.name) {
            diags.push(Diag::error("Duplicate embedded stack call", format!("An embedded stack call named {} was already declared at {}.", go_quote(&c.name), at(old.decl))).at(c.decl));
            return;
        }
        let key = format!("stack.{}", c.name);
        if let Some(r) = self.removed_stacks.get(&key).into_iter().flatten().find(|r| r.stacks.first().is_some_and(|t| t.index.is_none())) {
            gone_but_there(diags, false, &c.name, c.decl, r.decl);
            return;
        }
        self.embedded.insert(c.name.clone(), c);
    }

    fn add_removed(&mut self, r: Removed, diags: &mut Diags) {
        match &r.component {
            Some(t) => {
                if let (None, true, Some(c)) = (&t.index, r.stacks.is_empty(), self.components.get(&t.name)) {
                    gone_but_there(diags, true, &t.name, c.decl, r.decl);
                    return;
                }
                let key = addr::in_stack(&r.stack_path(), &format!("component.{}", t.name));
                self.removed_components.entry(key).or_default().push(r);
            }
            None => {
                if let [t] = &r.stacks[..] {
                    if let (None, Some(c)) = (&t.index, self.embedded.get(&t.name)) {
                        gone_but_there(diags, false, &t.name, c.decl, r.decl);
                        return;
                    }
                }
                let key = addr::stack_name(&r.stack_path());
                self.removed_stacks.entry(key).or_default().push(r);
            }
        }
    }

    fn add_variable(&mut self, v: Variable, diags: &mut Diags) {
        unique!(self.variables, v.name.clone(), v, diags, "Duplicate input variable declaration", format!("An input variable named {}", go_quote(&v.name)));
    }

    fn add_local(&mut self, v: LocalValue, diags: &mut Diags) {
        unique!(self.locals, v.name.clone(), v, diags, "Duplicate local value declaration", format!("A local value named {}", go_quote(&v.name)));
    }

    fn add_output(&mut self, v: Output, diags: &mut Diags) {
        unique!(self.outputs, v.name.clone(), v, diags, "Duplicate output value declaration", format!("An output value named {}", go_quote(&v.name)));
    }

    fn add_required(&mut self, r: Requirements, diags: &mut Diags) {
        match &self.required {
            Some(old) => diags.push(Diag {
                range: r.decl,
                ..Diag::error("Duplicate provider requirements", format!("This stack's provider requirements were already declared at {}.", old.decl.map_or(String::new(), at)))
            }),
            None => self.required = Some(r),
        }
    }

    fn add_provider(&mut self, p: ProviderConfig, diags: &mut Diags) {
        unique!(self.providers, p.local.clone(), p, diags, "Duplicate provider configuration", format!("An configuration named {} for provider {}", go_quote(&p.local.0), go_quote(&p.local.1)));
    }

    fn merge(&mut self, other: Stack, diags: &mut Diags) {
        other.embedded.into_values().for_each(|c| self.add_embedded(c, diags));
        other.removed_stacks.into_values().flatten().for_each(|r| self.add_removed(r, diags));
        other.components.into_values().for_each(|c| self.add_component(c, diags));
        other.variables.into_values().for_each(|c| self.add_variable(c, diags));
        other.locals.into_values().for_each(|c| self.add_local(c, diags));
        other.outputs.into_values().for_each(|c| self.add_output(c, diags));
        // A second set of requirements from another file is dropped quietly.
        if let Some(r) = other.required {
            self.add_required(r, &mut Vec::new().into());
        }
        other.providers.into_values().for_each(|c| self.add_provider(c, diags));
        other.removed_components.into_values().flatten().for_each(|r| self.add_removed(r, diags));
    }
}

/// The declarations of one file. `None` if it could not even be parsed.
fn file(source: &Final, text: &str, diags: &mut Diags) -> Option<Stack> {
    let id = hcl::add_source(&source.to_string(), text);
    let body = if source.filename().ends_with(".json") {
        match crate::config::json_body(id, text) {
            Ok(b) => b,
            Err(e) => {
                diags.push(e.into());
                return None;
            }
        }
    } else {
        let (body, errs) = hcl::parse_loose(id);
        if !errs.is_empty() {
            diags.extend(errs.into_iter().map(Diag::from));
            return None;
        }
        body
    };
    let mut out = Stack::default();
    let mut found = Diags::default();
    let mut l = Loader::new(Default::default(), &mut found);
    l.only(&body, &["language"], &["stack", "component", "variable", "locals", "output", "provider", "required_providers", "removed"]);
    if let Some(a) = body.attr("language") {
        let word = match &a.expr.k {
            Ek::Ref(n, s) if s.is_empty() => n.to_string(),
            _ => String::new(),
        };
        if word != EDITION {
            let extra = if word.starts_with("TFStack") { "\n\nThis stack configuration might be intended for a newer version of Terraform." } else { "" };
            diags.append(&mut found);
            diags.push(Diag::error("Invalid language edition", format!("If you declare an explicit language edition then it must currently be the keyword {EDITION}, because no other editions are supported.{extra}")));
            return Some(out);
        }
    }
    let mut add = Diags::default();
    for b in &body.blocks {
        match &*b.ty {
            "component" => {
                if let Some(c) = component(&mut l, b) {
                    out.add_component(c, &mut add);
                }
            }
            "stack" => {
                if let Some(c) = embedded(&mut l, b) {
                    out.add_embedded(c, &mut add);
                }
            }
            "variable" => {
                if let Some(v) = variable(&mut l, b) {
                    out.add_variable(v, &mut add);
                }
            }
            "locals" if l.labels(b, &[]) => {
                if let Some(x) = b.body.blocks.first() {
                    l.err(&format!("Unexpected {} block", go_quote(&x.ty)), "Blocks are not allowed here.", x.ty_r);
                }
                for a in &b.body.attrs {
                    out.add_local(LocalValue { name: a.name.to_string(), value: a.expr.clone(), decl: a.name_r }, &mut add);
                }
            }
            "output" => {
                if let Some(v) = output(&mut l, b) {
                    out.add_output(v, &mut add);
                }
            }
            "provider" => {
                if let Some(p) = provider_config(&mut l, b) {
                    out.add_provider(p, &mut add);
                }
            }
            "required_providers" => {
                if let Some(r) = requirements(&mut l, b) {
                    out.add_required(r, &mut add);
                }
            }
            "removed" => {
                if let Some(r) = removed(&mut l, b) {
                    out.add_removed(r, &mut add);
                }
            }
            _ => {}
        }
    }
    diags.append(&mut found);
    diags.append(&mut add);
    Some(out)
}

fn suffix(name: &str) -> bool {
    name.ends_with(".tfcomponent.hcl") || name.ends_with(".tfcomponent.json")
}

fn single(source: &Final, bundle: &Bundle, diags: &mut Diags) -> Option<Stack> {
    let dir = match bundle.path_of(source) {
        Ok(d) => d,
        Err(e) => {
            diags.push(Diag::error("Cannot find configuration source code", format!("Failed to load {source} from the pre-installed source packages: {e}.")));
            return None;
        }
    };
    let entries = match std::fs::read_dir(&dir) {
        Ok(e) => e,
        Err(e) => {
            diags.push(if e.kind() == std::io::ErrorKind::NotFound {
                Diag::error("Missing stack configuration", format!("There is no stack configuration directory at {source}."))
            } else {
                Diag::error("Cannot read stack configuration", format!("Error while reading the cached snapshot of {source}: {}.", crate::registry::plain(&e)))
            });
            return None;
        }
    };
    let mut names: Vec<String> = entries.flatten().map(|e| e.file_name().to_string_lossy().into_owned()).filter(|n| suffix(n)).collect();
    names.sort();
    let mut out = Stack::default();
    for name in names {
        let Ok(at) = source.relative(&format!("./{name}")) else { continue };
        let path = dir.join(&name);
        if path.is_dir() {
            diags.push(Diag::error("Invalid stack configuration directory", format!("The entry {at} is a directory. All entries with the stack configuration name suffixes must be files.")));
        }
        let text = match std::fs::read_to_string(&path) {
            Ok(t) => t,
            Err(e) => {
                diags.push(Diag::error("Cannot read stack configuration", format!("Error while reading the cached snapshot of {at}: {}.", crate::registry::plain(&e))));
                String::new()
            }
        };
        let mut found = Diags::default();
        let parsed = file(&at, &text, &mut found);
        let failed = found.iter().any(|d| d.error);
        diags.append(&mut found);
        if let Some(f) = parsed.filter(|_| !failed) {
            out.merge(f, diags);
        }
    }
    for p in out.providers.values_mut() {
        p.provider = out.required.as_ref().and_then(|r| r.list.get(&p.local.0)).map(|r| r.provider.clone());
        if p.provider.is_none() {
            diags.push(Diag::error("Undeclared provider local name", format!("This configuration's required_providers block does not include a definition for the local name {}.", go_quote(&p.local.0))));
        }
    }
    Some(out)
}

/// The exact address that a source in a stack at `base` stands for.
fn resolve(base: &Final, from: &From, bundle: &Bundle) -> Result<Final, String> {
    match &from.source {
        Source::Local(rel) => base.relative(rel).or_else(|e| match base {
            // A path may lead out of a registry module into the package around it.
            Final::Registry { package, version, sub } => {
                let (real, inner) = bundle.registry_source(package, version).ok_or_else(|| format!("can't find underlying source address for {package}"))?;
                Final::Remote { package: real, sub: join_sub(&inner, sub) }.relative(rel)
            }
            _ => Err(e),
        }),
        Source::Remote { package, sub } => Ok(Final::Remote { package: package.clone(), sub: sub.clone() }),
        Source::Registry { package, sub } => {
            let all: Vec<Version> = bundle.registry_versions(package);
            let version = crate::registry::newest(&all, &from.versions).ok_or_else(|| format!("no cached versions of {package} match the given version constraints"))?;
            Ok(Final::Registry { package: package.clone(), version, sub: sub.clone() })
        }
    }
}

fn join_sub(a: &str, b: &str) -> String {
    [a, b].into_iter().filter(|s| !s.is_empty()).collect::<Vec<_>>().join("/")
}

fn resolve_into(base: &Final, from: &mut From, bundle: &Bundle, diags: &mut Diags) -> Option<Final> {
    match resolve(base, from, bundle) {
        Ok(f) => {
            from.resolved = Some(f.clone());
            Some(f)
        }
        Err(e) => {
            diags.push(Diag::error("Invalid source address", format!("Cannot use {} as a source address here: {e}.", go_quote(&from.source.to_string()))).at(from.source_r));
            None
        }
    }
}

fn node(source: Final, bundle: &Bundle, callers: &mut Vec<Final>, diags: &mut Diags) -> Option<Node> {
    let mut stack = single(&source, bundle, diags)?;
    let mut children = BTreeMap::new();
    let deeper = |addr: Final, decl: Range, callers: &mut Vec<Final>, diags: &mut Diags| {
        if callers.len() == MAX_NESTING {
            let list: String = callers.iter().enumerate().map(|(i, a)| format!("\n  {:>2}: {a}", i + 1)).collect();
            diags.push(Diag::error("Too much embedded stack nesting", format!("This embedded stack call is nested {} levels deep, which is greater than Terraform's nesting safety limit.\n\nWe recommend keeping stack configuration trees relatively flat, ideally using composition of a flat set of nested calls at the root.\n\nEmbedded stacks leading to this point:{list}", callers.len())).at(decl));
            return None;
        }
        callers.push(source.clone());
        let child = node(addr, bundle, callers, diags);
        callers.pop();
        child
    };
    for (name, call) in &mut stack.embedded {
        let Some(addr) = resolve_into(&source, &mut call.from, bundle, diags) else { continue };
        if let Some(c) = deeper(addr, call.decl, callers, diags) {
            children.insert(name.clone(), c);
        }
    }
    let mut targets: Vec<&mut Vec<Removed>> = stack.removed_stacks.values_mut().collect();
    targets.sort_by_key(|b| b.first().map_or(0, |r| r.stacks.len()));
    for blocks in targets {
        for block in blocks {
            let Some(addr) = resolve_into(&source, &mut block.from, bundle, diags) else { continue };
            let path = block.stack_path();
            let Some((last, parents)) = path.split_last() else { continue };
            let parent = parents.iter().try_fold(&mut children, |at, step| at.get_mut(step).map(|n| &mut n.children));
            let Some(parent) = parent else {
                diags.push(Diag::error("Invalid removed block", "The linked removed block was not executed because the `from` attribute of the removed block targets a component or embedded stack within an orphaned embedded stack.\n\nIn order to remove an entire stack, update your removed block to target the entire removed stack itself instead of the specific elements within it.").at(block.decl));
                continue;
            };
            match parent.get(last) {
                Some(there) if there.source != addr => diags.push(Diag::error("Invalid source address", format!("Cannot use {} as a source address here: the target stack is already initialised with another source {}.", go_quote(&addr.to_string()), go_quote(&there.source.to_string()))).at(block.from.source_r)),
                Some(_) => {}
                None => {
                    if let Some(c) = deeper(addr, block.decl, callers, diags) {
                        parent.insert(last.clone(), c);
                    }
                }
            }
        }
    }
    for c in stack.components.values_mut() {
        resolve_into(&source, &mut c.from, bundle, diags);
    }
    for blocks in stack.removed_components.values_mut() {
        let mut known: Option<Final> = blocks.first().and_then(|r| match (&r.component, r.stacks.is_empty()) {
            (Some(t), true) => stack.components.get(&t.name).and_then(|c| c.from.resolved.clone()),
            _ => None,
        });
        for block in blocks {
            let Some(addr) = resolve_into(&source, &mut block.from, bundle, diags) else { continue };
            match &known {
                Some(k) if *k != addr => diags.push(Diag::error("Invalid source address", format!("Cannot use {} as a source address here: the target stack is already initialised with another source {}.", go_quote(&addr.to_string()), go_quote(&k.to_string()))).at(block.from.source_r)),
                Some(_) => {}
                None => known = Some(addr),
            }
        }
    }
    Some(Node { source, stack, children })
}

/// Checks a type constraint of a stack, which may name provider
/// configurations with `providerconfig(name)`.
fn type_spec(spec: &mut TypeSpec, required: Option<&Requirements>, diags: &mut Diags) {
    fn strip(e: &Expr, required: Option<&Requirements>, diags: &mut Diags) -> Expr {
        let k = match &e.k {
            Ek::Call { name, name_r, args, expand } if &**name == "providerconfig" => {
                // `null` is a likely local name, which parses as a literal.
                let name = |a: &Expr| traversal(a).filter(|t| t.1.is_empty()).map(|t| t.0);
                match (args.as_slice(), args.first().and_then(name)) {
                    ([Expr { r, .. }], Some(local)) => match required.and_then(|q| q.list.get(&*local)) {
                        Some(q) => return Expr { k: Ek::Ref(format!("{}{}", crate::typeexpr::PROVIDER, q.provider.display()).into(), Vec::new()), r: e.r },
                        None => diags.push(Diag::error("Invalid type specification", format!("The name {} does not match any provider local name defined in this configuration's required_providers block.", go_quote(&local))).at(*r)),
                    },
                    ([a], _) => diags.push(Diag::error("Invalid type specification", "The argument to providerconfig must be just the local name of the provider this configuration is for, given as an identifier.").at(a.r)),
                    _ => diags.push(Diag::error("Invalid type specification", "The providerconfig type constructor requires one argument specifying the local name of the provider this configuration is for.").at(*name_r)),
                }
                let _ = expand;
                Ek::Ref("any".into(), Vec::new())
            }
            Ek::Ref(name, steps) if &**name == "any" && steps.is_empty() => {
                diags.push(Diag::error("Invalid type specification", "There is no automatic type inference placeholder \"any\". Write an explicit type constraint instead.").at(e.r));
                e.k.clone()
            }
            Ek::Call { name, name_r, args, expand } => Ek::Call { name: name.clone(), name_r: *name_r, args: args.iter().map(|a| strip(a, required, diags)).collect(), expand: *expand },
            Ek::Object(pairs) => Ek::Object(pairs.iter().map(|(k, v)| (k.clone(), strip(v, required, diags))).collect()),
            Ek::Tuple(items) => Ek::Tuple(items.iter().map(|a| strip(a, required, diags)).collect()),
            other => other.clone(),
        };
        Expr { k, r: e.r }
    }
    let plain = strip(&spec.expr, required, diags);
    (spec.ty, spec.defaults) = crate::typeexpr::parse(&plain, diags);
}

fn types(node: &mut Node, diags: &mut Diags) {
    let Stack { variables, outputs, required, .. } = &mut node.stack;
    for spec in variables.values_mut().filter_map(|v| v.ty.as_mut()).chain(outputs.values_mut().filter_map(|v| v.ty.as_mut())) {
        type_spec(spec, required.as_ref(), diags);
    }
    for c in node.children.values_mut() {
        types(c, diags);
    }
}

/// The whole configuration below the stack at `source`.
pub fn load(source: Final, bundle: &Bundle) -> (Option<Node>, Diags) {
    let mut diags = Diags::default();
    let mut root = node(source, bundle, &mut Vec::new(), &mut diags);
    if let Some(root) = &mut root {
        types(root, &mut diags);
    }
    (root, diags)
}
