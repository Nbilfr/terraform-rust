//! Static validation of a stack configuration: every declaration on its own,
//! and the module of every component with the ordinary module validator.

use super::addr::in_stack;
use super::config::{self, Component, Node, Removed};
use super::source::{Final, Source};
use crate::config::{Config, ModuleSource};
use crate::core::{Core, Opts};
use crate::diag::{Diag, Diags};
use crate::eval::{FnErr, Scope};
use crate::hcl::{self, Body, Ek, Expr, Range, Step};
use crate::provider::Provider;
use crate::registry::{Locks, ProviderAddr};
use crate::rpcapi::bundle::Bundle;
use crate::schema::Block;
use crate::value::{go_quote, Str, Type, Value, EPHEMERAL, SENSITIVE};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// What validation may use besides the configuration itself.
pub struct Factories {
    /// Executables of the locked providers that are in the plugin cache.
    pub plugins: BTreeMap<ProviderAddr, PathBuf>,
}

impl Factories {
    pub(super) fn has(&self, a: &ProviderAddr) -> bool {
        a.is_builtin() && a.name == "terraform" || self.plugins.contains_key(a)
    }
}

const PROVIDER_TYPE: &str = "\u{1}providerconfig:";

/// The type of a reference to a configuration of `addr`.
pub fn provider_type(addr: &ProviderAddr) -> Type {
    Type::object(BTreeMap::from([(format!("{PROVIDER_TYPE}{}", addr.display()).into(), Type::Dyn)]))
}

/// The provider a configuration reference of this type is for.
pub fn provider_of_type(t: &Type) -> Option<&str> {
    match t {
        Type::Object(o) if o.attrs.len() == 1 => o.attrs.keys().next()?.strip_prefix(PROVIDER_TYPE),
        _ => None,
    }
}

/// What a stack expression can name.
pub(super) enum Target {
    Var(String),
    Local(String),
    Component(String),
    Stack(String),
    Provider(String, String),
    EachKey,
    EachValue,
    CountIndex,
    Own,
    Applying,
}

/// Reads a reference, returning what it names and the part that does so.
pub(super) fn parse_ref(root: &str, steps: &[Step], r: Range) -> Result<(Target, Range), Diag> {
    let root_r = Range { end: r.start + root.len() as u32, ..r };
    // A step runs from its dot or bracket.
    let step_r = |s: &Step| match s {
        Step::Attr(_, r) => Range { start: r.start.saturating_sub(1), ..*r },
        Step::Index(_, r) => *r,
    };
    let single = || -> Result<(String, Range), Diag> {
        match steps.first() {
            None => Err(Diag::error("Invalid reference", format!("The {} object cannot be accessed directly. Instead, access one of its attributes.", go_quote(root))).at(root_r)),
            Some(Step::Attr(n, at)) => Ok((n.to_string(), root_r.to(*at))),
            Some(s) => Err(Diag::error("Invalid reference", format!("The {} object does not support this operation.", go_quote(root))).at(step_r(s))),
        }
    };
    let unknown = |name: &str| Diag::error("Reference to unknown symbol", format!("The object {} has no attribute named {}.", go_quote(root), go_quote(name))).at(steps.first().map_or(r, step_r));
    Ok(match root {
        "var" => single().map(|(n, r)| (Target::Var(n), r))?,
        "local" => single().map(|(n, r)| (Target::Local(n), r))?,
        "component" => single().map(|(n, r)| (Target::Component(n), r))?,
        "stack" => single().map(|(n, r)| (Target::Stack(n), r))?,
        "provider" => match steps {
            [Step::Attr(t, _), Step::Attr(n, _), ..] => (Target::Provider(t.to_string(), n.to_string()), r),
            [first @ Step::Attr(..), _, ..] => return Err(Diag::error("Invalid reference", "The \"provider\" object's attributes do not support this operation.").at(step_r(first))),
            [s, _, ..] => return Err(Diag::error("Invalid reference", "The \"provider\" object does not support this operation.").at(step_r(s))),
            _ => return Err(Diag::error("Invalid reference", "The \"provider\" symbol must be followed by two attribute access operations, selecting a provider type and a provider configuration name.").at(r)),
        },
        "each" => match single()? {
            (n, r) if n == "key" => (Target::EachKey, r),
            (n, r) if n == "value" => (Target::EachValue, r),
            (n, _) => return Err(unknown(&n)),
        },
        "count" => match single()? {
            (n, r) if n == "index" => (Target::CountIndex, r),
            (n, _) => return Err(unknown(&n)),
        },
        "self" => (Target::Own, root_r),
        "terraform" => match single()? {
            (n, r) if n == "applying" => (Target::Applying, r),
            (n, _) => return Err(unknown(&n)),
        },
        _ => return Err(Diag::error("Reference to unknown symbol", format!("There is no symbol {} defined in the current scope.", go_quote(root))).at(root_r)),
    })
}

/// A stack and where it is.
#[derive(Clone)]
pub(super) struct At<'a> {
    pub(super) node: &'a Node,
    pub(super) path: Vec<String>,
    /// The instance of each step of `path`, with its `each`, when running.
    pub(super) inst: Vec<(super::addr::Key, Option<(Value, Value)>)>,
}

impl<'a> At<'a> {
    pub(super) fn child(&self, name: &str) -> Option<At<'a>> {
        let node = self.node.children.get(name)?;
        let mut path = self.path.clone();
        path.push(name.into());
        let mut inst = self.inst.clone();
        inst.push((super::addr::Key::None, None));
        Some(At { node, path, inst })
    }

    pub(super) fn name(&self, item: &str) -> String {
        in_stack(&self.path, item)
    }
}

/// Where an expression is written.
#[derive(Clone)]
pub(super) struct Cx<'a> {
    pub(super) at: At<'a>,
    /// Inside a block with `for_each`.
    pub(super) each: bool,
    /// Provider configurations cannot be named here.
    pub(super) no_providers: bool,
    /// `each.key` and `each.value`, when running.
    pub(super) rep: Option<(Value, Value)>,
}

pub(super) type Refs = Vec<(Str, Vec<Step>, Range)>;

pub(super) fn refs_of(e: &Expr) -> Refs {
    let mut out = Refs::new();
    e.refs(&mut |root, steps, r| out.push((root.clone(), steps.to_vec(), r)));
    out
}

/// The references of the parts of a block that its schema reads.
pub(super) fn body_refs(b: &Body, s: &Block, out: &mut Refs) {
    for a in &b.attrs {
        if s.attrs.contains_key(&a.name) {
            out.extend(refs_of(&a.expr));
        }
    }
    for nested in &b.blocks {
        if let Some(n) = s.blocks.get(&nested.ty) {
            body_refs(&nested.body, &n.block, out);
        }
    }
}

pub(super) struct Ev<'a> {
    pub(super) root: &'a Node,
    pub(super) bundle: &'a Bundle,
    pub(super) locks: &'a Locks,
    pub(super) factories: &'a Factories,
    /// Items whose values are being worked out, outermost first.
    pub(super) busy: RefCell<Vec<String>>,
    pub(super) cycle: RefCell<Option<Diag>>,
    pub(super) memo: RefCell<HashMap<String, Value>>,
    pub(super) started: RefCell<HashMap<ProviderAddr, Result<Arc<Provider>, String>>>,
    pub(super) now: i64,
    /// Set when values are the real ones of a plan or an apply.
    pub(super) run: Option<super::run::Run<'a>>,
}

pub(super) struct Values<'e, 'a> {
    pub(super) ev: &'e Ev<'a>,
    pub(super) cx: &'e Cx<'a>,
}

impl Scope for Values<'_, '_> {
    fn resolve(&self, root: &Str, steps: &[Step], r: Range) -> Result<(Value, usize), hcl::SynErr> {
        let fail = |d: Diag| hcl::SynErr { summary: d.summary, detail: d.detail, range: r };
        let (target, _) = parse_ref(root, steps, r).map_err(fail)?;
        let used = match target {
            Target::Provider(..) => 2,
            Target::Own => 0,
            _ => 1,
        };
        Ok((self.ev.value(self.cx, &target), used))
    }

    fn call(&self, name: &str, args: &[Value]) -> Result<Value, FnErr> {
        if let Some(rest) = name.strip_prefix("provider::") {
            return self.ev.provider_function(&self.cx.at, rest, args);
        }
        let env = crate::funcs::Env { base_dir: PathBuf::from("."), plan_time: self.ev.now, pure_only: true };
        crate::core::call(name, args, &env, self)
    }
}

impl<'a> Ev<'a> {
    pub(super) fn enter(&self, name: String) -> bool {
        let mut busy = self.busy.borrow_mut();
        let Some(from) = busy.iter().position(|b| *b == name) else {
            busy.push(name);
            return true;
        };
        let mut chain: Vec<String> = busy[from..].to_vec();
        let d = if chain.len() == 1 {
            Diag::error("Self-dependent item in configuration", format!("The item {} depends on its own results, so there is no correct order of operations.", go_quote(&chain[0])))
        } else {
            let first = chain.iter().enumerate().min_by_key(|x| x.1).map_or(0, |x| x.0);
            chain.rotate_left(first);
            let list: String = chain.iter().map(|n| format!("\n  - {n}")).collect();
            Diag::error("Self-dependent items in configuration", format!("The following items in your configuration form a circular dependency chain through their references:{list}\n\nTerraform uses references to decide a suitable order for performing operations, so configuration items may not refer to their own results either directly or indirectly."))
        };
        self.cycle.borrow_mut().get_or_insert(d);
        false
    }

    pub(super) fn leave(&self) {
        self.busy.borrow_mut().pop();
    }

    pub(super) fn at_path(&self, path: &[String]) -> At<'a> {
        path.iter().fold(At { node: self.root, path: Vec::new(), inst: Vec::new() }, |at, n| at.child(n).unwrap_or(at))
    }

    pub(super) fn provider(&self, addr: &ProviderAddr) -> Result<Arc<Provider>, String> {
        if let Some(p) = self.started.borrow().get(addr) {
            return p.clone();
        }
        let started = if self.factories.has(addr) {
            Provider::start(addr, self.factories.plugins.get(addr).map(PathBuf::as_path), &Default::default())
                .map(Arc::new)
                .map_err(|d| format!("provider startup failed: {}", d.first().map_or_else(String::new, |d| d.detail.clone())))
        } else {
            Err("provider startup failed: provider is not available in this execution context".into())
        };
        self.started.borrow_mut().insert(addr.clone(), started.clone());
        started
    }

    pub(super) fn provider_function(&self, at: &At, rest: &str, args: &[Value]) -> Result<Value, FnErr> {
        let unknown = |d: String| FnErr { arg: None, msg: d, unknown_function: true, refused: false };
        let Some((local, func)) = rest.split_once("::") else {
            return Err(unknown("The function call must include the provider name after the \"provider::\" prefix.".into()));
        };
        let empty = || unknown(format!("There are no functions in namespace \"provider::{local}::\"."));
        let missing = || unknown(format!("There is no function named {} in namespace provider::{local}::.", go_quote(func)));
        let addr = at.node.stack.required.as_ref().and_then(|q| q.list.get(local)).map(|q| q.provider.clone()).ok_or_else(empty)?;
        if addr.is_builtin() && addr.name == "terraform" {
            return crate::ephemeral::builtin(func, args).unwrap_or_else(|| Err(missing()));
        }
        let provider = self.provider(&addr).map_err(|_| empty())?;
        if !provider.has_functions() {
            return Err(empty());
        }
        provider.function(local, func, args).map_err(|e| if e.unknown_function { missing() } else { e })
    }

    // ---- Expressions ----

    /// Whether everything an expression names exists where it is written.
    pub(super) fn check(&self, cx: &Cx<'a>, refs: &Refs) -> Diags {
        let mut out = Diags::new();
        for (root, steps, r) in refs {
            match parse_ref(root, steps, *r) {
                Err(d) => out.push(d),
                Ok((target, at)) => out.extend(self.missing(cx, &target, at)),
            }
        }
        out
    }

    pub(super) fn missing(&self, cx: &Cx<'a>, target: &Target, at: Range) -> Vec<Diag> {
        let s = &cx.at.node.stack;
        let bad = |summary: &str, detail: String| vec![Diag::error(summary, detail).at(at)];
        match target {
            Target::Var(n) if !s.variables.contains_key(n) => bad("Reference to undeclared input variable", format!("There is no variable {} block declared in this stack.", go_quote(n))),
            Target::Local(n) if !s.locals.contains_key(n) => bad("Reference to undeclared local value", format!("There is no local {} declared in this stack.", go_quote(n))),
            Target::Component(n) if !s.components.contains_key(n) => bad("Reference to undeclared component", format!("There is no component {} block declared in this stack.", go_quote(n))),
            Target::Stack(n) if !s.embedded.contains_key(n) => bad("Reference to undeclared embedded stack", format!("There is no stack {} block declared in this stack.", go_quote(n))),
            Target::Provider(t, n) => {
                let declared = s.required.as_ref().is_some_and(|q| q.list.contains_key(t)) && s.providers.contains_key(&(t.clone(), n.clone()));
                if !declared {
                    bad("Reference to undeclared provider configuration", format!("There is no provider {} {} block declared in this stack.", go_quote(t), go_quote(n)))
                } else if cx.no_providers {
                    bad("Invalid reference", format!("The object provider.{t}.{n} is not in scope at this location."))
                } else {
                    Vec::new()
                }
            }
            Target::EachKey | Target::EachValue if !cx.each => bad("Invalid 'each' reference", "The special symbol 'each' is not defined in this location. This symbol is valid only inside multi-instance blocks that use the 'for_each' argument.".into()),
            Target::CountIndex => bad("Invalid 'count' reference", "The special symbol 'count' is not defined in this location. This symbol is valid only inside multi-instance blocks that use the 'count' argument.".into()),
            Target::Own => {
                let mut d = Diag::error("Invalid 'self' reference", "The special symbol 'self' is not defined in this location.");
                d.around = Some(at);
                vec![d]
            }
            _ => Vec::new(),
        }
    }

    pub(super) fn evaluate(&self, cx: &Cx<'a>, e: &Expr) -> (Option<Value>, Diags) {
        let diags = self.check(cx, &refs_of(e));
        if !diags.is_empty() {
            return (None, diags);
        }
        match crate::eval::eval(e, &Values { ev: self, cx }) {
            Ok(v) => (Some(v), diags),
            Err(mut x) => {
                // A stack has its functions in the table of the language.
                if x.summary == "Unknown provider function" {
                    x.summary = "Call to unknown function".into();
                }
                let mut d = Diag::error(x.summary, x.detail).at(x.range);
                d.around = enclosing(e, x.range);
                (None, vec![d])
            }
        }
    }

    pub(super) fn value(&self, cx: &Cx<'a>, target: &Target) -> Value {
        if let Some(v) = self.run.is_some().then(|| self.live(cx, target)).flatten() {
            return v;
        }
        let at = &cx.at;
        match target {
            Target::Var(n) => self.variable(at, n),
            Target::Local(n) => self.local(at, n).0,
            Target::Component(n) => self.component(at, n),
            Target::Stack(n) => self.call_result(at, n),
            Target::Provider(t, n) => {
                let Some(c) = at.node.stack.providers.get(&(t.clone(), n.clone())) else { return Value::unknown(Type::Dyn) };
                let ty = c.provider.as_ref().map_or(Type::Dyn, provider_type);
                Value::unknown(if c.for_each.is_some() { Type::map(ty) } else { ty })
            }
            Target::EachKey => Value::unknown(Type::Str).not_null(),
            Target::Applying => Value::unknown(Type::Bool).marked(EPHEMERAL),
            _ => Value::unknown(Type::Dyn),
        }
    }

    pub(super) fn type_of(spec: &Option<config::TypeSpec>) -> Type {
        spec.as_ref().map_or(Type::Dyn, |t| t.ty.clone())
    }

    pub(super) fn variable(&self, at: &At<'a>, name: &str) -> Value {
        let Some(v) = at.node.stack.variables.get(name) else { return Value::unknown(Type::Dyn) };
        let mut val = Value::unknown(Self::type_of(&v.ty));
        if let Some((last, parent)) = at.path.split_last() {
            let mut parent = self.at_path(parent);
            parent.inst = at.inst[..parent.path.len()].to_vec();
            if let Some(call) = parent.node.stack.embedded.get(last) {
                let rep = at.inst.last().and_then(|i| i.1.clone());
                let cx = Cx { at: parent.clone(), each: call.for_each.is_some(), no_providers: true, rep };
                if self.enter(parent.name(&format!("stack.{last} inputs"))) {
                    let (values, _) = self.inputs(&cx, at, call.inputs.as_ref(), call.decl);
                    self.leave();
                    if let Some(given) = values.get(name) {
                        val = given.clone();
                    }
                }
            }
        }
        let marks = [(v.sensitive, SENSITIVE), (v.ephemeral, EPHEMERAL)];
        marks.into_iter().filter(|m| m.0).fold(val, |val, m| val.marked(m.1))
    }

    pub(super) fn local(&self, at: &At<'a>, name: &str) -> (Value, Diags) {
        let any = Value::unknown(Type::Dyn);
        let Some(l) = at.node.stack.locals.get(name) else { return (any, Diags::new()) };
        let mut key = at.name(&format!("local.{name}"));
        if !at.inst.is_empty() && self.run.is_some() {
            key = format!("{:?} {key}", at.inst.iter().map(|i| &i.0).collect::<Vec<_>>());
        }
        if let Some(v) = self.memo.borrow().get(&key) {
            return (v.clone(), Diags::new());
        }
        if !self.enter(key) {
            return (any, Diags::new());
        }
        let cx = Cx { at: at.clone(), each: false, no_providers: false, rep: None };
        let (v, diags) = self.evaluate(&cx, &l.value);
        self.leave();
        (v.unwrap_or(any), diags)
    }

    pub(super) fn output(&self, at: &At<'a>, o: &config::Output) -> (Value, Diags) {
        let ty = Self::type_of(&o.ty);
        let marks = |v: Value| [(o.sensitive, SENSITIVE), (o.ephemeral, EPHEMERAL)].into_iter().filter(|m| m.0).fold(v, |v, m| v.marked(m.1));
        let Some(e) = &o.value else { return (marks(Value::unknown(ty)), Diags::new()) };
        if !self.enter(at.name(&format!("output.{}", o.name))) {
            return (Value::unknown(ty), Diags::new());
        }
        let cx = Cx { at: at.clone(), each: false, no_providers: false, rep: None };
        let (v, mut diags) = self.evaluate(&cx, e);
        self.leave();
        let v = v.unwrap_or_else(|| Value::unknown(ty.clone()));
        match v.convert(&ty) {
            Ok(v) => (marks(v), diags),
            Err(why) => {
                diags.push(Diag::error("Invalid result for output value", format!("The result value does not match the declared type constraint: {why}.")).at(e.r));
                (marks(Value::unknown(ty)), diags)
            }
        }
    }

    pub(super) fn component(&self, at: &At<'a>, name: &str) -> Value {
        if let Some(c) = at.node.stack.components.get(name) {
            if self.enter(at.name(&format!("component.{name}"))) {
                let cx = Cx { at: at.clone(), each: c.for_each.is_some(), no_providers: false, rep: None };
                for e in c.inputs.iter().chain(c.providers.iter().map(|p| &p.1)) {
                    self.evaluate(&cx, e);
                }
                self.leave();
            }
        }
        Value::unknown(Type::Dyn)
    }

    pub(super) fn call_result(&self, at: &At<'a>, name: &str) -> Value {
        let (Some(call), Some(callee)) = (at.node.stack.embedded.get(name), at.child(name)) else { return Value::unknown(Type::Dyn) };
        let outputs = &callee.node.stack.outputs;
        if call.for_each.is_some() {
            let types = outputs.iter().map(|(n, o)| (n.as_str().into(), Self::type_of(&o.ty))).collect();
            return Value::unknown(Type::map(Type::object(types)));
        }
        if !self.enter(at.name(&format!("stack.{name} collected outputs"))) {
            return Value::unknown(Type::Dyn);
        }
        let values = outputs.iter().map(|(n, o)| (n.as_str().into(), self.output(&callee, o).0)).collect();
        self.leave();
        Value::object(values)
    }

    /// The values a call of an embedded stack gives to its variables.
    pub(super) fn inputs(&self, cx: &Cx<'a>, callee: &At<'a>, inputs: Option<&Expr>, decl: Range) -> (BTreeMap<String, Value>, Diags) {
        let vars = &callee.node.stack.variables;
        let mut attrs = BTreeMap::new();
        let mut optional = BTreeSet::new();
        let mut defaults = BTreeMap::new();
        for (n, v) in vars {
            let name: Str = n.as_str().into();
            attrs.insert(name.clone(), Self::type_of(&v.ty));
            if let Some(d) = self.default_of(v).0 {
                optional.insert(name);
                defaults.insert(n.clone(), d);
            }
        }
        let want = Type::object_with(attrs.clone(), optional);
        let mut diags = Diags::new();
        let (given, at) = match inputs {
            Some(e) => {
                let (v, d) = self.evaluate(cx, e);
                diags.extend(d);
                (v.unwrap_or_else(|| Value::unknown(crate::value::strip_optional(&want))), e.r)
            }
            None => (Value::object(BTreeMap::new()), decl),
        };
        let object = given.convert(&want).unwrap_or_else(|why| {
            diags.push(Diag::error("Invalid input variable definitions", format!("Unsuitable input variable definitions: {why}.")).at(at));
            Value::unknown(crate::value::strip_optional(&want))
        });
        let mut out = BTreeMap::new();
        for (n, ty) in &attrs {
            let value = if object.is_known() { object.attr(n).unwrap_or_else(|| Value::null(ty.clone())) } else { Value::unknown(ty.clone()) };
            let value = if !value.is_null() {
                value
            } else if let Some(d) = defaults.get(&**n) {
                d.clone()
            } else {
                diags.push(Diag::error("Missing definition for required input variable", format!("The input variable {} is required, so cannot be omitted.", go_quote(n))).at(at));
                Value::unknown(ty.clone())
            };
            out.insert(n.to_string(), value);
        }
        (out, diags)
    }

    pub(super) fn default_of(&self, v: &config::Variable) -> (Option<Value>, Diags) {
        let Some(d) = &v.default else { return (None, Diags::new()) };
        let ty = Self::type_of(&v.ty);
        let applied = v.ty.as_ref().map_or_else(|| d.clone(), |t| t.defaults.apply(d));
        match applied.convert(&ty) {
            Ok(value) => (Some(value), Diags::new()),
            Err(why) => (Some(Value::unknown(ty)), vec![Diag::error("Invalid default value for input variable", format!("The default value does not conform to the variable's type constraint: {why}.")).at(v.decl)]),
        }
    }

    pub(super) fn for_each(&self, cx: &Cx<'a>, e: &Expr) -> Diags {
        let (value, mut diags) = self.evaluate(cx, e);
        let Some(v) = value else { return diags };
        let detail = "The for_each expression must produce either a map of any type or a set of strings. The keys of the map or the set elements will serve as unique identifiers for multiple instances of this stack.";
        let mut bad = |d: String| diags.push(Diag::error("Invalid for_each value", d).at(e.r));
        if v.deep_marks().flags().0 & SENSITIVE.0 != 0 {
            bad("Sensitive values, or values derived from sensitive values, cannot be used as for_each arguments. If used, the sensitive value could be exposed as a resource instance key.".into());
        } else if v.is_null() {
            bad(format!("{detail} The for_each expression produced a null value."));
        } else {
            match &v.ty {
                Type::Object(_) | Type::Map(_) => {}
                Type::Set(t) => {
                    if v.wholly_known() && !v.seq().is_empty() {
                        if **t != Type::Str {
                            bad(format!("{detail} \"for_each\" supports maps and sets of strings, but you have provided a set containing type {}.", t.friendly()));
                        } else {
                            for (i, _) in v.seq().iter().enumerate().filter(|x| x.1.is_null()) {
                                bad(format!("{detail} The for_each value must not contain null elements, but the element at index {i} was null."));
                            }
                        }
                    }
                }
                t if !v.wholly_known() && t.has_dyn() => {}
                _ => bad(detail.into()),
            }
        }
        diags
    }

    // ---- Declarations ----

    pub(super) fn check_lock(&self, addr: &ProviderAddr, versions: &crate::version::Constraint, at: Option<Range>) -> Option<Diag> {
        if addr.is_builtin() {
            return None;
        }
        let d = match self.locks.get(addr) {
            None => Diag::error("Provider missing from lockfile", format!("Provider {} is not in the lockfile. This provider must be in the lockfile to be used in the configuration. Please run `terraform stacks providers-lock` to update the lockfile and run this operation again with an updated configuration.", go_quote(&addr.to_string()))),
            Some(l) if !versions.to_string().is_empty() && !versions.allows(&l.version) => {
                Diag::error("Provider version doesn't match the lockfile", format!("Provider {} is locked at version {} in the dependency lockfile, but the configuration's version constraints ({versions}) do not allow that version. This usually means the version constraints were changed after the lockfile was generated. Please run `terraform stacks providers-lock` to update the lockfile and run this operation again with an updated configuration.", go_quote(&addr.to_string()), l.version))
            }
            Some(_) => return None,
        };
        Some(match at {
            Some(r) => d.at(r),
            None => d,
        })
    }

    pub(super) fn stack(&self, at: &At<'a>, out: &mut Diags) {
        let s = &at.node.stack;
        if let Some(required) = &s.required {
            for q in required.list.values() {
                if !s.providers.keys().any(|k| k.0 == q.local) {
                    out.extend(self.check_lock(&q.provider, &q.versions, None));
                }
            }
        }
        for v in s.variables.values() {
            out.extend(self.default_of(v).1);
        }
        for o in s.outputs.values() {
            out.extend(self.output(at, o).1);
        }
        for name in s.locals.keys() {
            out.extend(self.local(at, name).1);
        }
        for c in s.providers.values() {
            let required = s.required.as_ref().and_then(|q| q.list.get(&c.local.0));
            if let Some(q) = required {
                out.extend(self.provider_block(at, c, &q.provider, &q.versions));
            }
        }
        for c in s.components.values() {
            self.component_block(at, c, out);
        }
        for r in s.removed_components.values().flatten() {
            self.removed_component(at, r, out);
        }
        for call in s.embedded.values() {
            let cx = Cx { at: at.clone(), each: false, no_providers: false, rep: None };
            if let Some(e) = &call.for_each {
                out.extend(self.for_each(&cx, e));
            }
            if let Some(callee) = at.child(&call.name) {
                let cx = Cx { at: at.clone(), each: call.for_each.is_some(), no_providers: true, rep: None };
                if self.enter(at.name(&format!("stack.{} inputs", call.name))) {
                    out.extend(self.inputs(&cx, &callee, call.inputs.as_ref(), call.decl).1);
                    self.leave();
                }
                self.call_result(at, &call.name);
            }
            self.depends_on(at, &call.depends_on, out);
        }
        for r in s.removed_stacks.values().flatten() {
            let cx = Cx { at: at.clone(), each: false, no_providers: false, rep: None };
            if let Some(e) = &r.for_each {
                out.extend(self.for_each(&cx, e));
            }
            let callee = r.stacks.iter().try_fold(at.clone(), |at, t| at.child(&t.name));
            if let Some(callee) = callee {
                let cx = Cx { at: at.clone(), each: r.for_each.is_some(), no_providers: true, rep: None };
                out.extend(self.inputs(&cx, &callee, r.inputs.as_ref(), r.decl).1);
            }
        }
        for name in at.node.children.keys() {
            if let Some(child) = at.child(name) {
                self.stack(&child, out);
            }
        }
    }

    pub(super) fn provider_block(&self, at: &At<'a>, c: &config::ProviderConfig, addr: &ProviderAddr, versions: &crate::version::Constraint) -> Diags {
        if let Some(d) = self.check_lock(addr, versions, Some(c.decl)) {
            return vec![d];
        }
        let provider = match self.provider(addr) {
            Ok(p) => p,
            Err(why) => return vec![Diag::error("Failed to read provider schema", format!("Error while reading the schema for {}: {why}.", go_quote(&addr.to_string()))).at(c.decl)],
        };
        let empty = Body { attrs: Vec::new(), blocks: Vec::new(), end: c.decl, open: c.decl };
        let body = c.config.as_ref().unwrap_or(&empty);
        let cx = Cx { at: at.clone(), each: c.for_each.is_some(), no_providers: true, rep: None };
        let mut refs = Refs::new();
        body_refs(body, &provider.config, &mut refs);
        let diags = self.check(&cx, &refs);
        if !diags.is_empty() {
            return diags;
        }
        let value = match crate::decode::decode(body, &provider.config, c.decl, &Values { ev: self, cx: &cx }, &Vec::new()) {
            Ok(v) => v,
            Err(d) => return d,
        };
        match provider.validate_config(value.unmark_deep()) {
            Ok(_) => Diags::new(),
            Err(d) => d.into_iter().map(|d| d.diag).collect(),
        }
    }

    pub(super) fn depends_on(&self, at: &At<'a>, list: &[Expr], out: &mut Diags) {
        for e in list {
            for (root, steps, r) in refs_of(e) {
                let (target, range) = match parse_ref(&root, &steps, r) {
                    Ok(t) => t,
                    Err(d) => {
                        out.push(d);
                        continue;
                    }
                };
                let s = &at.node.stack;
                let (name, exists) = match &target {
                    Target::Stack(n) => (format!("stack.{n}"), s.embedded.contains_key(n)),
                    Target::Component(n) => (format!("component.{n}"), s.components.contains_key(n)),
                    _ => {
                        let written = steps.iter().take_while(|s| matches!(s, Step::Attr(..))).fold(root.to_string(), |t, s| match s {
                            Step::Attr(n, _) => format!("{t}.{n}"),
                            _ => t,
                        });
                        out.push(Diag::error("Invalid depends_on target", format!("The depends_on argument must refer to an embedded stack or component, but this reference refers to {}.", go_quote(&written))).at(range));
                        continue;
                    }
                };
                if !exists {
                    out.push(Diag::error("Invalid depends_on target", format!("The depends_on reference {} does not exist.", go_quote(&name))).at(range));
                }
                if steps.len() > 1 {
                    out.push(Diag::warning("Non-valid depends_on target", format!("The depends_on argument should refer directly to an embedded stack or component in configuration, but this reference is too deep.\n\nTerraform Stacks has simplified the reference to the nearest valid target, {}. To remove this warning, update the configuration to the same target.", go_quote(&name))).at(range));
                }
            }
        }
    }

    // ---- Components ----

    pub(super) fn component_block(&self, at: &At<'a>, c: &Component, out: &mut Diags) {
        let name = at.name(&format!("component.{}", c.name));
        let Some(source) = &c.from.resolved else { return };
        let (module, diags) = self.module_tree(source, c.from.source_r, "Can't load module for component");
        out.extend(diags);
        let Some((module, walker)) = module else { return };
        let cx = Cx { at: at.clone(), each: c.for_each.is_some(), no_providers: false, rep: None };
        if self.enter(name.clone()) {
            out.extend(self.component_inputs(&cx, c, &module).1);
            self.leave();
        }
        self.depends_on(at, &c.depends_on, out);
        self.module(&cx, &name, &c.providers, c.decl, (module, walker), out);
    }

    pub(super) fn removed_component(&self, at: &At<'a>, r: &Removed, out: &mut Diags) {
        let Some(source) = &r.from.resolved else { return };
        let (module, diags) = self.module_tree(source, r.from.source_r, "Can't load module for removed component");
        out.extend(diags);
        let Some((module, walker)) = module else { return };
        let mut name = at.path.clone();
        name.extend(r.stacks.iter().map(|t| t.name.clone()));
        let name = in_stack(&name, &format!("component.{}", r.component.as_ref().map_or("", |t| &t.name)));
        let cx = Cx { at: at.clone(), each: r.for_each.is_some(), no_providers: false, rep: None };
        self.module(&cx, &name, &r.providers, r.decl, (module, walker), out);
    }

    pub(super) fn component_inputs(&self, cx: &Cx<'a>, c: &Component, module: &Config) -> (Option<Value>, Diags) {
        let vars = &module.modules[0].vars;
        let mut diags = Diags::new();
        let (mut value, at) = match &c.inputs {
            Some(e) => {
                let (v, d) = self.evaluate(cx, e);
                diags.extend(d);
                match v {
                    Some(v) if diags.iter().all(|d| !d.error) => (v, e.r),
                    _ => return (None, diags),
                }
            }
            None => (Value::object(BTreeMap::new()), c.decl),
        };
        let mut attrs = BTreeMap::new();
        let mut optional = BTreeSet::new();
        for (n, v) in vars {
            attrs.insert(n.clone(), v.ty.clone());
            if v.default.is_some() {
                optional.insert(n.clone());
            }
        }
        if let Some(given) = value.entries().filter(|_| value.is_known() && !value.is_null()) {
            let mut all = given.clone();
            for (n, v) in vars {
                if let Some(d) = &v.default {
                    if all.get(n).is_none_or(Value::is_null) {
                        all.insert(n.clone(), d.clone());
                    }
                }
                if let Some(x) = all.get(n) {
                    let x = v.defaults.apply(x);
                    all.insert(n.clone(), x);
                }
            }
            value = Value::object(all).marked(value.marks);
        }
        let value = match value.convert(&Type::object_with(attrs, optional)) {
            Ok(v) => v,
            Err(why) => {
                diags.push(match c.inputs {
                    Some(_) => Diag::error("Invalid inputs for component", format!("Invalid input variable definition object: {why}.")),
                    None => Diag::error("Missing required inputs for component", format!("Must provide \"inputs\" argument to define the component's input variables: {why}.")),
                }.at(at));
                return (None, diags);
            }
        };
        let mut found = Vec::new();
        paths(&value, String::new(), &mut |v, _| provider_of_type(&v.ty).is_some(), &mut found);
        for path in found {
            let why = if path.is_empty() { "cannot send provider configuration reference to Terraform module input variable".into() } else { format!("{path}: cannot send provider configuration reference to Terraform module input variable") };
            diags.push(Diag::error("Invalid inputs for component", format!("Invalid input variable definition object: {why}.\n\nUse the separate \"providers\" argument to specify the provider configurations to use for this component's root module.")).at(at));
        }
        if let Some(object) = value.entries().filter(|_| value.is_known() && !value.is_null()) {
            for (n, _) in vars.iter().filter(|v| !v.1.ephemeral) {
                let Some(v) = object.get(n) else { continue };
                let mut found = Vec::new();
                paths(v, String::new(), &mut |_, marks| marks & EPHEMERAL.0 != 0, &mut found);
                for path in found {
                    let detail = if path.is_empty() {
                        format!("The input variable {} does not accept ephemeral values.", go_quote(n))
                    } else {
                        format!("The input variable {} does not accept ephemeral values, so the value for {path} is not compatible.", go_quote(n))
                    };
                    diags.push(Diag::error("Ephemeral value not allowed", detail).at(at));
                }
            }
        }
        (Some(value), diags)
    }

    /// Loads the module of a component from the source bundle.
    pub(super) fn module_tree(&self, source: &Final, source_r: Range, what: &str) -> (Option<(Config, Walker<'a>)>, Diags) {
        let dir = self.bundle.path_of(source).ok().filter(|d| has_config(d));
        let Some(dir) = dir else {
            return (None, vec![Diag::error(what, format!("The source location {source} does not contain a Terraform module.")).at(source_r)]);
        };
        let mut walker = Walker { bundle: self.bundle, sources: BTreeMap::from([(String::new(), source.clone())]), dirs: vec![(dir.clone(), source.clone())] };
        let loaded = crate::config::load_with(&dir, &mut walker, &|_| Ok(Default::default()), false);
        let (config, mut diags) = match loaded {
            Ok(c) => {
                let warnings = c.warnings.clone();
                (Some(c), warnings)
            }
            Err(d) => (None, d),
        };
        if let Some(c) = &config {
            diags.extend(incompatible(c));
        }
        for d in &mut diags {
            walker.rename(d);
        }
        (config.map(|c| (c, walker)), diags)
    }

    /// Checks the providers a component passes to its module, then validates
    /// the module itself.
    pub(super) fn module(&self, cx: &Cx<'a>, name: &str, given: &[(config::Local, Expr)], decl: Range, (module, walker): (Config, Walker), out: &mut Diags) {
        let root = &module.modules[0];
        let mut needed: BTreeMap<(ProviderAddr, String), (String, bool)> = BTreeMap::new();
        let mut all: BTreeSet<ProviderAddr> = BTreeSet::new();
        let mut need = |addr: ProviderAddr, local: &str, alias: Option<&str>| {
            let alias = alias.unwrap_or("");
            if !root.providers.keys().any(|k| &*k.0 == local && k.1.as_deref().unwrap_or("") == alias) {
                let explicit = root.required.contains_key(local);
                needed.entry((addr, alias.to_string())).or_insert((local.to_string(), explicit));
            }
        };
        for (m, md) in module.modules.iter().enumerate() {
            all.extend(md.required.values().map(|r| r.0.clone()));
            for k in md.resources.keys() {
                let p = crate::graph::resource_provider(&module, m, k);
                all.insert(p.addr.clone());
                if p.module == 0 {
                    need(p.addr, &p.key.0, p.key.1.as_deref());
                }
            }
        }
        for (local, alias, _) in &root.expects {
            let addr = root.required.get(local).map(|r| r.0.clone()).unwrap_or_else(|| crate::graph::provider_ref(&module, 0, (local.clone(), alias.clone())).addr);
            need(addr, local, alias.as_deref());
        }
        let mut diags = Diags::new();
        for ((addr, alias), (local, explicit)) in &needed {
            let slot = if alias.is_empty() { local.clone() } else { format!("{local}.{alias}") };
            let Some((_, e)) = given.iter().find(|((l, a), _)| l == local && a == alias) else {
                diags.push(Diag::error("Missing required provider configuration", format!("The root module for {name} requires a provider configuration named {} for provider {}, which is not assigned in the block's \"providers\" argument.", go_quote(&slot), go_quote(&addr.display()))).at(decl));
                continue;
            };
            let (value, d) = self.evaluate(cx, e);
            let failed = d.iter().any(|d| d.error);
            diags.extend(d);
            let Some(value) = value.filter(|_| !failed) else { continue };
            if let Some(actual) = provider_of_type(&value.ty) {
                if actual != addr.display() {
                    let stack = &cx.at.node.stack;
                    let by_type = stack.required.as_ref().and_then(|q| q.list.values().find(|q| q.provider == *addr)).map(|q| q.local.clone());
                    let by_name = stack.required.as_ref().is_some_and(|q| q.list.contains_key(local));
                    let hint = match (&by_type, by_name) {
                        (None, false) => "\n\nDeclare the required provider in the stack's required_providers block, and then assign a configuration for that provider in this block's \"providers\" argument.".to_string(),
                        (Some(n), false) => format!("\n\nThis stack has a configured provider of the correct type under the name {}. Update this block's \"providers\" argument to reference this provider.", go_quote(n)),
                        (None, true) if !explicit => format!("\n\nThe module does not declare a source address for {} in its required_providers block, so Terraform assumed {} for backward-compatibility with older versions of Terraform", go_quote(local), go_quote(&addr.display())),
                        _ => String::new(),
                    };
                    let actual = ProviderAddr::source(actual).map_or_else(|_| actual.to_string(), |a| a.to_string());
                    diags.push(Diag::error("Invalid provider configuration", format!("The provider configuration slot {} requires a configuration for provider {}, not for provider {}.{hint}", go_quote(&slot), go_quote(&addr.to_string()), go_quote(&actual))).at(e.r));
                }
            } else if !(value.ty == Type::Dyn && !value.is_known()) {
                diags.push(Diag::error("Invalid provider configuration", format!("The provider configuration slot {slot} requires a configuration for provider {}.", go_quote(&addr.to_string()))).at(e.r));
            }
        }
        let failed = diags.iter().any(|d| d.error);
        out.append(&mut diags);
        if failed {
            return;
        }
        // What the lock file does not cover is reported by the provider blocks.
        if all.iter().any(|a| !a.is_builtin() && !self.locks.contains_key(a)) {
            return;
        }
        for addr in &all {
            if let Err(why) = self.provider(addr) {
                out.push(Diag::error("Provider initialization error", format!("Failed to fetch the provider schema for {addr}: {why}.")).at(decl));
                return;
            }
        }
        let opts = Opts {
            parallelism: 10, minimal: false, refresh: true, destroy: false, refresh_only: false, targets: Vec::new(), excludes: Vec::new(), replace: Vec::new(), generate: None, invoke: None,
            workspace: "default".into(), color: false, vars: BTreeMap::new(), plan_time: self.now,
        };
        let found = match Core::new(module, opts, self.factories.plugins.clone(), Default::default()) {
            Ok(core) => {
                crate::commands::validate_all(&core);
                crate::cli::drain(&core)
            }
            Err(d) => d,
        };
        for mut d in found {
            walker.rename(&mut d);
            if !out.contains(&d) {
                out.push(d);
            }
        }
    }
}

/// The smallest operation or call that the part of `e` at `r` belongs to.
fn enclosing(e: &Expr, r: Range) -> Option<Range> {
    let mut best: Option<Range> = None;
    e.visit(&mut |x| {
        let outer = x.r.file == r.file && x.r.start <= r.start && r.end <= x.r.end && (x.r.start, x.r.end) != (r.start, r.end);
        let operation = matches!(x.k, Ek::Bin(..) | Ek::Neg(_) | Ek::Not(_) | Ek::Call { .. });
        if outer && operation && best.is_none_or(|b| x.r.end - x.r.start < b.end - b.start) {
            best = Some(x.r);
        }
    });
    best
}

/// Every place inside a value that `test` picks out, written as a path.
pub(super) fn paths(v: &Value, at: String, test: &mut dyn FnMut(&Value, u32) -> bool, out: &mut Vec<String>) {
    if test(v, v.marks.0) {
        out.push(at);
        return;
    }
    if let Some(m) = v.entries() {
        for (k, x) in m {
            let next = if matches!(v.ty, Type::Map(_)) { format!("{at}[{}]", go_quote(k)) } else { format!("{at}.{k}") };
            paths(x, next, test, out);
        }
    } else {
        for (i, x) in v.seq().iter().enumerate() {
            paths(x, format!("{at}[{i}]"), test, out);
        }
    }
}

pub(super) fn has_config(dir: &Path) -> bool {
    std::fs::read_dir(dir).into_iter().flatten().flatten().any(|e| {
        let n = e.file_name().to_string_lossy().into_owned();
        (n.ends_with(".tf") || n.ends_with(".tf.json")) && !n.starts_with(['.', '#']) && !n.ends_with('~') && e.path().is_file()
    })
}

/// What a module may do on its own but not as part of a stack.
pub(super) fn incompatible(c: &Config) -> Diags {
    let mut out = Diags::new();
    for (i, m) in c.modules.iter().enumerate() {
        for p in m.providers.values() {
            let detail = if i == 0 {
                "A module used as a stack component must have all of its provider configurations passed from the stack configuration, using the \"providers\" argument within the component configuration block."
            } else {
                "This module is not compatible with Terraform Stacks, because it declares an inline provider configuration.\n\nTo be used with stacks, this module must instead accept provider configurations from its caller."
            };
            out.push(Diag::error("Inline provider configuration not allowed", detail).at(p.range));
        }
        for v in m.vars.values().filter(|v| v.constant) {
            out.push(Diag::error("Const variable not supported in stacks", "Variables with const = true are not supported in modules used as stack components. Const variables are evaluated during configuration loading, which is not supported in the stacks runtime.").at(v.range));
        }
    }
    out
}

/// Finds the modules a component's module calls, inside the source bundle.
pub(super) struct Walker<'a> {
    pub(super) bundle: &'a Bundle,
    /// The address of each module, by its path.
    pub(super) sources: BTreeMap<String, Final>,
    pub(super) dirs: Vec<(PathBuf, Final)>,
}

impl Walker<'_> {
    /// Names a problem's file by its source address rather than by where the
    /// bundle keeps it.
    pub(super) fn rename(&self, d: &mut Diag) {
        let Some(r) = &mut d.range else { return };
        let Some(src) = hcl::source(r.file) else { return };
        let found = self.dirs.iter().filter_map(|(dir, source)| {
            let dir = crate::loader::display_name(dir);
            let rest = src.name.strip_prefix(&dir)?.trim_start_matches(['/', '\\']);
            (!rest.contains(['/', '\\'])).then_some((source, rest.to_string()))
        });
        if let Some((source, file)) = found.into_iter().next() {
            if let Ok(full) = source.relative(&file) {
                r.file = hcl::add_source(&full.to_string(), &src.text);
            }
        }
    }
}

impl ModuleSource for Walker<'_> {
    fn locate(&mut self, path: &[Str], source: &str, version: Option<&str>, _: &Path, at: Range) -> Result<PathBuf, Diag> {
        let what = "Can't load module for component";
        let name = path.iter().map(|p| format!("module.{p}")).collect::<Vec<_>>().join(".");
        let parent = path[..path.len().saturating_sub(1)].join("/");
        let invalid = |e: String| Diag::error(what, format!("Invalid source address: {e}.")).at(at);
        let resolved = match Source::parse(source).map_err(invalid)? {
            Source::Local(rel) => match self.sources.get(&parent) {
                Some(p) => p.relative(&rel).map_err(|e| Diag::error(what, format!("Unable to determine absolute source address: {e}.")).at(at))?,
                None => return Err(Diag::error(what, format!("Unable to determine absolute source address: unexpected missing source address for module parent {}.", go_quote(&parent))).at(at)),
            },
            Source::Remote { package, sub } => Final::Remote { package, sub },
            Source::Registry { package, sub } => {
                let want = match version {
                    Some(v) => crate::version::Constraint::parse(v).map_err(|e| invalid(format!("invalid version constraints: {e}")))?,
                    None => Default::default(),
                };
                let newest = crate::registry::newest(&self.bundle.registry_versions(&package), &want);
                let version = newest.or_else(|| crate::version::Version::parse("0.0.0")).ok_or_else(|| invalid("no versions".into()))?;
                Final::Registry { package, version, sub }
            }
        };
        let failed = |e: String| Diag::error(what, format!("Failed to load this component's module {name}: {e}.")).at(at);
        let dir = self.bundle.path_of(&resolved).map_err(failed)?;
        if !dir.is_dir() {
            return Err(failed(format!("{} is not a directory", dir.display())));
        }
        self.sources.insert(path.join("/"), resolved.clone());
        self.dirs.push((dir.clone(), resolved));
        Ok(dir)
    }
}

/// Puts problems in the order they are reported in: warnings first, then by
/// place.
pub fn sort(diags: &mut Diags) {
    diags.sort_by_cached_key(|d| {
        let place = d.range.and_then(|r| {
            let s = hcl::source(r.file)?;
            Some((s.name.matches(std::path::MAIN_SEPARATOR).count(), s.name.clone(), r.start, r.end))
        });
        (d.error, place)
    });
}

/// Everything wrong with a configuration that can be told without planning.
pub fn validate(root: &Node, bundle: &Bundle, locks: &Locks, factories: &Factories) -> Diags {
    let ev = Ev { root, bundle, locks, factories, busy: Default::default(), cycle: Default::default(), memo: Default::default(), started: Default::default(), now: crate::funcs::now(), run: None };
    let mut out = Diags::new();
    ev.stack(&At { node: root, path: Vec::new(), inst: Vec::new() }, &mut out);
    out.extend(ev.cycle.borrow_mut().take());
    sort(&mut out);
    out
}
