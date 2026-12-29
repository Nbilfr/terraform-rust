//! Planning a stack: every component instance is planned by the engine that
//! plans a single configuration, fed with what the others came to.

use super::addr::Key;
use super::apply;
use super::config::{self, Component, Node, Removed};
use super::data::{self, Comp, ComponentState, Instance, StackInst, StackState};
use super::validate::{has_config, parse_ref, provider_type, refs_of, At, Cx, Ev, Target, Walker};
use crate::config::Config;
use crate::core::{lock, Change, Core, Opts, Reason, STOP};
use crate::diag::{Diag, Diags};
use crate::hcl::{Expr, Range};
use crate::provider::Provider;
use crate::registry::ProviderAddr;
use crate::render::Action;
use crate::state::{Inst, State};
use crate::value::{Type, Value, EPHEMERAL, SENSITIVE};
use crate::wire::Msg;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::atomic::Ordering;
use std::sync::Arc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Normal,
    RefreshOnly,
    Destroy,
}

impl Mode {
    /// The number `tfplan.Mode` has for it.
    fn number(self) -> i64 {
        match self {
            Mode::Normal => 0,
            Mode::Destroy => 1,
            Mode::RefreshOnly => 2,
        }
    }
}

/// What planning reports, already encoded.
pub enum Event {
    /// A `PlannedChange`.
    Planned(Vec<u8>),
    /// An `AppliedChange`.
    Applied(Vec<u8>),
    /// A `StackChangeProgress`.
    Progress(Vec<u8>),
    Diag(Diag),
}

/// What a component instance came to.
pub struct Outcome {
    pub outputs: Value,
    /// Nothing was put off.
    pub complete: bool,
}

/// Where a provider configuration instance is declared.
pub(super) struct Slot<'a> {
    at: At<'a>,
    local: config::Local,
    rep: Option<(Value, Value)>,
    unknown: bool,
}

pub(super) type Each = Vec<(Key, Option<(Value, Value)>)>;

pub struct Run<'a> {
    /// Set when a plan is being carried out rather than made.
    pub(super) applying: Option<super::apply::Applying<'a>>,
    /// Set when neither happens, and values come from what is there.
    pub(super) inspecting: bool,
    pub(super) state: &'a StackState,
    pub(super) inputs: &'a BTreeMap<String, Value>,
    pub(super) mode: Mode,
    pub(super) emit: &'a dyn Fn(Event),
    pub(super) failed: RefCell<bool>,
    /// What has been reported, so that nothing is said twice.
    pub(super) said: RefCell<BTreeSet<String>>,
    pub(super) outcomes: RefCell<BTreeMap<Instance, Rc<Outcome>>>,
    pub(super) refreshes: RefCell<BTreeMap<Instance, Option<Rc<Planned>>>>,
    pub(super) expanded: RefCell<BTreeMap<Comp, Rc<Each>>>,
    pub(super) announced: RefCell<BTreeSet<Comp>>,
    pub(super) providers: RefCell<BTreeMap<String, Result<Arc<Provider>, ()>>>,
    pub(super) slots: RefCell<BTreeMap<String, Rc<Slot<'a>>>>,
}

pub(super) fn stack_inst(at: &At) -> StackInst {
    at.path.iter().cloned().zip(at.inst.iter().map(|i| i.0.clone())).collect()
}

fn unknown_each() -> Each {
    vec![(Key::Wildcard, Some((Value::unknown(Type::Str).not_null(), Value::unknown(Type::Dyn))))]
}

pub(super) fn msg_status(comp: &Instance, status: i64) -> Vec<u8> {
    Msg::new().msg(1, &Msg::new().msg(1, &in_addr(comp).0).int(2, status).0).0
}

pub(super) fn in_addr(i: &Instance) -> Msg {
    Msg::new().str(1, &i.config()).str(2, &i.to_string())
}

pub(super) const PENDING: i64 = 1;
pub(super) const PLANNING: i64 = 2;
pub(super) const PLANNED: i64 = 3;
pub(super) const ERRORED: i64 = 6;
pub(super) const DEFERRED: i64 = 7;

/// The `ChangeType`s of an action.
fn change_types(a: Action) -> &'static [u8] {
    match a {
        Action::NoOp => &[0],
        Action::Read => &[1],
        Action::Create => &[2],
        Action::Update => &[3],
        Action::Delete => &[4],
        Action::Forget => &[5],
        Action::DeleteThenCreate => &[4, 2],
        Action::CreateThenDelete => &[2, 4],
        Action::ForgetThenCreate => &[5, 2],
        Action::CreateThenForget => &[2, 5],
    }
}

/// The number `tfplan.Action` has for an action.
pub(super) fn action_number(a: Action) -> i64 {
    match a {
        Action::NoOp => 0,
        Action::Create => 1,
        Action::Read => 2,
        Action::Update => 3,
        Action::Delete => 5,
        Action::DeleteThenCreate => 6,
        Action::CreateThenDelete => 7,
        Action::Forget => 8,
        Action::CreateThenForget => 9,
        Action::ForgetThenCreate => 10,
    }
}

/// Adds the packed repeated enum, which is written even when it is `[0]`.
fn actions(m: Msg, field: u32, a: Action) -> Msg {
    m.msg(field, change_types(a))
}

fn reason(c: &Change) -> (i64, &'static str) {
    let replaced = matches!(c.action, Action::DeleteThenCreate | Action::CreateThenDelete);
    match c.reason {
        Reason::None if replaced && !c.replace.is_empty() => (3, "ResourceInstanceReplaceBecauseCannotUpdate"),
        Reason::None => (0, "ResourceInstanceChangeNoReason"),
        Reason::Tainted => (1, "ResourceInstanceReplaceBecauseTainted"),
        Reason::Requested => (2, "ResourceInstanceReplaceByRequest"),
        Reason::Triggers => (9, "ResourceInstanceReplaceByTriggers"),
        Reason::NoConfig => (4, "ResourceInstanceDeleteBecauseNoResourceConfig"),
        Reason::WrongRepetition => (5, "ResourceInstanceDeleteBecauseWrongRepetition"),
        Reason::CountIndex => (6, "ResourceInstanceDeleteBecauseCountIndex"),
        Reason::EachKey => (7, "ResourceInstanceDeleteBecauseEachKey"),
        Reason::NoModule => (8, "ResourceInstanceDeleteBecauseNoModule"),
        Reason::ConfigUnknown => (10, "ResourceInstanceReadBecauseConfigUnknown"),
        Reason::DepPending => (11, "ResourceInstanceReadBecauseDependencyPending"),
    }
}

/// `Deferred.Reason`.

#[derive(Default)]
pub(super) struct Counts {
    pub add: i64,
    pub change: i64,
    pub import: i64,
    pub remove: i64,
    pub defer: i64,
    pub moved: i64,
    pub forget: i64,
    pub invoked: i64,
}

impl Counts {
    pub fn count(&mut self, a: Action) {
        match a {
            Action::Create => self.add += 1,
            Action::Delete => self.remove += 1,
            Action::Update => self.change += 1,
            Action::CreateThenDelete | Action::DeleteThenCreate => (self.add, self.remove) = (self.add + 1, self.remove + 1),
            Action::Forget => self.forget += 1,
            Action::ForgetThenCreate | Action::CreateThenForget => (self.add, self.forget) = (self.add + 1, self.forget + 1),
            Action::NoOp | Action::Read => {}
        }
    }

    pub fn message(&self, i: &Instance) -> Vec<u8> {
        let total = self.add + self.change + self.import + self.remove + self.defer + self.moved + self.forget + self.invoked;
        let m = Msg::new().msg(1, &in_addr(i).0).int(2, total).int(3, self.add).int(4, self.change).int(5, self.import).int(6, self.remove).int(7, self.defer).int(8, self.moved).int(9, self.forget).int(10, self.invoked);
        Msg::new().msg(6, &m.0).0
    }
}

/// The records a `PlannedChange` holds and what is said about them.
fn planned(raws: &[Vec<u8>], descriptions: &[Msg]) -> Vec<u8> {
    let m = raws.iter().fold(Msg::new(), |m, r| m.msg(1, r));
    descriptions.iter().fold(m, |m, d| m.msg(2, &d.0)).0
}

fn record(name: &str, body: Msg) -> Vec<u8> {
    data::any(&format!("tfstackdata1.{name}"), &body.0)
}

fn change_values(old: &Value, new: &Value, ty: &Type) -> Msg {
    Msg::new().msg(1, &data::rpc_value(old, ty)).msg(2, &data::rpc_value(new, ty))
}

pub(super) fn entry(name: &str, value: &[u8]) -> Msg {
    Msg::new().str(1, name).msg(2, value)
}

fn same(a: &Value, b: &Value) -> bool {
    a.wholly_known() && b.wholly_known() && a.unmark_deep().raw_eq(&b.unmark_deep()) && format!("{:?}", crate::state::marked_paths(a)) == format!("{:?}", crate::state::marked_paths(b))
}

/// What makes one problem the same as another.
pub(super) fn said(d: &Diag) -> String {
    let place = d.range.and_then(|r| crate::hcl::source(r.file).map(|s| format!("{}:{}-{}", s.name, r.start, r.end)));
    format!("{} {} {} {place:?}", d.error, d.summary, d.detail)
}

/// The engine's state of one component instance.
pub(super) fn module_state(c: Option<&ComponentState>) -> State {
    let mut s = State::default();
    let Some(c) = c else { return s };
    // Outputs are not carried over: each plan states them anew.
    for ((addr, deposed), (obj, provider)) in &c.objects {
        let i = s.resources.entry(addr.clone()).or_insert_with(Inst::default);
        i.provider = provider.clone();
        match deposed {
            Some(k) => drop(i.deposed.insert(k.clone(), obj.clone())),
            None => i.current = Some(obj.clone()),
        }
    }
    s
}

pub(super) fn objects(s: &State) -> impl Iterator<Item = (crate::state::Addr, Option<String>, &crate::state::Obj, &str)> {
    s.resources.iter().flat_map(|(a, i)| {
        let current = i.current.iter().map(move |o| (a.clone(), None, o, i.provider.as_str()));
        current.chain(i.deposed.iter().map(move |(k, o)| (a.clone(), Some(k.clone()), o, i.provider.as_str())))
    })
}

/// `check_results` of a state file as `tfplan.CheckResults`.
fn check_results(j: &crate::json::Json) -> Vec<Vec<u8>> {
    use crate::json::Json;
    let text = |j: &Json, k: &str| j.get(k).and_then(Json::as_str).unwrap_or("").to_string();
    let status = |s: String| match &*s {
        "pass" => 1,
        "fail" => 2,
        "error" => 3,
        _ => 0,
    };
    j.as_arr().iter().map(|c| {
        let kind = match &*text(c, "object_kind") {
            "resource" => 1,
            "output" => 2,
            "check" => 3,
            "var" => 4,
            _ => 0,
        };
        let m = Msg::new().int(1, kind).str(2, &text(c, "config_addr")).int(3, status(text(c, "status")));
        c.get("objects").map(Json::as_arr).unwrap_or(&[]).iter().fold(m, |m, o| {
            let r = Msg::new().str(1, &text(o, "object_addr")).int(2, status(text(o, "status")));
            let r = o.get("failure_messages").map(Json::as_arr).unwrap_or(&[]).iter().filter_map(Json::as_str).fold(r, |r, s| r.str(3, s));
            m.msg(4, &r.0)
        }).0
    }).collect()
}

/// The provider of a configuration address such as `provider["x/y/z"].a`.
pub(super) fn of_config(s: &str) -> Option<ProviderAddr> {
    let at = s.find("provider[\"")?;
    ProviderAddr::parse(s[at + 10..].split_once("\"]")?.0).ok()
}

fn import_id(by: &crate::imports::By) -> String {
    match by {
        crate::imports::By::Id(i) => i.clone(),
        crate::imports::By::Identity(_) => String::new(),
    }
}

/// Runs work of the engine, telling its providers when it has to stop early.
pub(super) fn interruptible<T>(core: &Core, f: impl FnOnce() -> T) -> T {
    let done = std::sync::atomic::AtomicBool::new(false);
    std::thread::scope(|s| {
        let watcher = s.spawn(|| {
            while !done.load(Ordering::Relaxed) {
                if STOP.load(Ordering::Relaxed) {
                    core.stop_providers();
                    core.external.values().for_each(|p| p.stop());
                    return;
                }
                std::thread::park_timeout(std::time::Duration::from_millis(100));
            }
        });
        let r = f();
        done.store(true, Ordering::Relaxed);
        watcher.thread().unpark();
        r
    })
}

/// Everything the engine found out about one component instance.
pub(super) struct Planned {
    core: Core,
    outputs: BTreeMap<String, Value>,
    failed: bool,
}

impl<'a> Ev<'a> {
    pub(super) fn r(&self) -> &Run<'a> {
        self.run.as_ref().expect("planning")
    }

    pub(super) fn report(&self, d: Diag) {
        if !self.r().said.borrow_mut().insert(said(&d)) {
            return;
        }
        if d.error {
            *self.r().failed.borrow_mut() = true;
        }
        (self.r().emit)(Event::Diag(d));
    }

    /// Reports what one run of the engine found. That may well say the same
    /// of several things, all of which count.
    pub(super) fn report_run(&self, d: Diags) -> bool {
        let bad = d.iter().any(|d| d.error);
        let new: Diags = d.into_iter().filter(|d| !self.r().said.borrow().contains(&said(d))).collect();
        *self.r().failed.borrow_mut() |= new.iter().any(|d| d.error);
        for d in new {
            self.r().said.borrow_mut().insert(said(&d));
            (self.r().emit)(Event::Diag(d));
        }
        bad
    }

    pub(super) fn report_all(&self, d: Diags) -> bool {
        let bad = d.iter().any(|d| d.error);
        d.into_iter().for_each(|d| self.report(d));
        bad
    }

    pub(super) fn event(&self, e: Event) {
        (self.r().emit)(e);
    }

    /// The real value of a name, where planning knows better than validation.
    pub(super) fn live(&self, cx: &Cx<'a>, target: &Target) -> Option<Value> {
        let at = &cx.at;
        Some(match target {
            Target::Var(n) if at.path.is_empty() => self.root_input(n),
            Target::Component(n) => self.component_value(at, n),
            Target::Stack(n) => self.call_value(at, n),
            Target::Provider(t, n) => self.provider_value(at, t, n),
            Target::EachKey => cx.rep.as_ref()?.0.clone(),
            Target::EachValue => cx.rep.as_ref()?.1.clone(),
            Target::Applying => Value::bool(self.r().applying.is_some()).marked(EPHEMERAL),
            _ => return None,
        })
    }

    pub(super) fn root_input(&self, name: &str) -> Value {
        let Some(v) = self.root.stack.variables.get(name) else { return Value::unknown(Type::Dyn) };
        let ty = v.ty.as_ref().map_or(Type::Dyn, |t| t.ty.clone());
        let given = self.r().inputs.get(name).filter(|g| !g.is_null());
        let value = match given {
            Some(g) => {
                let applied = v.ty.as_ref().map_or_else(|| g.clone(), |t| t.defaults.apply(g));
                applied.convert(&ty).unwrap_or_else(|why| {
                    self.report(Diag::error("Invalid value for root input variable", format!("Cannot use the given value for input variable {}: {why}.", crate::value::go_quote(name))));
                    Value::unknown(ty.clone())
                })
            }
            None if self.r().inspecting && !self.r().inputs.contains_key(name) => Value::unknown(ty.clone()),
            None => self.default_of(v).0.unwrap_or_else(|| Value::unknown(ty.clone())),
        };
        let marks = [(v.sensitive, SENSITIVE), (v.ephemeral, EPHEMERAL)];
        marks.into_iter().filter(|m| m.0).fold(value, |v, m| v.marked(m.1))
    }

    /// The instances a `for_each` makes.
    fn each(&self, cx: &Cx<'a>, e: Option<&Expr>) -> Each {
        let Some(e) = e else { return vec![(Key::None, None)] };
        if self.report_all(self.for_each(cx, e)) {
            return Vec::new();
        }
        let Some(v) = self.evaluate(cx, e).0 else { return Vec::new() };
        let v = v.unmark_deep();
        if !v.is_known() {
            return unknown_each();
        }
        match (v.entries(), &v.ty) {
            (Some(m), _) => m.iter().map(|(k, x)| (Key::Str(k.to_string()), Some((Value::str(k), x.clone())))).collect(),
            (None, Type::Set(_)) if !v.wholly_known() => unknown_each(),
            (None, _) => v.seq().iter().filter_map(|x| x.as_str().map(|s| (Key::Str(s.to_string()), Some((x.clone(), x.clone()))))).collect(),
        }
    }

    // ---- Embedded stacks ----

    pub(super) fn calls(&self, at: &At<'a>, name: &str) -> Vec<(At<'a>, Key)> {
        let (Some(call), Some(callee)) = (at.node.stack.embedded.get(name), at.child(name)) else { return Vec::new() };
        let cx = Cx { at: at.clone(), each: false, no_providers: false, rep: None };
        self.each(&cx, call.for_each.as_ref()).into_iter().map(|(key, rep)| {
            let mut child = callee.clone();
            if let Some(last) = child.inst.last_mut() {
                *last = (key.clone(), rep);
            }
            (child, key)
        }).collect()
    }

    fn call_value(&self, at: &At<'a>, name: &str) -> Value {
        let Some(call) = at.node.stack.embedded.get(name) else { return Value::unknown(Type::Dyn) };
        if !self.enter(at.name(&format!("stack.{name} collected outputs"))) {
            return Value::unknown(Type::Dyn);
        }
        let calls = self.calls(at, name);
        let outputs = |child: &At<'a>| Value::object(child.node.stack.outputs.iter().map(|(n, o)| (n.as_str().into(), self.output(child, o).0)).collect());
        let result = || at.child(name).map_or(Type::Dyn, |c| Type::object(c.node.stack.outputs.iter().map(|(n, o)| (n.as_str().into(), crate::value::strip_optional(&Self::type_of(&o.ty)))).collect()));
        let value = if call.for_each.is_none() {
            calls.first().map_or_else(|| Value::unknown(result()), |c| outputs(&c.0))
        } else if calls.iter().any(|c| c.1 == Key::Wildcard) {
            Value::unknown(Type::map(result()))
        } else {
            let all: BTreeMap<crate::value::Str, Value> = calls.iter().filter_map(|c| match &c.1 {
                Key::Str(k) => Some((k.as_str().into(), outputs(&c.0))),
                _ => None,
            }).collect();
            // Outputs of any type may differ between instances, which a map
            // cannot hold.
            match all.values().next().map(|v| v.ty.clone()) {
                None => Value::map(result(), all),
                Some(t) if all.values().all(|v| v.ty == t) => Value::map(t, all),
                Some(_) => Value::object(all),
            }
        };
        self.leave();
        value
    }

    // ---- Providers ----

    fn provider_value(&self, at: &At<'a>, ty: &str, name: &str) -> Value {
        let local = (ty.to_string(), name.to_string());
        let Some(c) = at.node.stack.providers.get(&local) else { return Value::unknown(Type::Dyn) };
        let Some(addr) = c.provider.as_ref() else { return Value::unknown(Type::Dyn) };
        let cx = Cx { at: at.clone(), each: false, no_providers: true, rep: None };
        let token = |key: &Key, rep: Option<(Value, Value)>, unknown: bool| {
            let id = format!("{}\u{1f}{ty}\u{1f}{name}\u{1f}{key}", data::stack_prefix(&stack_inst(at)));
            self.r().slots.borrow_mut().entry(id.clone()).or_insert_with(|| Rc::new(Slot { at: at.clone(), local: local.clone(), rep, unknown }));
            let attr = provider_type(addr);
            let Type::Object(o) = &attr else { return Value::unknown(Type::Dyn) };
            Value::object(o.attrs.keys().map(|k| (k.clone(), Value::str(&id))).collect())
        };
        if c.for_each.is_none() {
            return token(&Key::None, None, false);
        }
        let each = self.each(&cx, c.for_each.as_ref());
        if each.iter().any(|e| e.0 == Key::Wildcard) {
            return token(&Key::Wildcard, Some((Value::unknown(Type::Str).not_null(), Value::unknown(Type::Dyn))), true);
        }
        Value::object(each.into_iter().filter_map(|(key, rep)| match &key {
            Key::Str(k) => Some((k.as_str().into(), token(&key, rep, false))),
            _ => None,
        }).collect())
    }

    fn start(&self, addr: &ProviderAddr) -> Result<Arc<Provider>, String> {
        if !self.factories.has(addr) {
            return Err("provider is not available in this execution context".into());
        }
        Provider::start(addr, self.factories.plugins.get(addr).map(std::path::PathBuf::as_path), &Default::default())
            .map(Arc::new)
            .map_err(|d| d.first().map_or_else(String::new, |d| d.detail.clone()))
    }

    /// Starts and configures one provider configuration instance, once.
    fn configured(&self, id: &str) -> Result<Arc<Provider>, ()> {
        if let Some(p) = self.r().providers.borrow().get(id) {
            return p.clone();
        }
        let done = self.configure(id);
        self.r().providers.borrow_mut().insert(id.to_string(), done.clone());
        done
    }

    fn configure(&self, id: &str) -> Result<Arc<Provider>, ()> {
        let slot = self.r().slots.borrow().get(id).cloned().ok_or(())?;
        let c = slot.at.node.stack.providers.get(&slot.local).ok_or(())?;
        let addr = c.provider.clone().ok_or(())?;
        let fresh = self.start(&addr).map_err(|why| self.report(Diag::error("Provider initialization error", format!("Failed to initialize provider {addr}: {why}.")).at(c.decl)))?;
        if slot.unknown {
            return Ok(Arc::new(Provider::unknown(fresh)));
        }
        let empty = crate::hcl::Body { attrs: Vec::new(), blocks: Vec::new(), end: c.decl, open: c.decl };
        let body = c.config.as_ref().unwrap_or(&empty);
        let cx = Cx { at: slot.at.clone(), each: c.for_each.is_some(), no_providers: true, rep: slot.rep.clone() };
        let value = crate::decode::decode(body, &fresh.config, c.decl, &super::validate::Values { ev: self, cx: &cx }, &Vec::new()).map_err(|d| {
            self.report_all(d);
        })?;
        let checked = fresh.validate_config(value.unmark_deep()).map_err(|d| {
            self.report_all(d.into_iter().map(|d| d.diag).collect());
        })?;
        let problems: Diags = fresh.configure(&checked).into_iter().map(|d| d.diag).collect();
        if self.report_all(problems) {
            return Err(());
        }
        Ok(fresh)
    }

    // ---- Components ----

    pub(super) fn component_each(&self, at: &At<'a>, c: &'a Component) -> Rc<Each> {
        let comp = Comp { stack: stack_inst(at), name: c.name.clone() };
        if let Some(e) = self.r().expanded.borrow().get(&comp) {
            return e.clone();
        }
        let cx = Cx { at: at.clone(), each: false, no_providers: false, rep: None };
        let each = Rc::new(self.each(&cx, c.for_each.as_ref()));
        self.r().expanded.borrow_mut().insert(comp.clone(), each.clone());
        if self.r().announced.borrow_mut().insert(comp.clone()) {
            let m = each.iter().fold(Msg::new().str(1, &comp.to_string()), |m, (k, _)| m.str(2, &Instance { comp: comp.clone(), key: k.clone() }.to_string()));
            self.event(Event::Progress(Msg::new().msg(7, &m.0).0));
        }
        each
    }

    fn component_value(&self, at: &At<'a>, name: &str) -> Value {
        let any = Value::unknown(Type::Dyn);
        let Some(c) = at.node.stack.components.get(name) else { return any };
        let each = self.component_each(at, c);
        let outputs = |k: &Key, rep: &Option<(Value, Value)>| match self.r().applying {
            Some(_) => self.applied_value(at, c, k, rep),
            // A snapshot is read without the outputs of its components.
            None if self.r().inspecting => {
                let module = self.load_module(&c.from, "Can't load module for component");
                module.map_or(Value::unknown(Type::Dyn), |(m, _)| Value::object(m.modules[0].outputs.keys().map(|n| (n.clone(), Value::unknown(Type::Dyn))).collect()))
            }
            None if self.r().mode == Mode::Destroy => {
                Value::object(self.last_outputs(at, c, k, rep).into_iter().map(|(n, v)| (n.as_str().into(), v)).collect())
            }
            None => self.instance(at, c, k, rep).outputs.clone(),
        };
        if c.for_each.is_none() {
            return each.first().map_or(any, |(k, rep)| outputs(k, rep));
        }
        if each.iter().any(|e| e.0 == Key::Wildcard) {
            each.iter().for_each(|(k, rep)| drop(outputs(k, rep)));
            return any;
        }
        Value::object(each.iter().filter_map(|(k, rep)| match k {
            Key::Str(s) => Some((s.as_str().into(), outputs(k, rep))),
            _ => None,
        }).collect())
    }

    /// The components that must be done before `exprs` can be worked out.
    fn required(&self, at: &At<'a>, exprs: &[&Expr], seen: &mut BTreeSet<String>, out: &mut BTreeSet<Comp>) {
        for e in exprs {
            for (root, steps, r) in refs_of(e) {
                let Ok((target, _)) = parse_ref(&root, &steps, r) else { continue };
                let stack = &at.node.stack;
                match target {
                    Target::Component(n) if stack.components.contains_key(&n) => {
                        out.insert(Comp { stack: stack_inst(at), name: n });
                    }
                    Target::Local(n) if seen.insert(at.name(&format!("local.{n}"))) => {
                        if let Some(l) = stack.locals.get(&n) {
                            self.required(at, &[&l.value], seen, out);
                        }
                    }
                    Target::Var(n) if seen.insert(at.name(&format!("var.{n}"))) => {
                        let Some((last, parent)) = at.path.split_last() else { continue };
                        let mut parent = self.at_path(parent);
                        parent.inst = at.inst[..parent.path.len()].to_vec();
                        if let Some(call) = parent.node.stack.embedded.get(last) {
                            let all: Vec<&Expr> = call.inputs.iter().chain(&call.for_each).chain(&call.depends_on).collect();
                            self.required(&parent, &all, seen, out);
                        }
                    }
                    Target::Stack(n) if seen.insert(at.name(&format!("stack.{n}"))) => {
                        for (child, _) in self.calls(at, &n) {
                            let all: Vec<&Expr> = child.node.stack.outputs.values().filter_map(|o| o.value.as_ref()).collect();
                            self.required(&child, &all, seen, out);
                        }
                    }
                    Target::Provider(t, n) if seen.insert(at.name(&format!("provider.{t}.{n}"))) => {
                        if let Some(c) = stack.providers.get(&(t, n)) {
                            let mut all: Vec<&Expr> = c.for_each.iter().collect();
                            if let Some(body) = &c.config {
                                body_exprs(body, &mut all);
                            }
                            self.required(at, &all, seen, out);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    pub(super) fn comp_at(&self, stack: &StackInst) -> Option<At<'a>> {
        let mut at = At { node: self.root, path: Vec::new(), inst: Vec::new() };
        for (name, key) in stack {
            let call = self.calls(&at, name).into_iter().find(|c| c.1 == *key)?;
            at = call.0;
        }
        Some(at)
    }

    /// Whether every instance of a component was planned in full.
    fn complete(&self, comp: &Comp) -> bool {
        let Some(at) = self.comp_at(&comp.stack) else { return false };
        let Some(c) = at.node.stack.components.get(&comp.name) else { return true };
        let each = self.component_each(&at, c);
        each.iter().all(|(k, rep)| self.instance(&at, c, k, rep).complete)
    }

    fn instance(&self, at: &At<'a>, c: &'a Component, key: &Key, rep: &Option<(Value, Value)>) -> Rc<Outcome> {
        let id = Instance { comp: Comp { stack: stack_inst(at), name: c.name.clone() }, key: key.clone() };
        if let Some(o) = self.r().outcomes.borrow().get(&id) {
            return o.clone();
        }
        let pending = Rc::new(Outcome { outputs: Value::unknown(Type::Dyn), complete: false });
        // While destroying, reading a component's outputs is a separate step.
        let step = if self.r().mode == Mode::Destroy { " (destroy)" } else { "" };
        if !self.enter(at.name(&format!("component.{}{key}{step}", c.name))) {
            return pending;
        }
        let outcome = Rc::new(self.plan_component(at, c, &id, rep).unwrap_or(Outcome { outputs: Value::unknown(Type::Dyn), complete: false }));
        self.leave();
        self.r().outcomes.borrow_mut().insert(id, outcome.clone());
        outcome
    }

    pub(super) fn load_module(&self, from: &config::From, what: &str) -> Result<(Config, Walker<'a>), ()> {
        let source = from.resolved.as_ref().ok_or(())?;
        let dir = self.bundle.path_of(source).ok().filter(|d| has_config(d)).ok_or_else(|| self.report(Diag::error(what, format!("The source location {source} does not contain a Terraform module.")).at(from.source_r)))?;
        let mut walker = Walker { bundle: self.bundle, sources: BTreeMap::from([(String::new(), source.clone())]), dirs: vec![(dir.clone(), source.clone())] };
        match crate::config::load_with(&dir, &mut walker, &|_| Ok(Default::default()), false) {
            Ok(c) => Ok((c, walker)),
            Err(mut d) => {
                d.iter_mut().for_each(|d| walker.rename(d));
                self.report_all(d);
                Err(())
            }
        }
    }

    /// The configured providers a component hands to its module.
    #[allow(clippy::type_complexity)]
    pub(super) fn externals(&self, cx: &Cx<'a>, given: &[(config::Local, Expr)], decl: Range, id: &Instance) -> Result<BTreeMap<(ProviderAddr, Option<crate::value::Str>), Arc<Provider>>, ()> {
        let mut out = BTreeMap::new();
        for ((_, alias), e) in given {
            let (value, d) = self.evaluate(cx, e);
            let bad = self.report_all(d);
            let value = value.filter(|_| !bad).ok_or(())?;
            let attr = value.entries().filter(|m| m.len() == 1).and_then(|m| m.iter().next());
            let found = attr.and_then(|(k, v)| {
                let addr = super::validate::provider_of_type(&Type::object(BTreeMap::from([(k.clone(), Type::Dyn)]))).map(str::to_string)?;
                Some((ProviderAddr::source(&addr).ok()?, v.as_str()?.to_string()))
            });
            let Some((addr, slot)) = found else {
                let (summary, detail) = match self.r().applying {
                    Some(_) => ("Cannot apply component plan", format!("Cannot apply the plan for {id} because the configured provider configuration assignments are invalid.")),
                    None => ("Cannot plan component", format!("Cannot generate a plan for {id} because its provider configuration assignments are invalid.")),
                };
                self.report(Diag::error(summary, detail).at(decl));
                return Err(());
            };
            let p = self.configured(&slot)?;
            out.insert((addr, (!alias.is_empty()).then(|| alias.as_str().into())), p);
        }
        Ok(out)
    }

    /// The engine for one module tree, set up the way components need it.
    #[allow(clippy::type_complexity)]
    pub(super) fn core(&self, config: Config, inputs: BTreeMap<crate::value::Str, Value>, external: &BTreeMap<(ProviderAddr, Option<crate::value::Str>), Arc<Provider>>, state: State, mode: Mode) -> Result<Core, ()> {
        let opts = Opts {
            parallelism: 10, minimal: false, refresh: true, destroy: mode == Mode::Destroy, refresh_only: mode == Mode::RefreshOnly, targets: Vec::new(), excludes: Vec::new(), replace: Vec::new(), generate: None, invoke: None,
            workspace: "default".into(), color: false, vars: inputs, plan_time: self.now,
        };
        // Components run from a read-only copy, on whatever machine happens to
        // carry the stack out, so commands on that machine are not offered.
        if config.modules.iter().any(|m| m.resources.values().any(|r| r.provisioners.iter().any(|p| &*p.ty == "local-exec"))) {
            self.report(Diag::error("Failed to load plugin schemas", "Error while loading schemas for plugin components: Failed to obtain provisioner schema: Could not load the schema for provisioner \"local-exec\": failed to instantiate provisioner \"local-exec\" to obtain schema: local-exec provisioners are not supported in stack components; use provider functionality or remote provisioners instead.."));
            return Err(());
        }
        let mut core = Core::new(config, opts, self.factories.plugins.clone(), state).map_err(|d| {
            self.report_all(d);
        })?;
        core.quiet = true;
        core.partial = true;
        core.external = external.clone();
        Ok(core)
    }

    #[allow(clippy::too_many_arguments)]
    fn engine(&self, module: (Config, &Walker), inputs: BTreeMap<crate::value::Str, Value>, external: &BTreeMap<(ProviderAddr, Option<crate::value::Str>), Arc<Provider>>, state: State, mode: Mode, forget: bool, quiet: bool, put_off: bool) -> Result<Planned, ()> {
        let (config, walker) = module;
        let mut core = self.core(config, inputs, external, state, mode)?;
        core.forget = forget;
        core.waiting = put_off;
        // Objects the module says have moved are moved before anything else.
        crate::moves::prepare(&mut core);
        let changed = interruptible(&core, || {
            let changed = crate::plan::run(&core);
            crate::plan::checks(&core);
            changed
        });
        core.stop_providers();
        let mut found = crate::cli::drain(&core);
        found.iter_mut().for_each(|d| walker.rename(d));
        let failed = if quiet { found.iter().any(|d| d.error) } else { self.report_run(found) };
        let mut outputs: BTreeMap<String, Value> = changed.into_iter().filter_map(|o| Some((o.name.to_string(), o.after.unwrap_or_else(|| Value::null(Type::Dyn))))).collect();
        outputs.retain(|n, _| core.cfg.modules[0].outputs.contains_key(n.as_str()));
        if mode != Mode::Destroy {
            for n in core.cfg.modules[0].outputs.keys() {
                outputs.entry(n.to_string()).or_insert_with(|| Value::unknown(Type::Dyn));
            }
        }
        Ok(Planned { core, outputs, failed })
    }

    fn plan_component(&self, at: &At<'a>, c: &'a Component, id: &Instance, rep: &Option<(Value, Value)>) -> Option<Outcome> {
        let cx = Cx { at: at.clone(), each: c.for_each.is_some(), no_providers: false, rep: rep.clone() };
        let mut needs = BTreeSet::new();
        let exprs: Vec<&Expr> = c.inputs.iter().chain(&c.for_each).chain(&c.depends_on).chain(c.providers.iter().map(|p| &p.1)).collect();
        self.required(at, &exprs, &mut BTreeSet::new(), &mut needs);
        let previous = self.r().state.components.get(id);
        let mode = self.r().mode;
        // Destroying goes the other way round: dependents come first.
        let waiting_for: Vec<Comp> = match mode {
            Mode::Destroy => previous.map_or_else(Vec::new, |p| p.dependents.iter().cloned().collect()),
            _ => needs.iter().cloned().collect(),
        };
        let mut put_off = false;
        for d in &waiting_for {
            put_off |= !self.complete(d);
        }
        put_off |= id.key == Key::Wildcard || id.comp.stack.iter().any(|s| s.1 == Key::Wildcard);
        self.event(Event::Progress(msg_status(id, PENDING)));
        self.event(Event::Progress(msg_status(id, PLANNING)));
        if mode == Mode::Destroy && previous.is_none() {
            self.event(Event::Progress(Counts::default().message(id)));
            self.event(Event::Progress(msg_status(id, PLANNED)));
            let outputs = self.last_outputs(at, c, &id.key, rep);
            self.component_record(id, mode, Action::Delete, true, true, &needs, &BTreeMap::new(), &outputs, Vec::new());
            return Some(Outcome { outputs: Value::object(outputs.into_iter().map(|(n, v)| (n.as_str().into(), v)).collect()), complete: true });
        }
        let out = self.plan_module(&cx, &c.from, Some(c), &c.providers, c.decl, id, mode, put_off, &needs, previous, false);
        if out.is_none() {
            self.event(Event::Progress(msg_status(id, ERRORED)));
        }
        out
    }

    fn module_inputs(&self, cx: &Cx<'a>, c: &'a Component, config: &Config) -> Option<BTreeMap<crate::value::Str, Value>> {
        let (value, d) = self.component_inputs(cx, c, config);
        let bad = self.report_all(d);
        let value = value.filter(|_| !bad)?;
        Some(config.modules[0].vars.iter().map(|(n, v)| {
            let x = if value.is_known() { value.attr(n).unwrap_or_else(|| Value::null(v.ty.clone())) } else { Value::unknown(v.ty.clone()) };
            (n.clone(), x)
        }).collect())
    }

    /// What a component looks like before it is destroyed. This is separate
    /// from its plan, because the components it needs are planned after it but
    /// their outputs are read before.
    fn refreshed(&self, at: &At<'a>, c: &'a Component, key: &Key, rep: &Option<(Value, Value)>) -> Option<Rc<Planned>> {
        let id = Instance { comp: Comp { stack: stack_inst(at), name: c.name.clone() }, key: key.clone() };
        if let Some(p) = self.r().refreshes.borrow().get(&id) {
            return p.clone();
        }
        if !self.enter(at.name(&format!("component.{}{key}", c.name))) {
            return None;
        }
        let previous = self.r().state.components.get(&id);
        let cx = Cx { at: at.clone(), each: c.for_each.is_some(), no_providers: false, rep: rep.clone() };
        let run = || {
            let (config, walker) = self.load_module(&c.from, "Can't load module for component").ok()?;
            let values = self.module_inputs(&cx, c, &config)?;
            let external = self.externals(&cx, &c.providers, c.decl, &id).ok()?;
            // Nobody hears what is wrong with a component that never existed.
            self.engine((config, &walker), values, &external, module_state(previous), Mode::RefreshOnly, false, previous.is_none(), false).ok()
        };
        let out = run().map(Rc::new);
        self.leave();
        self.r().refreshes.borrow_mut().insert(id, out.clone());
        out
    }

    /// The outputs of a component as they are before it is destroyed.
    fn last_outputs(&self, at: &At<'a>, c: &'a Component, key: &Key, rep: &Option<(Value, Value)>) -> BTreeMap<String, Value> {
        if let Some(p) = self.refreshed(at, c, key, rep) {
            return p.outputs.clone();
        }
        let module = self.load_module(&c.from, "Can't load module for component");
        module.map_or_else(|()| BTreeMap::new(), |(m, _)| m.modules[0].outputs.keys().map(|n| (n.to_string(), Value::unknown(Type::Dyn))).collect())
    }

    #[allow(clippy::too_many_arguments)]
    fn plan_module(&self, cx: &Cx<'a>, from: &config::From, component: Option<&'a Component>, providers: &[(config::Local, Expr)], decl: Range, id: &Instance, mode: Mode, put_off: bool, needs: &BTreeSet<Comp>, previous: Option<&'a ComponentState>, forget: bool) -> Option<Outcome> {
        let (config, walker) = self.load_module(from, "Can't load module for component").ok()?;
        let values: BTreeMap<crate::value::Str, Value> = match component {
            Some(c) => self.module_inputs(cx, c, &config)?,
            // A removed component is planned with what it was last given.
            None => config.modules[0].vars.keys().filter_map(|n| Some((n.clone(), previous?.inputs.get(&**n)?.clone()))).collect(),
        };
        let external = self.externals(cx, providers, decl, id).ok()?;
        if forget && mode != Mode::Destroy {
            self.report(Diag::error("Unsupported plan mode", "Forgetting all resources is only allowed in the context of a destroy plan. This is a bug in Terraform, please report it."));
            return None;
        }
        let mut config = Some(config);
        let state = module_state(previous);
        // Destroying refreshes first, for what dependencies still read.
        let refreshed = match mode {
            Mode::Destroy => match component {
                Some(c) => Some(self.refreshed(&cx.at, c, &id.key, &cx.rep)?),
                None => {
                    let taken = config.take()?;
                    Some(Rc::new(self.engine((taken, &walker), values.clone(), &external, state.clone(), Mode::RefreshOnly, false, false, false).ok()?))
                }
            },
            _ => None,
        };
        // The engine takes the configuration over, so it is read once per run.
        let (config, walker) = match config {
            Some(c) => (c, walker),
            None => self.load_module(from, "Can't load module for component").ok()?,
        };
        let p = self.engine((config, &walker), values.clone(), &external, state, mode, forget, false, put_off).ok()?;
        Some(self.records(id, p, refreshed, &values, mode, put_off, needs, previous, forget, component.is_none()))
    }

    #[allow(clippy::too_many_arguments)]
    fn component_record(&self, id: &Instance, mode: Mode, action: Action, applyable: bool, complete: bool, needs: &BTreeSet<Comp>, inputs: &BTreeMap<crate::value::Str, Value>, outputs: &BTreeMap<String, Value>, checks: Vec<Vec<u8>>) {
        let mut body = Msg::new().str(1, &id.to_string()).str(2, &crate::funcs::rfc3339(self.now));
        for (n, v) in inputs {
            body = body.msg(3, &entry(n, &data::record_value(v, &Type::Dyn)).0);
        }
        body = body.int(4, action_number(action)).int(10, mode.number()).int(7, i64::from(applyable)).int(8, i64::from(complete));
        for d in needs {
            body = body.str(5, &d.to_string());
        }
        let mut shown = Msg::new().msg(1, &in_addr(id).0);
        shown = actions(shown, 2, action).int(3, i64::from(complete));
        for (n, v) in outputs {
            body = body.msg(6, &entry(n, &data::record_value(v, &Type::Dyn)).0);
            shown = shown.msg(4, &entry(n, &data::rpc_value(v, &Type::Dyn)).0);
        }
        for c in checks {
            body = body.msg(9, &c);
        }
        self.event(Event::Planned(planned(&[record("PlanComponentInstance", body)], &[Msg::new().msg(1, &shown.0)])));
    }

    /// Turns what the engine planned into progress reports and records.
    #[allow(clippy::too_many_arguments)]
    fn records(&self, id: &Instance, p: Planned, refreshed: Option<Rc<Planned>>, inputs: &BTreeMap<crate::value::Str, Value>, mode: Mode, put_off: bool, needs: &BTreeSet<Comp>, previous: Option<&ComponentState>, forget: bool, removed: bool) -> Outcome {
        let core = &p.core;
        let all = lock(&core.changes).clone();
        // What cannot be done yet, and why.
        let reasons: Vec<Option<i64>> = all.values().map(|c| core.delays(c, &all).map(|w| w as i64)).collect();
        let changes: Vec<Change> = all.into_values().collect();
        let invocations = lock(&core.invocations).clone();
        let complete = !put_off && reasons.iter().all(Option::is_none);
        let action = match mode {
            _ if forget && mode != Mode::RefreshOnly => Action::Forget,
            Mode::Destroy => Action::Delete,
            Mode::RefreshOnly => Action::Read,
            Mode::Normal if previous.is_some() => Action::Update,
            Mode::Normal => Action::Create,
        };

        let addr_msg = |c: &Change| Msg::new().str(1, &id.to_string()).str(2, &c.addr.to_string()).str(3, c.deposed.as_deref().unwrap_or(""));
        let progress = |c: &Change| {
            let provider = of_config(&c.provider).map_or_else(String::new, |a| a.to_string());
            let mut m = actions(Msg::new().msg(1, &addr_msg(c).0), 2, c.action);
            if let Some(prev) = &c.prev {
                m = m.msg(3, &Msg::new().msg(1, &Msg::new().str(1, &id.to_string()).str(2, &prev.to_string()).0).0);
            }
            m.str(5, &provider)
        };
        let status = |c: &Change, n: i64| {
            let m = Msg::new().msg(1, &addr_msg(c).0).int(2, n).str(3, &of_config(&c.provider).map_or_else(String::new, |a| a.to_string()));
            Msg::new().msg(2, &m.0).0
        };
        // Reading data is not planned in steps, and nothing is heard about
        // instances that are not known yet.
        // A removed component refreshes within the plan, with its own reports.
        let rounds = if refreshed.is_some() && removed && !forget { 2 } else { 1 };
        for c in changes.iter().filter(|c| !c.addr.to_string().contains("[*]")) {
            for _ in 0..rounds {
                if !c.addr.res.data {
                    self.event(Event::Progress(status(c, 4)));
                }
                self.event(Event::Progress(status(c, 5)));
            }
        }
        let mut counts = Counts::default();
        for (c, _) in changes.iter().zip(&reasons).filter(|(_, r)| r.is_none()) {
            counts.import += i64::from(c.import.is_some());
            counts.moved += i64::from(c.prev.is_some());
            counts.count(c.action);
            self.event(Event::Progress(Msg::new().msg(3, &progress(c).0).0));
        }
        for (c, r) in changes.iter().zip(&reasons) {
            let Some(r) = r else { continue };
            counts.defer += 1;
            let m = Msg::new().msg(1, &Msg::new().int(1, *r).0).msg(2, &progress(c).0);
            self.event(Event::Progress(Msg::new().msg(8, &m.0).0));
        }
        for i in &invocations {
            counts.invoked += 1;
            self.event(Event::Progress(apply::invocation_planned(id, i)));
        }
        self.event(Event::Progress(counts.message(id)));
        self.event(Event::Progress(msg_status(id, if complete { PLANNED } else if p.failed { ERRORED } else { DEFERRED })));

        let checks = core.state.lock().unwrap_or_else(|e| e.into_inner()).checks.as_ref().map_or_else(Vec::new, check_results);
        let after = core.state.lock().unwrap_or_else(|e| e.into_inner()).clone();
        let outputs = match &refreshed {
            // Nothing keeps the outputs of a component that is gone.
            Some(_) if removed => core.cfg.modules[0].outputs.keys().map(|n| (n.to_string(), Value::unknown(Type::Dyn))).collect(),
            Some(r) => r.outputs.clone(),
            None => p.outputs.clone(),
        };
        let set = |v: &Value| !v.is_null();
        let differs = match mode {
            // Has refreshing found the objects or outputs different?
            Mode::RefreshOnly => !invocations.is_empty() || outputs.values().any(|v| set(v) && v.wholly_known()) || format!("{:?}", objects(&after).map(|o| (o.0, o.1, o.2)).collect::<Vec<_>>()) != format!("{:?}", objects(&core.prior).map(|o| (o.0, o.1, o.2)).collect::<Vec<_>>()),
            Mode::Normal => !invocations.is_empty() || outputs.values().any(set) || changes.iter().any(|c| c.action != Action::NoOp || c.prev.is_some() || c.import.is_some()),
            Mode::Destroy => !invocations.is_empty() || changes.iter().any(|c| c.action != Action::NoOp),
        };
        self.component_record(id, mode, action, !p.failed && differs, complete, needs, inputs, &outputs, checks);

        let mut seen = BTreeSet::new();
        for (c, r) in changes.iter().zip(&reasons) {
            seen.insert((c.addr.clone(), c.deposed.clone()));
            // What has moved is recorded under its new address only.
            if let Some(prev) = &c.prev {
                seen.insert((prev.clone(), c.deposed.clone()));
            }
            let prior = objects(&after).find(|o| o.0 == c.addr && o.1 == c.deposed);
            let (raw, shown) = self.change_record(id, c, prior.map(|o| (o.2, o.3)));
            match r {
                None => self.event(Event::Planned(planned(&[record("PlanResourceInstanceChangePlanned", raw)], &[Msg::new().msg(2, &shown.0)]))),
                Some(r) => {
                    let why = Msg::new().int(1, *r);
                    let body = Msg::new().msg(1, &why.0).msg(2, &raw.0);
                    let desc = Msg::new().msg(1, &shown.0).msg(2, &why.0);
                    self.event(Event::Planned(planned(&[record("PlanDeferredResourceInstanceChange", body)], &[Msg::new().msg(5, &desc.0)])));
                }
            }
        }
        for i in &invocations {
            let (raw, shown) = apply::invocation_record(id, i);
            self.event(Event::Planned(planned(&[record("PlanActionInvocationPlanned", raw)], &[Msg::new().msg(7, &shown.0)])));
        }
        // The original crashes on writing these.
        for (c, _) in changes.iter().zip(&reasons).filter(|(_, r)| r.is_some()) {
            for w in crate::actions::waiting(core, &c.addr) {
                let (raw, shown) = apply::waiting_record(id, &c.addr, &w);
                let why = Msg::new().int(1, crate::core::Wait::Needs as i64);
                let body = Msg::new().msg(1, &why.0).msg(2, &raw.0);
                let desc = Msg::new().msg(1, &shown.0).msg(2, &why.0);
                self.event(Event::Planned(planned(&[record("PlanDeferredActionInvocation", body)], &[Msg::new().msg(8, &desc.0)])));
            }
        }
        // Objects nothing is planned for are still part of the prior state.
        for (addr, deposed, obj, provider) in objects(&after) {
            if !seen.insert((addr.clone(), deposed.clone())) {
                continue;
            }
            let body = Msg::new().str(1, &id.to_string()).str(4, &addr.to_string()).str(5, deposed.as_deref().unwrap_or("")).str(6, provider).msg(3, &data::record_object(obj, provider));
            self.event(Event::Planned(planned(&[record("PlanResourceInstanceChangePlanned", body)], &[])));
        }
        for (addr, deposed, _, provider) in objects(&core.prior) {
            if !seen.insert((addr.clone(), deposed.clone())) {
                continue;
            }
            let body = Msg::new().str(1, &id.to_string()).str(4, &addr.to_string()).str(5, deposed.as_deref().unwrap_or("")).str(6, provider);
            self.event(Event::Planned(planned(&[record("PlanResourceInstanceChangePlanned", body)], &[])));
        }
        Outcome { outputs: Value::object(outputs.into_iter().map(|(n, v)| (n.as_str().into(), v)).collect()), complete }
    }

    /// The record of one resource instance change, and its description.
    fn change_record(&self, id: &Instance, c: &Change, prior: Option<(&crate::state::Obj, &str)>) -> (Msg, Msg) {
        let ty = c.schema.ty();
        let addr = c.addr.to_string();
        let prev = c.prev.as_ref().map(|p| p.to_string()).filter(|p| *p != addr);
        let provider = of_config(&c.provider).map_or_else(String::new, |a| a.to_string());
        let value = |v: &Value| data::plan_value(v, &ty);
        let mut change = Msg::new().int(1, action_number(c.action));
        match c.action {
            Action::NoOp | Action::Delete | Action::Forget => change = change.msg(2, &value(&c.before)),
            Action::Create => change = change.msg(2, &value(&c.after)),
            _ => change = change.msg(2, &value(&c.before)).msg(2, &value(&c.after)),
        }
        for p in crate::state::marked_paths(&c.before) {
            change = change.msg(3, &data::plan_path(&p));
        }
        for p in crate::state::marked_paths(&c.after) {
            change = change.msg(4, &data::plan_path(&p));
        }
        if let Some(i) = &c.import {
            change = change.msg(5, &Msg::new().str(1, &import_id(i)).0);
        }
        let (code, why) = reason(c);
        let mut full = Msg::new().str(13, &addr).str(14, prev.as_deref().unwrap_or("")).str(7, c.deposed.as_deref().unwrap_or("")).str(8, &c.provider).msg(9, &change.0).bytes(10, &c.private);
        for p in &c.replace {
            full = full.msg(11, &data::plan_path(p));
        }
        full = full.int(12, code);
        let mut raw = Msg::new().str(1, &id.to_string()).str(4, &addr).str(5, c.deposed.as_deref().unwrap_or("")).str(6, &c.provider).msg(2, &full.0);
        if let Some((obj, p)) = prior {
            raw = raw.msg(3, &data::record_object(obj, p));
        }
        let object = Msg::new().str(1, &id.to_string()).str(2, &addr).str(3, c.deposed.as_deref().unwrap_or(""));
        let mut shown = actions(Msg::new().msg(1, &object.0), 2, c.action).msg(3, &change_values(&c.before, &c.after, &ty).0);
        if let Some(prev) = &prev {
            shown = shown.msg(4, &Msg::new().msg(1, &Msg::new().str(1, &id.to_string()).str(2, prev).0).0);
        }
        if let Some(i) = &c.import {
            shown = shown.msg(5, &Msg::new().str(1, &import_id(i)).0);
        }
        shown = shown.int(6, if c.addr.res.data { 2 } else { 1 }).str(7, &c.addr.res.ty).str(8, &provider);
        for p in &c.replace {
            shown = shown.msg(11, &data::rpc_path(p));
        }
        shown = shown.str(12, &c.addr.res.name);
        if c.addr.key != crate::state::Key::None {
            let index = match &c.addr.key {
                crate::state::Key::Str(s) if &**s == crate::state::UNKNOWN_KEY => Msg::new().int(2, 1),
                k => Msg::new().msg(1, &data::rpc_value(&k.value().unwrap_or_else(|| Value::null(Type::Dyn)), &Type::Dyn)),
            };
            shown = shown.msg(13, &index.0);
        }
        shown = shown.str(14, &crate::state::mod_str(&c.addr.module)).str(15, why);
        (raw, shown)
    }

    // ---- Removed components ----

    /// Plans the instances a `removed` block takes away, under each instance
    /// of the stack that declares it.
    fn removed(&self, at: &At<'a>, r: &'a Removed, claimed: &mut BTreeSet<Instance>) {
        for (id, cx) in self.targets(at, r) {
            let Some(previous) = self.r().state.components.get(&id) else { continue };
            if !claimed.insert(id.clone()) {
                self.report(Diag::error("Invalid `from` attribute", format!("The `from` attribute resolved to component instance {id}, which is already claimed by another removed block.")).at(r.decl));
                continue;
            }
            let mut put_off = false;
            for d in &previous.dependents {
                put_off |= !self.complete(d);
            }
            self.event(Event::Progress(msg_status(&id, PENDING)));
            self.event(Event::Progress(msg_status(&id, PLANNING)));
            let mode = if self.r().mode == Mode::RefreshOnly { Mode::RefreshOnly } else { Mode::Destroy };
            let out = self.plan_module(&cx, &r.from, None, &r.providers, r.decl, &id, mode, put_off, &previous.dependencies, Some(previous), !r.destroy);
            if out.is_none() {
                self.event(Event::Progress(msg_status(&id, ERRORED)));
            }
        }
    }

    /// The component instances a `removed` block names, leaving out those that
    /// are still wanted.
    pub(super) fn targets(&self, at: &At<'a>, r: &'a Removed) -> Vec<(Instance, Cx<'a>)> {
        let mut out = Vec::new();
        let cx = Cx { at: at.clone(), each: false, no_providers: false, rep: None };
        for (_, rep) in self.each(&cx, r.for_each.as_ref()) {
            let cx = Cx { at: at.clone(), each: r.for_each.is_some(), no_providers: false, rep: rep.clone() };
            let key_of = |e: &Option<Expr>| -> Option<Key> {
                let Some(e) = e else { return Some(Key::None) };
                let (v, d) = self.evaluate(&cx, e);
                if self.report_all(d) {
                    return None;
                }
                let v = v?.unmark_deep();
                match (v.as_str(), v.as_num().and_then(crate::num::Num::to_i64)) {
                    (Some(s), _) => Some(Key::Str(s.to_string())),
                    (_, Some(i)) => Some(Key::Int(i)),
                    _ => Some(Key::Wildcard),
                }
            };
            let mut stack = stack_inst(at);
            for t in &r.stacks {
                let Some(k) = key_of(&t.index) else { return out };
                stack.push((t.name.clone(), k));
            }
            let Some(component) = &r.component else { return out };
            let Some(key) = key_of(&component.index) else { return out };
            let id = Instance { comp: Comp { stack, name: component.name.clone() }, key };
            let target = self.comp_at(&id.comp.stack);
            if let Some(c) = target.as_ref().and_then(|a| a.node.stack.components.get(&id.comp.name).map(|c| (a, c))) {
                if self.component_each(c.0, c.1).iter().any(|e| e.0 == id.key) {
                    self.report(Diag::error("Cannot remove component instance", format!("The component instance {id} is targeted by a component block and cannot be removed. The relevant component is defined at {}.", super::config::at(c.1.decl))).at(r.decl));
                    continue;
                }
            }
            out.push((id, cx));
        }
        out
    }

    // ---- The walk ----

    fn walk(&self, at: &At<'a>, claimed: &mut BTreeSet<Instance>) {
        let stack = &at.node.stack;
        for c in stack.components.values() {
            for (key, rep) in self.component_each(at, c).iter() {
                claimed.insert(Instance { comp: Comp { stack: stack_inst(at), name: c.name.clone() }, key: key.clone() });
                self.instance(at, c, key, rep);
            }
        }
        for name in stack.locals.keys() {
            let (_, d) = self.local(at, name);
            self.report_all(d);
        }
        for name in stack.embedded.keys() {
            for (child, _) in self.calls(at, name) {
                self.walk(&child, claimed);
            }
        }
        for r in stack.removed_components.values().flatten() {
            self.removed(at, r, claimed);
        }
    }

    /// The `validation` rules of a root input variable.
    fn validate_input(&self, v: &'a config::Variable) -> bool {
        let cx = Cx { at: At { node: self.root, path: Vec::new(), inst: Vec::new() }, each: false, no_providers: false, rep: None };
        let mut good = true;
        for rule in &v.validations {
            let (holds, d) = self.evaluate(&cx, &rule.condition);
            let bad = self.report_all(d);
            let Some(holds) = holds.filter(|h| !bad && h.is_known()) else { continue };
            let wrong = |why: String| self.report(Diag::error("Invalid variable validation result", why).at(rule.condition.r));
            if holds.is_null() {
                wrong("Validation condition expression must return either true or false, not null.".into());
                continue;
            }
            let holds = match holds.unmark_deep().convert(&Type::Bool) {
                Ok(h) => h.as_bool(),
                Err(e) => {
                    wrong(format!("Invalid validation condition result value: {e}."));
                    continue;
                }
            };
            let (said, d) = self.evaluate(&cx, &rule.message);
            let mut message = String::new();
            if !self.report_all(d) {
                let told = |why: String| self.report(Diag::error("Invalid error message", why).at(rule.message.r));
                match said.filter(|s| !s.is_null()) {
                    Some(s) if !s.is_known() => {
                        told("Unsuitable value for error message: expression refers to values that won't be known until the apply phase.".into());
                        continue;
                    }
                    Some(s) => match s.unmark_deep().convert(&Type::Str) {
                        Err(e) => told(format!("Unsuitable value for error message: {e}.")),
                        Ok(text) => {
                            let hidden = [(SENSITIVE, "sensitive", "an", "a sensitive", "nonsensitive() function if the expression will not reveal the sensitive data"), (EPHEMERAL, "ephemeral", "an", "an ephemeral", "ephemeralasnull() function if the expression will not reveal the ephemeral data")].into_iter().find(|k| s.deep_marks() & k.0 != 0);
                            match hidden {
                                Some((_, kind, _, one, hide)) => {
                                    self.report(Diag::error(format!("Error message refers to {kind} values"), format!("The error expression used to explain this condition refers to {kind} values. Terraform will not display the resulting message.\n\nYou can correct this by removing references to {kind} values, or by carefully using the {hide}.")).at(rule.message.r));
                                    message = format!("The error message included {one} value, so it will not be displayed.");
                                }
                                None => message = text.as_str().unwrap_or_default().trim().to_string(),
                            }
                        }
                    },
                    None => {}
                }
            }
            if message.is_empty() {
                message = "Failed to evaluate condition error message.".into();
            }
            if holds == Some(false) {
                good = false;
                self.report(Diag::error("Invalid value for variable", format!("{message}\n\nThis was checked by the validation rule at {}.", crate::core::place(rule.decl))).at(v.decl));
            }
        }
        good
    }

    fn root_values(&self) {
        let at = At { node: self.root, path: Vec::new(), inst: Vec::new() };
        let (state, mode) = (self.r().state, self.r().mode);
        for (name, v) in &at.node.stack.variables {
            let mut after = self.root_input(name);
            if v.default.is_none() && !self.r().inputs.contains_key(name) && mode != Mode::Destroy {
                self.report(Diag::error("No value for required variable", format!("The root input variable {} is not set, and has no default value.", crate::value::go_quote(&format!("var.{name}")))).at(v.decl));
                continue;
            }
            // A value that breaks its rules takes no part in the plan.
            if !self.validate_input(v) {
                continue;
            }
            let mut required = false;
            if v.ephemeral {
                required = !after.is_null();
                after = Value::null(after.ty.clone());
            }
            let before = state.inputs.get(name);
            let action = match before {
                Some(_) if v.ephemeral => Action::Update,
                Some(b) if same(b, &after) => Action::NoOp,
                Some(_) => Action::Update,
                None => Action::Create,
            };
            let before = before.cloned().unwrap_or_else(|| Value::null(Type::Dyn));
            let mut raws = Vec::new();
            if mode == Mode::Destroy {
                raws.push(record("DeletedRootInputVariable", Msg::new().str(1, name)));
            }
            raws.push(record("PlanRootInputValue", Msg::new().str(1, name).msg(2, &data::record_value(&after, &Type::Dyn)).int(3, i64::from(required))));
            let mut shown = actions(Msg::new().str(1, name), 2, action).msg(3, &change_values(&before, &after, &Type::Dyn).0);
            shown = shown.int(4, i64::from(required));
            self.event(Event::Planned(planned(&raws, &[Msg::new().msg(6, &shown.0)])));
        }
        for (name, o) in &at.node.stack.outputs {
            let before = state.outputs.get(name);
            let (action, before, after) = if mode == Mode::Destroy {
                let Some(before) = before else { continue };
                (Action::Delete, before.clone(), Value::null(crate::value::strip_optional(&Self::type_of(&o.ty))))
            } else {
                let (mut after, d) = self.output(&at, o);
                self.report_all(d);
                if o.ephemeral {
                    after = Value::null(after.ty.clone());
                }
                let action = match before {
                    Some(_) if o.ephemeral => Action::Update,
                    Some(b) if same(b, &after) => Action::NoOp,
                    Some(_) => Action::Update,
                    None => Action::Create,
                };
                (action, before.cloned().unwrap_or_else(|| Value::null(Type::Dyn)), after)
            };
            self.output_record(name, action, &before, &after);
        }
        for (name, v) in state.outputs.iter().filter(|(n, _)| !at.node.stack.outputs.contains_key(*n)) {
            self.output_record(name, Action::Delete, v, &Value::null(Type::Dyn));
        }
        for (name, v) in state.inputs.iter().filter(|(n, _)| !at.node.stack.variables.contains_key(*n)) {
            let none = Value::null(Type::Dyn);
            let shown = actions(Msg::new().str(1, name), 2, Action::Delete).msg(3, &change_values(v, &none, &Type::Dyn).0);
            self.event(Event::Planned(planned(&[record("DeletedRootInputVariable", Msg::new().str(1, name))], &[Msg::new().msg(6, &shown.0)])));
        }
    }

    fn output_record(&self, name: &str, action: Action, before: &Value, after: &Value) {
        let raws = match action {
            Action::Delete => vec![record("DeletedRootOutputValue", Msg::new().str(1, name))],
            _ => Vec::new(),
        };
        let shown = actions(Msg::new().str(1, name), 2, action).msg(3, &change_values(before, after, &Type::Dyn).0);
        self.event(Event::Planned(planned(&raws, &[Msg::new().msg(3, &shown.0)])));
    }

    /// Components of the prior state that nothing in the configuration names.
    fn unclaimed(&self, claimed: &BTreeSet<Instance>) {
        for (id, c) in &self.r().state.components {
            if claimed.contains(id) {
                continue;
            }
            // Instances whose keys are not known yet may turn out to be this one.
            if claimed.iter().any(|x| x.comp.name == id.comp.name && (x.key == Key::Wildcard || x.comp.stack.iter().any(|s| s.1 == Key::Wildcard))) {
                continue;
            }
            if c.objects.is_empty() {
                self.event(Event::Planned(planned(&[record("DeletedComponent", Msg::new().str(1, &id.to_string()))], &[])));
                continue;
            }
            self.report(Diag::error("Unclaimed component instance", format!("The component instance {id} is not claimed by any component or removed block in the configuration. Make sure it is instantiated by a component block, or targeted for removal by a removed block.")));
        }
    }
}

fn body_exprs<'b>(b: &'b crate::hcl::Body, out: &mut Vec<&'b Expr>) {
    out.extend(b.attrs.iter().map(|a| &a.expr));
    for nested in &b.blocks {
        body_exprs(&nested.body, out);
    }
}

/// What planning is given.
pub struct Request<'a> {
    pub root: &'a Node,
    pub bundle: &'a crate::rpcapi::bundle::Bundle,
    pub locks: &'a crate::registry::Locks,
    pub factories: &'a super::validate::Factories,
    pub state: &'a StackState,
    pub inputs: &'a BTreeMap<String, Value>,
    pub mode: Mode,
}

/// Plans a stack, reporting as it goes.
pub fn plan(q: Request, emit: &dyn Fn(Event)) {
    let now = crate::funcs::now();
    let version = Msg::new().str(1, crate::config::VERSION);
    emit(Event::Planned(planned(&[record("PlanHeader", version)], &[])));
    for (key, any) in &q.state.raw {
        emit(Event::Planned(planned(&[record("PlanPriorStateElem", Msg::new().str(1, key).msg(2, any))], &[])));
    }
    emit(Event::Planned(planned(&[record("PlanTimestamp", Msg::new().str(1, &crate::funcs::rfc3339(now)))], &[])));
    let mut failed = false;
    // Nothing is planned for a configuration that does not hold together.
    let mut seen = BTreeSet::new();
    for d in super::validate::validate(q.root, q.bundle, q.locks, q.factories) {
        failed |= d.error;
        seen.insert(said(&d));
        emit(Event::Diag(d));
    }
    if !failed {
        let run = Run {
            applying: None, inspecting: false,
            state: q.state, inputs: q.inputs, mode: q.mode, emit, failed: Default::default(), said: RefCell::new(seen), outcomes: Default::default(), refreshes: Default::default(), expanded: Default::default(),
            announced: Default::default(), providers: Default::default(), slots: Default::default(),
        };
        let ev = Ev { root: q.root, bundle: q.bundle, locks: q.locks, factories: q.factories, busy: Default::default(), cycle: Default::default(), memo: Default::default(), started: Default::default(), now, run: Some(run) };
        let at = At { node: q.root, path: Vec::new(), inst: Vec::new() };
        let mut claimed = BTreeSet::new();
        ev.walk(&at, &mut claimed);
        ev.root_values();
        ev.unclaimed(&claimed);
        if let Some(d) = ev.cycle.borrow_mut().take() {
            ev.report(d);
        }
        for p in ev.r().providers.borrow().values().flatten() {
            p.stop();
        }
        failed = *ev.r().failed.borrow();
    }
    let body = Msg::new().int(1, i64::from(!failed));
    // A member of a oneof is written even when it is false.
    let mut said = Msg::new();
    said.0.extend([4 << 3, u8::from(!failed)]);
    emit(Event::Planned(planned(&[record("PlanApplyable", body)], &[said])));
}

/// Evaluates an expression as if it stood in the topmost stack, along with
/// what is wrong with it.
pub fn inspect(q: Request, e: &Expr) -> (Option<Value>, Diags) {
    let run = Run {
        applying: None, inspecting: true,
        state: q.state, inputs: q.inputs, mode: q.mode, emit: &|_| {}, failed: Default::default(), said: Default::default(), outcomes: Default::default(), refreshes: Default::default(), expanded: Default::default(),
        announced: Default::default(), providers: Default::default(), slots: Default::default(),
    };
    let ev = Ev { root: q.root, bundle: q.bundle, locks: q.locks, factories: q.factories, busy: Default::default(), cycle: Default::default(), memo: Default::default(), started: Default::default(), now: crate::funcs::now(), run: Some(run) };
    let cx = Cx { at: At { node: q.root, path: Vec::new(), inst: Vec::new() }, each: false, no_providers: false, rep: None };
    let diags = ev.check(&cx, &refs_of(e));
    // Only an expression whose names mean something has a value at all.
    let (v, mut d) = if diags.is_empty() {
        let (v, d) = ev.evaluate(&cx, e);
        (Some(v.unwrap_or_else(|| Value::unknown(crate::eval::operation_type(e)))), d)
    } else {
        (None, diags)
    };
    d.extend(ev.cycle.borrow_mut().take());
    for p in ev.r().providers.borrow().values().flatten() {
        p.stop();
    }
    (v, d)
}
