//! Applying a planned stack: every component instance goes through the engine
//! with the changes its plan recorded, in the order they depend on each other.

use super::addr::Key;
use super::config::{Component, Removed};
use super::data::{self, Comp, Instance, StackState};
use super::run::{self, entry, msg_status, objects, of_config, stack_inst, Counts, Event, Mode, Request, Run, ERRORED, PENDING};
use super::validate::{At, Cx, Ev};
use crate::actions::{self, By, Stage};
use crate::core::{lock, Change, Core, Reason, Seen, STOP};
use crate::diag::Diag;
use crate::graph::ProvRef;
use crate::render::Action;
use crate::state::{update_path, Addr, Inst, Obj, State, Target};
use crate::ui::Hook;
use crate::value::{go_quote, Str, Type, Value, SENSITIVE};
use crate::wire::{field, Fields, Msg};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::atomic::Ordering;
use std::sync::{Arc, Mutex};

const APPLYING: i64 = 4;
const APPLIED: i64 = 5;

/// An object by address and deposed key.
type ObjKey = (Addr, Option<String>);

/// The plan of one component instance, as recorded.
pub struct Planned {
    action: Action,
    mode: Mode,
    applyable: bool,
    complete: bool,
    needs: BTreeSet<Comp>,
    users: BTreeSet<Comp>,
    inputs: BTreeMap<String, Value>,
    outputs: BTreeMap<String, Value>,
    /// Each a `tfplan.ResourceInstanceChange`.
    changes: BTreeMap<ObjKey, Vec<u8>>,
    /// Objects as last refreshed, with the provider configuration of each.
    objects: BTreeMap<ObjKey, Option<(Obj, String)>>,
    /// Changes put off, which still say what the objects look like.
    held: Vec<Vec<u8>>,
    /// Each a `tfplan.ActionInvocationInstance`.
    invocations: Vec<Vec<u8>>,
}

/// A whole stack plan.
#[derive(Default)]
pub struct Loaded {
    header: bool,
    applyable: bool,
    now: i64,
    inputs: BTreeMap<String, Value>,
    prior: BTreeSet<String>,
    gone_inputs: BTreeSet<String>,
    gone_outputs: BTreeSet<String>,
    gone_components: BTreeSet<Instance>,
    components: BTreeMap<Instance, Planned>,
}

fn text(b: &[u8], n: u32) -> &str {
    field(b, n).map_or("", |f| f.str())
}

fn int(b: &[u8], n: u32) -> i64 {
    field(b, n).map_or(0, |f| f.int())
}

fn sub(b: &[u8], n: u32) -> &[u8] {
    field(b, n).map_or(&[], |f| f.bytes())
}

fn address(s: &str) -> Option<Addr> {
    // An instance key still unknown is written as a star outside of quotes.
    let wild = format!("[\"{}\"]", crate::state::UNKNOWN_KEY);
    let parts = s.split('"').enumerate().map(|(i, p)| if i % 2 == 1 { p.to_string() } else { p.replace("[*]", &wild) }).collect::<Vec<_>>();
    Target::read_instance(&crate::state::mark_wild(&parts.join("\"")), "").ok()
}

/// The reverse of the numbers `tfplan.Action` uses.
fn action(n: i64) -> Option<Action> {
    use Action::*;
    [NoOp, Create, Read, Update, Delete, DeleteThenCreate, CreateThenDelete, Forget, CreateThenForget, ForgetThenCreate].into_iter().find(|a| run::action_number(*a) == n)
}

fn named_value(b: &[u8]) -> Result<(String, Value), String> {
    Ok((text(b, 1).to_string(), data::read_record_value(sub(b, 2))?))
}

impl Loaded {
    /// Adds one record, an encoded `google.protobuf.Any`.
    pub fn add(&mut self, any: &[u8]) -> Result<(), String> {
        let url = text(any, 1);
        let body = sub(any, 2);
        let kind = url.rsplit('/').next().unwrap_or("");
        let instance = |s: &str| Instance::parse(s).ok_or_else(|| format!("invalid component instance address syntax in {}", go_quote(s)));
        match kind.strip_prefix("tfstackdata1.").ok_or("invalid raw message: proto: not found")? {
            "PlanHeader" => {
                let (want, got) = (crate::config::VERSION, text(body, 1));
                if want != got {
                    return Err(format!("plan was created by Terraform {got}, but this is Terraform {want}"));
                }
                self.header = true;
            }
            "PlanPriorStateElem" => {
                let key = text(body, 1);
                if !self.prior.insert(key.to_string()) {
                    return Err(format!("duplicate prior state key {}", go_quote(key)));
                }
            }
            "PlanApplyable" => self.applyable = int(body, 1) != 0,
            "PlanTimestamp" => self.now = crate::funcs::parse_time(text(body, 1)).map_err(|_| format!("invalid plan timestamp {}", go_quote(text(body, 1))))?.unix,
            "DeletedRootOutputValue" => drop(self.gone_outputs.insert(text(body, 1).to_string())),
            "DeletedRootInputVariable" => drop(self.gone_inputs.insert(text(body, 1).to_string())),
            "DeletedComponent" => drop(self.gone_components.insert(instance(text(body, 1))?)),
            "PlanRootInputValue" => {
                let name = text(body, 1);
                let v = data::read_record_value(sub(body, 2)).map_err(|e| format!("invalid stored value for var.{name}: {e}"))?;
                if int(body, 3) != 0 && !v.is_null() {
                    return Err(format!("plan has value for required-on-apply input variable var.{name}"));
                }
                self.inputs.insert(name.to_string(), v);
            }
            // Results of provider functions are not checked against the plan.
            "FunctionResults" => {}
            "PlanComponentInstance" => self.component(body)?,
            "PlanResourceInstanceChangePlanned" => {
                let (key, c) = self.object(body)?;
                if let Some(change) = field(body, 2) {
                    let change = change.bytes();
                    if text(change, 13) != text(body, 4) && text(change, 7) == text(body, 5) {
                        return Err("planned change has inconsistent address to its containing object".into());
                    }
                    if text(change, 8) != text(body, 6) {
                        return Err("planned change has inconsistent provider configuration address to its containing object".into());
                    }
                    c.changes.insert(key.clone(), change.to_vec());
                }
                let prior = match field(body, 3) {
                    Some(o) => Some((data::read_object(o.bytes()).map_err(|e| format!("invalid prior state for {}: {e}", key.0))?.0, text(body, 6).to_string())),
                    None => None,
                };
                c.objects.insert(key, prior);
            }
            "PlanDeferredResourceInstanceChange" => {
                if field(body, 1).is_none() {
                    return Err("missing deferred from PlanDeferredResourceInstanceChange".into());
                }
                let change = sub(body, 2);
                let (_, c) = self.object(change)?;
                c.held.push(sub(change, 2).to_vec());
            }
            "PlanActionInvocationPlanned" => {
                let c = self.running(body)?;
                if let Some(i) = field(body, 2) {
                    if text(i.bytes(), 1) != text(body, 3) {
                        return Err("planned action invocation has inconsistent address to its containing object".into());
                    }
                    c.invocations.push(i.bytes().to_vec());
                }
            }
            "PlanDeferredActionInvocation" => {
                if field(body, 1).is_none() {
                    return Err("missing deferred from PlanDeferredActionInvocation".into());
                }
                let i = field(body, 2).ok_or("missing invocation from PlanDeferredActionInvocation")?;
                self.running(i.bytes())?;
            }
            other => return Err(format!("unsupported raw message type *tfstackdata1.{other}")),
        }
        Ok(())
    }

    fn component(&mut self, body: &[u8]) -> Result<(), String> {
        let at = text(body, 1);
        let id = Instance::parse(at).ok_or_else(|| format!("invalid component instance address syntax in {}", go_quote(at)))?;
        let mut c = Planned {
            action: action(int(body, 4)).ok_or_else(|| format!("decoding plan for {id}: invalid change action {}", int(body, 4)))?,
            mode: match int(body, 10) {
                0 => Mode::Normal,
                1 => Mode::Destroy,
                2 => Mode::RefreshOnly,
                n => return Err(format!("decoding mode for {id}: unsupported mode {n}")),
            },
            applyable: int(body, 7) != 0,
            complete: int(body, 8) != 0,
            needs: BTreeSet::new(), users: BTreeSet::new(), inputs: BTreeMap::new(), outputs: BTreeMap::new(), changes: BTreeMap::new(), objects: BTreeMap::new(), held: Vec::new(), invocations: Vec::new(),
        };
        for (n, f) in Fields(body) {
            match n {
                3 => drop(c.inputs.extend([named_value(f.bytes()).map_err(|e| format!("decoding sensitive path for {id}: {e}"))?])),
                5 => {
                    let dep = Instance::parse(f.str()).ok_or_else(|| format!("invalid component address syntax in {}", go_quote(f.str())))?;
                    if dep.key != Key::None {
                        return Err(format!("invalid component address syntax in {}: is actually a component instance address", go_quote(f.str())));
                    }
                    c.needs.insert(dep.comp);
                }
                6 => drop(c.outputs.extend([named_value(f.bytes()).map_err(|e| format!("decoding output value {} for {id}: {e}", go_quote(text(f.bytes(), 1))))?])),
                _ => {}
            }
        }
        crate::funcs::parse_time(text(body, 2)).map_err(|_| format!("invalid plan timestamp {} for {id}", go_quote(text(body, 2))))?;
        self.components.entry(id).or_insert(c);
        Ok(())
    }

    /// Which object a change is about, and the component it belongs to.
    fn object(&mut self, change: &[u8]) -> Result<(ObjKey, &mut Planned), String> {
        let (at, addr, deposed, provider) = (text(change, 1), text(change, 4), text(change, 5), text(change, 6));
        let id = Instance::parse(at).ok_or_else(|| format!("invalid component instance address syntax in {}", go_quote(at)))?;
        if of_config(provider).is_none() {
            return Err(format!("invalid provider configuration address syntax in {}", go_quote(provider)));
        }
        let a = address(addr).ok_or_else(|| format!("invalid resource instance address syntax in {}", go_quote(addr)))?;
        if !deposed.is_empty() && (deposed.len() != 8 || !deposed.bytes().all(|c| c.is_ascii_hexdigit())) {
            return Err(format!("invalid deposed key syntax in {}", go_quote(deposed)));
        }
        let c = self.components.get_mut(&id).ok_or_else(|| format!("resource instance change for unannounced component instance {id}"))?;
        Ok(((a, (!deposed.is_empty()).then(|| deposed.to_string())), c))
    }

    fn running(&mut self, body: &[u8]) -> Result<&mut Planned, String> {
        let at = text(body, 1);
        let id = Instance::parse(at).ok_or_else(|| format!("invalid component instance address syntax in {}", go_quote(at)))?;
        if actions::parse_target(text(body, 3)).is_err() {
            return Err(format!("invalid action invocation address syntax in {}", go_quote(text(body, 3))));
        }
        self.components.get_mut(&id).ok_or_else(|| format!("action invocation change for unannounced component instance {id}"))
    }

    /// Completes the plan once every record was added.
    pub fn finish(mut self) -> Result<Loaded, String> {
        if !self.header {
            return Err("missing PlanHeader".into());
        }
        let edges: Vec<(Comp, Comp)> = self.components.iter().flat_map(|(id, c)| c.needs.iter().map(|n| (n.clone(), id.comp.clone()))).collect();
        for (need, user) in edges {
            for (_, c) in self.components.iter_mut().filter(|(id, _)| id.comp == need) {
                c.users.insert(user.clone());
            }
        }
        Ok(self)
    }
}

impl Planned {
    fn destroys(&self) -> bool {
        matches!(self.action, Action::Delete | Action::Forget)
    }

    fn prior(&self) -> State {
        let mut s = State::default();
        for ((a, deposed), o) in &self.objects {
            let Some((obj, provider)) = o else { continue };
            let i = s.resources.entry(a.clone()).or_insert_with(Inst::default);
            i.provider = provider.clone();
            match deposed {
                Some(k) => drop(i.deposed.insert(k.clone(), obj.clone())),
                None => i.current = Some(obj.clone()),
            }
        }
        s
    }

    fn affected(&self) -> BTreeSet<ObjKey> {
        self.changes.keys().chain(self.objects.keys()).cloned().collect()
    }

    /// Whether carrying the changes out would do nothing.
    fn idle(&self) -> bool {
        self.invocations.is_empty() && self.changes.values().all(|c| {
            let change = sub(c, 9);
            int(change, 1) == 0 && field(change, 5).is_none() && !moved(c)
        })
    }
}

fn moved(change: &[u8]) -> bool {
    !matches!(text(change, 14), "" ) && text(change, 14) != text(change, 13)
}

/// What applying one component instance came to.
pub struct Applied {
    state: State,
    affected: BTreeSet<ObjKey>,
    complete: bool,
}

/// An instance a `removed` block takes away.
struct Gone<'a> {
    id: Instance,
    cx: Cx<'a>,
    block: &'a Removed,
}

pub struct Applying<'a> {
    plan: &'a Loaded,
    done: RefCell<BTreeMap<Instance, Option<Rc<Applied>>>>,
    gone: RefCell<Option<Rc<Vec<Gone<'a>>>>>,
}

/// The block that calls for an instance.
enum Who<'w, 'a> {
    Component(&'w Cx<'a>, &'a Component),
    Removed(&'w Cx<'a>, &'a Removed),
}

/// Nothing to save to: the caller learns of the new state as it is reported.
struct Unsaved;

impl crate::apply::Persist for Unsaved {
    fn save(&self, _: &State, _: i64) -> Result<(), String> {
        Ok(())
    }
}

/// Tells the reporting side that no more is coming, however the run ends.
struct Last(std::sync::mpsc::Sender<Option<Vec<u8>>>);

impl Drop for Last {
    fn drop(&mut self) {
        let _ = self.0.send(None);
    }
}

fn trigger(m: Msg, first: u32, id: &Instance, by: &By) -> Msg {
    match by {
        By::Trigger { res, block, index, event, .. } => {
            let at = Msg::new().str(1, &id.to_string()).str(2, &res.to_string());
            m.msg(first, &Msg::new().msg(1, &at.0).int(2, event_number(*event)).int(3, *block as i64).int(4, *index as i64).0)
        }
        By::Cli(_) => m.msg(first + 1, &[]),
    }
}

/// The number every `ActionTriggerEvent` enum has for an event.
pub(super) fn event_number(e: actions::Event) -> i64 {
    actions::EVENTS.iter().position(|x| x.0 == e).map_or(0, |n| n as i64 + 1)
}

fn invocation_status(id: &Instance, i: &actions::Invocation, n: i64) -> Vec<u8> {
    let at = Msg::new().str(1, &id.to_string()).str(2, &i.act.to_string());
    let m = Msg::new().msg(1, &at.0).int(2, n).str(3, &of_config(&i.provider).map_or_else(String::new, |a| a.to_string()));
    Msg::new().msg(10, &trigger(m, 4, id, &i.by).0).0
}

/// The progress report of a planned invocation.
pub(super) fn invocation_planned(id: &Instance, i: &actions::Invocation) -> Vec<u8> {
    let at = Msg::new().str(1, &id.to_string()).str(2, &i.act.to_string());
    let m = Msg::new().msg(1, &at.0).str(2, &of_config(&i.provider).map_or_else(String::new, |a| a.to_string()));
    Msg::new().msg(9, &trigger(m, 3, id, &i.by).0).0
}

/// The plan record of an invocation, and its description.
pub(super) fn invocation_record(id: &Instance, i: &actions::Invocation) -> (Msg, Msg) {
    let ty = i.schema.ty();
    let provider = of_config(&i.provider).map_or_else(String::new, |a| a.to_string());
    let mut inv = Msg::new().str(1, &i.act.to_string()).str(2, &i.provider).msg(4, &data::plan_value(&i.config, &ty));
    for p in crate::state::marked_paths(&i.config) {
        inv = inv.msg(5, &data::plan_path(&p));
    }
    inv = match &i.by {
        By::Trigger { res, block, index, event, on_failure } => {
            let on = actions::FAILURES.iter().position(|f| f.0 == *on_failure).unwrap_or(0) as i64;
            inv.msg(6, &Msg::new().str(1, &res.to_string()).int(2, event_number(*event)).int(3, *block as i64).int(4, *index as i64).int(5, on).0)
        }
        By::Cli(c) => inv.msg(7, &Msg::new().str(1, &c.as_ref().map_or_else(String::new, |c| c.to_string())).0),
    };
    let raw = Msg::new().str(1, &id.to_string()).str(3, &i.act.to_string()).str(4, &provider).msg(2, &inv.0);
    let at = Msg::new().str(1, &id.to_string()).str(2, &i.act.to_string());
    let shown = Msg::new().msg(1, &at.0).str(2, &provider).str(3, &i.act.ty).msg(4, &data::rpc_value(&i.config, &ty));
    (raw, trigger(shown, 6, id, &i.by))
}

/// The plan record of an action that waits along with what triggers it, and
/// its description. Which event it is for is not known yet.
pub(super) fn waiting_record(id: &Instance, res: &Addr, w: &actions::Waiting) -> (Msg, Msg) {
    let provider = of_config(&w.provider).map_or_else(String::new, |a| a.to_string());
    let on = actions::FAILURES.iter().position(|f| f.0 == w.on_failure).unwrap_or(0) as i64;
    let by = Msg::new().str(1, &res.to_string()).int(3, w.block as i64).int(4, w.index as i64).int(5, on);
    let inv = Msg::new().str(1, &w.act.to_string()).str(2, &w.provider).msg(6, &by.0);
    let raw = Msg::new().str(1, &id.to_string()).str(3, &w.act.to_string()).str(4, &provider).msg(2, &inv.0);
    let at = Msg::new().str(1, &id.to_string()).str(2, &w.act.to_string());
    let from = Msg::new().msg(1, &Msg::new().str(1, &id.to_string()).str(2, &res.to_string()).0).int(3, w.block as i64).int(4, w.index as i64);
    let shown = Msg::new().msg(1, &at.0).str(2, &provider).str(3, &w.act.ty).msg(6, &from.0);
    (raw, shown)
}

/// One record of the new state; without a value the key is dropped.
fn raw(key: &str, any: Option<&[u8]>) -> Msg {
    let m = Msg::new().str(1, key);
    match any {
        Some(a) => m.msg(2, a),
        None => m,
    }
}

fn applied_change(parts: &[(Msg, Msg)]) -> Event {
    let m = parts.iter().fold(Msg::new(), |m, p| m.msg(1, &p.0.0));
    Event::Applied(parts.iter().fold(m, |m, p| m.msg(2, &p.1.0)).0)
}

const DELETED: u32 = 4;
const MOVED: u32 = 6;

/// A key that is gone from the state.
fn dropped(key: &str, why: u32) -> (Msg, Msg) {
    (raw(key, None), Msg::new().str(1, key).msg(why, &[]))
}

fn object_key(id: &Instance, a: &Addr, deposed: Option<&str>) -> String {
    format!("RSRC{id},{a},{}", deposed.unwrap_or("cur"))
}

pub(super) fn dropped_object(id: &Instance, a: &Addr, deposed: Option<&str>) -> Event {
    applied_change(&[dropped(&object_key(id, a, deposed), DELETED)])
}

/// The record of an object as it is now, which may have been at `before`.
#[allow(clippy::too_many_arguments)]
pub(super) fn object_change(id: &Instance, a: &Addr, deposed: Option<&str>, obj: &Obj, provider: &str, source: &crate::registry::ProviderAddr, ty: &Type, before: Option<&str>) -> Result<Event, String> {
    let value = Value::from_json(obj.attrs.as_ref().unwrap_or(&crate::json::Json::Null), ty).map_err(|why| format!("encoding {id}.{a}: cannot decode new state for {id}.{a} in preparation for saving it: {why}"))?;
    let value = obj.sensitive.iter().fold(value, |v, p| update_path(&v, p, &|x| x.clone().marked(SENSITIVE)));
    let mut parts = Vec::new();
    if let Some(before) = before {
        parts.push(dropped(&format!("RSRC{id},{before},cur"), MOVED));
    }
    let key = object_key(id, a, deposed);
    let at = Msg::new().str(1, &id.to_string()).str(2, &a.to_string()).str(3, deposed.unwrap_or(""));
    let shown = Msg::new().msg(1, &at.0).msg(2, &data::rpc_value(&value, ty)).int(4, if a.res.data { 2 } else { 1 }).str(5, &a.res.ty).str(6, &source.to_string());
    let any = data::any("tfstackdata1.StateResourceInstanceObjectV1", &data::record_object(obj, provider));
    parts.push((raw(&key, Some(&any)), Msg::new().str(1, &key).msg(2, &shown.0)));
    Ok(applied_change(&parts))
}

/// The record of a component instance, with what it needs and is needed by.
pub(super) fn component_change(id: &Instance, outputs: &BTreeMap<String, Value>, inputs: &BTreeMap<String, Value>, needs: &BTreeSet<Comp>, users: &BTreeSet<Comp>) -> Event {
    let key = format!("CMPT{id}");
    let mut body = Msg::new();
    let mut shown = Msg::new().str(3, &id.comp.to_string()).str(1, &id.to_string());
    for (n, v) in outputs {
        body = body.msg(1, &entry(n, &data::record_value(v, &Type::Dyn)).0);
        shown = shown.msg(2, &entry(n, &data::rpc_value(v, &Type::Dyn)).0);
    }
    for (n, v) in inputs {
        body = body.msg(2, &entry(n, &data::record_value(v, &Type::Dyn)).0);
    }
    body = needs.iter().fold(body, |b, d| b.str(3, &d.to_string()));
    body = users.iter().fold(body, |b, d| b.str(4, &d.to_string()));
    let any = data::any("tfstackdata1.StateComponentInstanceV1", &body.0);
    applied_change(&[(raw(&key, Some(&any)), Msg::new().str(1, &key).msg(5, &shown.0))])
}

fn dynamic(v: &Value) -> Vec<u8> {
    data::any("tfstackdata1.DynamicValue", &data::record_value(v, &Type::Dyn))
}

impl<'a> Ev<'a> {
    fn applying(&self) -> &Applying<'a> {
        self.r().applying.as_ref().expect("applying")
    }

    /// The outputs of a component instance, applying it first where they
    /// depend on that.
    pub(super) fn applied_value(&self, at: &At<'a>, c: &'a Component, key: &Key, rep: &Option<(Value, Value)>) -> Value {
        let id = Instance { comp: Comp { stack: stack_inst(at), name: c.name.clone() }, key: key.clone() };
        let any = Value::unknown(Type::Dyn);
        let Some(plan) = self.applying().plan.components.get(&id) else { return any };
        let object = |m: BTreeMap<Str, Value>| Value::object(m);
        if plan.destroys() {
            return object(plan.outputs.iter().map(|(n, v)| (n.as_str().into(), v.clone())).collect());
        }
        let cx = Cx { at: at.clone(), each: c.for_each.is_some(), no_providers: false, rep: rep.clone() };
        let Some(done) = self.applied(&id, &Who::Component(&cx, c)) else { return any };
        let mut out: BTreeMap<Str, Value> = done.state.outputs.iter().map(|(n, v)| (n.clone(), v.clone())).collect();
        if let Ok((module, _)) = self.load_module(&c.from, "Can't load module for component") {
            for n in module.modules[0].outputs.keys() {
                out.entry(n.clone()).or_insert_with(|| Value::unknown(Type::Dyn));
            }
        }
        object(out)
    }

    /// Whether every instance of a component was applied in full.
    fn settled(&self, at: &At<'a>, c: &'a Component) -> bool {
        self.component_each(at, c).iter().filter(|(k, _)| *k != Key::Wildcard).all(|(k, rep)| {
            let id = Instance { comp: Comp { stack: stack_inst(at), name: c.name.clone() }, key: k.clone() };
            let cx = Cx { at: at.clone(), each: c.for_each.is_some(), no_providers: false, rep: rep.clone() };
            self.applied(&id, &Who::Component(&cx, c)).is_some_and(|a| a.complete)
        })
    }

    /// Everything `removed` blocks take away in this plan.
    fn gone(&self) -> Rc<Vec<Gone<'a>>> {
        if let Some(g) = &*self.applying().gone.borrow() {
            return g.clone();
        }
        let mut out = Vec::new();
        self.gone_under(&At { node: self.root, path: Vec::new(), inst: Vec::new() }, &mut out);
        let out = Rc::new(out);
        *self.applying().gone.borrow_mut() = Some(out.clone());
        out
    }

    fn gone_under(&self, at: &At<'a>, out: &mut Vec<Gone<'a>>) {
        let stack = &at.node.stack;
        for r in stack.removed_components.values().flatten() {
            for (id, cx) in self.targets(at, r) {
                if self.applying().plan.components.contains_key(&id) && !out.iter().any(|g| g.id == id) {
                    out.push(Gone { id, cx, block: r });
                }
            }
        }
        for name in stack.embedded.keys() {
            for (child, _) in self.calls(at, name) {
                self.gone_under(&child, out);
            }
        }
    }

    /// Applies a component instance, once.
    fn applied(&self, id: &Instance, who: &Who<'_, 'a>) -> Option<Rc<Applied>> {
        if let Some(a) = self.applying().done.borrow().get(id) {
            return a.clone();
        }
        let Some(plan) = self.applying().plan.components.get(id) else {
            self.report(Diag::error("Component instance apply not scheduled", format!("Terraform needs the result from applying changes to {id}, but that apply was apparently not scheduled to run: no result for unscheduled change to {id}. This is a bug in Terraform.")));
            return None;
        };
        if !self.enter(format!("{id} apply")) {
            return None;
        }
        let done = self.apply_instance(id, plan, who).map(Rc::new);
        self.leave();
        self.applying().done.borrow_mut().insert(id.clone(), done.clone());
        done
    }

    /// Whether everything that has to come first went well.
    fn cleared(&self, plan: &'a Planned) -> bool {
        let first = if plan.destroys() { &plan.users } else { &plan.needs };
        for comp in first {
            let Some(at) = self.comp_at(&comp.stack) else { continue };
            let Some(c) = at.node.stack.components.get(&comp.name) else { continue };
            if !self.settled(&at, c) {
                return false;
            }
        }
        if plan.destroys() {
            for g in self.gone().iter().filter(|g| plan.needs.contains(&g.id.comp)) {
                if !self.applied(&g.id, &Who::Removed(&g.cx, g.block)).is_some_and(|a| a.complete) {
                    return false;
                }
            }
        }
        true
    }

    fn apply_instance(&self, id: &Instance, plan: &'a Planned, who: &Who<'_, 'a>) -> Option<Applied> {
        let skipped = || Applied { state: plan.prior(), affected: BTreeSet::new(), complete: false };
        let status = |n: i64| self.event(Event::Progress(msg_status(id, n)));
        if !self.cleared(plan) || STOP.load(Ordering::Relaxed) {
            return Some(skipped());
        }
        let (cx, from, providers, decl) = match who {
            Who::Component(cx, c) => (*cx, &c.from, &c.providers, c.decl),
            Who::Removed(cx, r) => (*cx, &r.from, &r.providers, r.decl),
        };
        if matches!(who, Who::Component(..)) && plan.mode == Mode::Destroy && plan.idle() {
            status(PENDING);
            status(APPLYING);
            self.event(Event::Progress(Counts::default().message(id)));
            status(APPLIED);
            return Some(Applied { state: plan.prior(), affected: plan.affected(), complete: true });
        }
        let Ok((config, walker)) = self.load_module(from, "Can't load module for component") else { return Some(skipped()) };
        let values: BTreeMap<Str, Value> = match who {
            Who::Component(cx, c) => {
                let (value, d) = self.component_inputs(cx, c, &config);
                let bad = self.report_all(d);
                let Some(value) = value.filter(|_| !bad) else { return Some(skipped()) };
                config.modules[0].vars.iter().map(|(n, v)| {
                    let x = if value.is_known() { value.attr(n).unwrap_or_else(|| Value::null(v.ty.clone())) } else { Value::unknown(v.ty.clone()) };
                    (n.clone(), x)
                }).collect()
            }
            Who::Removed(..) => config.modules[0].vars.keys().filter_map(|n| Some((n.clone(), plan.inputs.get(&**n)?.clone()))).collect(),
        };
        status(PENDING);
        status(APPLYING);
        let external = self.externals(cx, providers, decl, id).ok()?;
        let mut counts = Counts { defer: plan.held.len() as i64, ..Counts::default() };
        let (state, failed) = if plan.applyable {
            let mut core = match self.core(config, values, &external, plan.prior(), plan.mode) {
                Ok(c) => c,
                Err(()) => {
                    status(ERRORED);
                    return Some(skipped());
                }
            };
            crate::moves::prepare(&mut core);
            if let Err(why) = self.restore(&mut core, plan) {
                self.report(Diag::error("Inconsistent component instance plan", format!("The plan for {id} is inconsistent with its prior state: {why}.")));
                status(ERRORED);
                return Some(skipped());
            }
            self.carry_out(id, core, &walker, plan, &mut counts)
        } else {
            (plan.prior(), false)
        };
        self.event(Event::Progress(counts.message(id)));
        status(if failed { ERRORED } else { APPLIED });
        Some(Applied { state, affected: plan.affected(), complete: !failed })
    }

    /// Loads the recorded changes into the engine.
    fn restore(&self, core: &mut Core, plan: &Planned) -> Result<(), String> {
        core.partial = true;
        let schema = |core: &Core, provider: &str, a: &Addr| {
            let failed = || format!("cannot load the provider for {a}");
            let p = core.provider(&ProvRef::from_state(&core.cfg, provider).ok_or_else(failed)?).map_err(|()| failed())?;
            let s = core.schema(&p, &a.res, None).map_err(|()| failed())?;
            Ok::<_, String>((p, s))
        };
        // What is there already, and what is about to be.
        let prior = lock(&core.state).clone();
        for (a, i) in &prior.resources {
            let Some(o) = &i.current else { continue };
            let (p, s) = schema(core, &i.provider, a)?;
            let v = crate::plan::load(core, &p, &s, &a.to_string(), a, o).map_err(|()| format!("cannot decode the state of {a}"))?;
            core.set_value(a, v);
        }
        for raw in &plan.held {
            let a = address(text(raw, 13)).ok_or("invalid resource instance address")?;
            let (_, s) = schema(core, text(raw, 8), &a)?;
            if let Some(m) = core.module_of(&a.module) {
                core.put_off.insert((m, a.res), s.ty());
            }
        }
        for ((a, deposed), raw) in &plan.changes {
            let (_, s) = schema(core, text(raw, 8), a)?;
            let c = change(raw, a.clone(), s)?;
            if deposed.is_none() && !matches!(c.action, Action::Delete | Action::Forget) {
                core.set_value(a, c.after.clone());
            }
            lock(&core.changes).insert((a.clone(), deposed.clone()), c);
        }
        for raw in &plan.invocations {
            let i = invocation(core, raw)?;
            lock(&core.invocations).push(i);
        }
        Ok(())
    }

    /// Runs the engine, passing on what it reports while it does.
    fn carry_out(&self, id: &Instance, mut core: Core, walker: &super::validate::Walker, plan: &Planned, counts: &mut Counts) -> (State, bool) {
        for i in lock(&core.invocations).iter() {
            self.event(Event::Progress(invocation_status(id, i, 1)));
        }
        #[derive(Default)]
        struct Heard {
            doing: BTreeMap<ObjKey, Action>,
            done: BTreeSet<ObjKey>,
        }
        let heard = Arc::new(Mutex::new(Heard::default()));
        let (tx, rx) = std::sync::mpsc::channel();
        let last = Last(tx.clone());
        let (at, notes) = (id.clone(), heard.clone());
        core.listener = Some(Box::new(move |s: Seen| {
            let object = |a: &Addr, deposed: Option<&str>, provider: &str, n: i64| {
                let addr = Msg::new().str(1, &at.to_string()).str(2, &a.to_string()).str(3, deposed.unwrap_or(""));
                let m = Msg::new().msg(1, &addr.0).int(2, n).str(3, &of_config(provider).map_or_else(String::new, |a| a.to_string()));
                Msg::new().msg(2, &m.0).0
            };
            let message = match s {
                Seen::Settling(a, provider, done) => object(a, None, provider, if done { 5 } else { 4 }),
                Seen::Object(a, deposed, provider, hook) => {
                    let key = (a.clone(), deposed.map(String::from));
                    let mut h = lock(&notes);
                    let n = match hook {
                        Hook::Start(x, _) => {
                            let x = match (h.doing.get(&key), *x) {
                                (Some(Action::Delete), Action::Create) => Action::DeleteThenCreate,
                                (Some(Action::Create), Action::Delete) => Action::CreateThenDelete,
                                (_, x) => x,
                            };
                            h.doing.insert(key, x);
                            6
                        }
                        Hook::Done(..) => {
                            h.done.insert(key);
                            7
                        }
                        Hook::Failed(..) => 8,
                        _ => return,
                    };
                    object(a, deposed, provider, n)
                }
                Seen::Action(i, stage) => match stage {
                    Stage::Start => invocation_status(&at, i, 2),
                    Stage::Done => invocation_status(&at, i, 3),
                    Stage::Failed(_) => invocation_status(&at, i, 4),
                    Stage::Progress(text) => {
                        let addr = Msg::new().str(1, &at.to_string()).str(2, &i.act.to_string());
                        let m = Msg::new().msg(1, &addr.0).str(2, text).str(3, &of_config(&i.provider).map_or_else(String::new, |a| a.to_string()));
                        Msg::new().msg(11, &trigger(m, 4, &at, &i.by).0).0
                    }
                },
            };
            let _ = tx.send(Some(message));
        }));
        std::thread::scope(|s| {
            let core = &core;
            s.spawn(move || {
                let _last = last;
                run::interruptible(core, || crate::apply::run(core, &Unsaved, &Default::default()));
                if !core.failed() && !STOP.load(Ordering::Relaxed) {
                    crate::plan::checks(core);
                }
            });
            while let Ok(Some(m)) = rx.recv() {
                self.event(Event::Progress(m));
            }
        });
        core.stop_providers();
        let mut found = crate::cli::drain(&core);
        found.iter_mut().for_each(|d| walker.rename(d));
        let failed = self.report_run(found);

        let heard = lock(&heard);
        let planned = |k: &ObjKey| plan.changes.get(k).map(|c| (action(int(sub(c, 9), 1)).unwrap_or(Action::NoOp), c));
        for k in &heard.done {
            counts.count(heard.doing.get(k).copied().unwrap_or(Action::NoOp));
            if planned(k).is_some_and(|p| p.0.leaves()) {
                counts.forget += 1;
            }
        }
        for k in plan.affected().iter().filter(|k| !heard.done.contains(*k)) {
            match planned(k) {
                Some((Action::NoOp, c)) => {
                    counts.import += i64::from(field(sub(c, 9), 5).is_some());
                    counts.moved += i64::from(moved(c));
                }
                Some((Action::Forget | Action::ForgetThenCreate, _)) => counts.forget += 1,
                _ => {}
            }
        }
        let state = lock(&core.state).clone();
        (state, failed)
    }

    // ---- Reports ----

    /// Records what became of a component instance.
    fn record(&self, id: &Instance, plan: &Planned, done: &Applied, inputs: &BTreeMap<String, Value>) {
        let mut failed = false;
        for (a, deposed) in &done.affected {
            let found = objects(&done.state).find(|o| o.0 == *a && o.1 == *deposed);
            let Some((_, _, obj, provider)) = found else {
                self.event(dropped_object(id, a, deposed.as_deref()));
                continue;
            };
            let source = of_config(provider);
            let schema = source.as_ref().ok_or_else(|| "unknown provider".to_string()).and_then(|p| {
                self.provider(p)?.schema(&(a.res.data, a.res.ty.clone())).ok_or_else(|| format!("schema does not include {} {}", if a.res.data { "DataResourceMode" } else { "ManagedResourceMode" }, go_quote(&a.res.ty)))
            });
            let schema = match schema {
                Ok(s) => s,
                Err(why) => {
                    failed = true;
                    let r = Addr { key: crate::state::Key::None, ..a.clone() };
                    self.report(Diag::error("Can't fetch provider schema to save new state", format!("Failed to retrieve the schema for {r} from provider {}: {why}. This is a bug in Terraform.\n\nThe new state for this object cannot be saved. If this object was only just created, you may need to delete it manually in the target system to reconcile with the Terraform state before trying again.", source.map_or_else(String::new, |s| s.to_string()))));
                    continue;
                }
            };
            let before = plan.changes.get(&(a.clone(), deposed.clone())).filter(|c| moved(c)).map(|c| text(c, 14));
            let Some(source) = source else { continue };
            match object_change(id, a, deposed.as_deref(), obj, provider, &source, &schema.ty(), before) {
                Ok(e) => self.event(e),
                Err(why) => self.report(Diag::error("Incorrectly-constructed apply result", format!("Failed to serialize a *stacks.AppliedChange value for recording in the updated state: {why}.\n\nThis is a bug in Terraform; please report it!"))),
            }
        }
        let key = format!("CMPT{id}");
        if plan.complete && plan.destroys() && done.state.resources.is_empty() && done.state.outputs.is_empty() && !failed {
            self.event(applied_change(&[dropped(&key, DELETED)]));
            return;
        }
        let outputs = done.state.outputs.iter().map(|(n, v)| (n.to_string(), v.clone())).collect();
        self.event(component_change(id, &outputs, inputs, &plan.needs, &plan.users));
    }

    /// Applies one component instance and records the result.
    fn settle(&self, id: &Instance, who: &Who<'_, 'a>) {
        let inputs: BTreeMap<String, Value> = match who {
            Who::Component(cx, c) => {
                let Ok((config, _)) = self.load_module(&c.from, "Can't load module for component") else { return };
                let (value, d) = self.component_inputs(cx, c, &config);
                let bad = self.report_all(d);
                let value = value.filter(|v| !bad && v.is_known());
                value.as_ref().and_then(Value::entries).map_or_else(BTreeMap::new, |m| m.iter().map(|(n, v)| (n.to_string(), v.clone())).collect())
            }
            Who::Removed(..) => self.applying().plan.components.get(id).map_or_else(BTreeMap::new, |p| p.inputs.clone()),
        };
        let done = self.applied(id, who);
        if let (Some(done), Some(plan)) = (done, self.applying().plan.components.get(id)) {
            self.record(id, plan, &done, &inputs);
        }
    }

    fn apply_under(&self, at: &At<'a>) {
        let stack = &at.node.stack;
        for c in stack.components.values() {
            let comp = Comp { stack: stack_inst(at), name: c.name.clone() };
            for (key, rep) in self.component_each(at, c).iter() {
                let cx = Cx { at: at.clone(), each: c.for_each.is_some(), no_providers: false, rep: rep.clone() };
                if *key != Key::Wildcard {
                    self.settle(&Instance { comp: comp.clone(), key: key.clone() }, &Who::Component(&cx, c));
                    continue;
                }
                // Which instances there are is still open, so those the plan
                // knows of stay as they are.
                for (id, plan) in self.applying().plan.components.iter().filter(|(id, _)| id.comp == comp && id.key != Key::Wildcard) {
                    self.record(id, plan, &Applied { state: plan.prior(), affected: BTreeSet::new(), complete: false }, &plan.inputs);
                }
            }
        }
        for name in stack.locals.keys() {
            let (_, d) = self.local(at, name);
            self.report_all(d);
        }
        for name in stack.embedded.keys() {
            for (child, _) in self.calls(at, name) {
                self.apply_under(&child);
            }
        }
    }

    fn apply_root(&self) {
        let at = At { node: self.root, path: Vec::new(), inst: Vec::new() };
        let plan = self.applying().plan;
        let removed = |key: String| self.event(applied_change(&[dropped(&key, DELETED)]));
        for (name, v) in &at.node.stack.variables {
            let given = self.r().inputs.get(name).filter(|v| !v.is_null());
            if given.is_none() && v.default.is_none() {
                self.report(Diag::error("No value for required variable", format!("The root input variable {} is not set, and has no default value.", go_quote(&format!("var.{name}")))).at(v.decl));
                continue;
            }
            let value = self.root_input(name);
            let planned = plan.inputs.get(name);
            if !v.ephemeral && planned.is_some_and(|p| !crate::objchange::values_compatible(&p.unmark_deep(), &value.unmark_deep())) {
                self.report(Diag::error("Inconsistent value for input variable during apply", format!("The value for non-ephemeral input variable {} was set to a different value during apply than was set during plan. Only ephemeral input variables can change between the plan and apply phases.", go_quote(name))).at(v.decl));
                continue;
            }
            if plan.gone_inputs.contains(name) {
                continue;
            }
            let value = if v.ephemeral { Value::null(value.ty.clone()) } else { value };
            let key = format!("VRBLvar.{name}");
            let shown = Msg::new().str(1, name).msg(2, &data::rpc_value(&value, &Type::Dyn));
            self.event(applied_change(&[(raw(&key, Some(&dynamic(&value))), Msg::new().str(1, &key).msg(7, &shown.0))]));
        }
        for (name, o) in &at.node.stack.outputs {
            let (value, d) = self.output(&at, o);
            if self.report_all(d) || plan.gone_outputs.contains(name) {
                continue;
            }
            let value = if o.ephemeral { Value::null(value.ty.clone()) } else { value };
            let key = format!("OTPToutput.{name}");
            let shown = Msg::new().str(1, name).msg(2, &data::rpc_value(&value, &Type::Dyn));
            self.event(applied_change(&[(raw(&key, Some(&dynamic(&value))), Msg::new().str(1, &key).msg(3, &shown.0))]));
        }
        plan.gone_outputs.iter().for_each(|n| removed(format!("OTPToutput.{n}")));
        plan.gone_inputs.iter().for_each(|n| removed(format!("VRBLvar.{n}")));
        plan.gone_components.iter().for_each(|c| removed(format!("CMPT{c}")));
    }
}

/// Reads a recorded change back.
fn change(raw: &[u8], addr: Addr, schema: Arc<crate::schema::Block>) -> Result<Change, String> {
    let body = sub(raw, 9);
    let ty = schema.ty();
    let action = action(int(body, 1)).ok_or_else(|| format!("invalid resource instance change: invalid change action {}", int(body, 1)))?;
    let mut values = Fields(body).filter(|(n, _)| *n == 2).map(|(_, f)| crate::wire::unpack(sub(f.bytes(), 1), &ty)).collect::<Result<Vec<_>, _>>()?.into_iter();
    let none = || Value::null(ty.clone());
    let one = values.next().unwrap_or_else(none);
    let (before, after) = match action {
        Action::Create => (none(), one),
        Action::Delete | Action::Forget => (one, none()),
        Action::NoOp => (one.clone(), one),
        _ => (one, values.next().unwrap_or_else(none)),
    };
    let marked = |v: Value, n: u32| -> Result<Value, String> {
        Fields(body).filter(|(f, _)| *f == n).try_fold(v, |v, (_, f)| {
            let p = data::read_plan_path(f.bytes()).ok_or("invalid sensitive value path")?;
            Ok(update_path(&v, &p, &|x| x.clone().marked(SENSITIVE)))
        })
    };
    let reason = match int(raw, 12) {
        1 => Reason::Tainted,
        2 => Reason::Requested,
        4 => Reason::NoConfig,
        5 => Reason::WrongRepetition,
        6 => Reason::CountIndex,
        7 => Reason::EachKey,
        8 => Reason::NoModule,
        9 => Reason::Triggers,
        10 => Reason::ConfigUnknown,
        11 => Reason::DepPending,
        _ => Reason::None,
    };
    let replace = Fields(raw).filter(|(n, _)| *n == 11).map(|(_, f)| data::read_plan_path(f.bytes()).ok_or("invalid path in required replace")).collect::<Result<Vec<_>, _>>()?;
    Ok(Change {
        prev: Some(text(raw, 14)).filter(|p| !p.is_empty()).and_then(address).filter(|p| *p != addr),
        addr,
        deposed: Some(text(raw, 7).to_string()).filter(|d| !d.is_empty()),
        action,
        reason,
        before: marked(before, 3)?,
        after: marked(after, 4)?,
        replace,
        private: sub(raw, 10).to_vec(),
        provider: text(raw, 8).to_string(),
        import: field(body, 5).map(|i| crate::imports::By::Id(text(i.bytes(), 1).to_string())),
        generated: None,
        ids: (None, None),
        schema,
        cbd: action.creates_first(),
    })
}

/// Reads a recorded action invocation back.
fn invocation(core: &Core, raw: &[u8]) -> Result<actions::Invocation, String> {
    let name = text(raw, 1);
    let bad = || format!("invalid action invocation address {}", go_quote(name));
    // An action is addressed like a resource behind the word `action`.
    let place = match name.rfind("action.") {
        Some(i) => address(&format!("{}{}", &name[..i], &name[i + 7..])).ok_or_else(bad)?,
        None => return Err(bad()),
    };
    let provider = text(raw, 2).to_string();
    let failed = || format!("cannot load the provider for {name}");
    let p = core.provider(&ProvRef::from_state(&core.cfg, &provider).ok_or_else(failed)?).map_err(|()| failed())?;
    let schema = p.section(11, &place.res.ty).ok_or_else(failed)?;
    let mut config = crate::wire::unpack(sub(sub(raw, 4), 1), &schema.ty())?;
    for (_, f) in Fields(raw).filter(|(n, _)| *n == 5) {
        let path = data::read_plan_path(f.bytes()).ok_or("invalid sensitive value path")?;
        config = update_path(&config, &path, &|x| x.clone().marked(SENSITIVE));
    }
    let by = match field(raw, 6) {
        Some(t) => {
            let t = t.bytes();
            By::Trigger {
                res: address(text(t, 1)).ok_or_else(bad)?,
                block: int(t, 3) as usize,
                index: int(t, 4) as usize,
                event: usize::try_from(int(t, 2) - 1).ok().and_then(|n| actions::EVENTS.get(n)).ok_or("invalid action trigger event")?.0,
                on_failure: usize::try_from(int(t, 5)).ok().and_then(|n| actions::FAILURES.get(n)).ok_or("invalid action failure mode")?.0,
            }
        }
        None => By::Cli(address(text(sub(raw, 7), 1))),
    };
    let act = actions::Act { module: place.module, ty: place.res.ty, name: place.res.name, key: place.key };
    Ok(actions::Invocation { act, provider, schema, config, by })
}

/// Applies a plan, reporting as it goes.
pub fn apply(q: Request, plan: &Loaded, emit: &dyn Fn(Event)) {
    if !plan.applyable {
        emit(Event::Diag(Diag::error("Invalid apply request", "Cannot begin the apply phase: plan is not applyable.")));
        return;
    }
    let mut inputs = plan.inputs.clone();
    inputs.extend(q.inputs.iter().map(|(n, v)| (n.clone(), v.clone())));
    let state = StackState::default();
    let run = Run {
        applying: Some(Applying { plan, done: Default::default(), gone: Default::default() }), inspecting: false,
        state: &state, inputs: &inputs, mode: Mode::Normal, emit, failed: Default::default(), said: Default::default(), outcomes: Default::default(), refreshes: Default::default(), expanded: Default::default(),
        announced: Default::default(), providers: Default::default(), slots: Default::default(),
    };
    let ev = Ev { root: q.root, bundle: q.bundle, locks: q.locks, factories: q.factories, busy: Default::default(), cycle: Default::default(), memo: Default::default(), started: Default::default(), now: plan.now, run: Some(run) };
    ev.apply_under(&At { node: q.root, path: Vec::new(), inst: Vec::new() });
    for g in ev.gone().iter() {
        ev.settle(&g.id, &Who::Removed(&g.cx, g.block));
    }
    ev.apply_root();
    if let Some(d) = ev.cycle.borrow_mut().take() {
        ev.report(d);
    }
    for p in ev.r().providers.borrow().values().flatten() {
        p.stop();
    }
}
