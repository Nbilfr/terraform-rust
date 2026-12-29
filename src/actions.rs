//! `action` blocks: provider operations that run when a resource changes, or
//! on request through `-invoke`.

use crate::apply::Counts;
use crate::config::{ActionKey, OnFailure, Resource, Trigger};
use crate::core::{lock, Core, Rep};
use crate::decode::{decode, exprs, suggest};
use crate::diag::{Diag, Diags};
use crate::graph::{provider_ref, ProvRef};
use crate::hcl::{Body, Ek, Expr, Range, Step};
use crate::json::Json;
use crate::plan::Ctx;
use crate::provider::{diags, errors, PDiag, Provider};
use crate::render::Action as Change;
use crate::schema::Block;
use crate::state::{mod_str, Addr, Key, ModPath, Target};
use crate::ui::{emit, obj};
use crate::value::{go_quote, Str, Type, Value, EPHEMERAL};
use crate::wire::{field, Msg};
use std::sync::atomic::Ordering;
use std::sync::Arc;

/// When an action runs, relative to the change that triggers it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Event {
    BeforeCreate,
    AfterCreate,
    BeforeUpdate,
    AfterUpdate,
    BeforeDestroy,
    AfterDestroy,
}

/// Each event with its names in the configuration and in output.
pub const EVENTS: [(Event, &str, &str); 6] = [
    (Event::BeforeCreate, "before_create", "BeforeCreate"),
    (Event::AfterCreate, "after_create", "AfterCreate"),
    (Event::BeforeUpdate, "before_update", "BeforeUpdate"),
    (Event::AfterUpdate, "after_update", "AfterUpdate"),
    (Event::BeforeDestroy, "before_destroy", "BeforeDestroy"),
    (Event::AfterDestroy, "after_destroy", "AfterDestroy"),
];

/// Events that come with creating or updating an object, by stage.
pub const BEFORE: [Event; 2] = [Event::BeforeCreate, Event::BeforeUpdate];
pub const AFTER: [Event; 2] = [Event::AfterCreate, Event::AfterUpdate];

impl Event {
    pub fn name(self) -> &'static str {
        EVENTS.iter().find(|e| e.0 == self).map_or("", |e| e.2)
    }

    pub fn is_before(self) -> bool {
        matches!(self, Event::BeforeCreate | Event::BeforeUpdate | Event::BeforeDestroy)
    }

    fn is_destroy(self) -> bool {
        matches!(self, Event::BeforeDestroy | Event::AfterDestroy)
    }

    fn fits(self, a: Change) -> bool {
        match self {
            Event::BeforeCreate | Event::AfterCreate => a.is_replace() || a == Change::Create,
            Event::BeforeUpdate | Event::AfterUpdate => a == Change::Update,
            Event::BeforeDestroy | Event::AfterDestroy => a.is_replace() || a == Change::Delete,
        }
    }
}

pub const FAILURES: [(OnFailure, &str, &str); 3] = [
    (OnFailure::Halt, "halt", "ActionOnFailureHalt"),
    (OnFailure::Taint, "taint", "ActionOnFailureTaint"),
    (OnFailure::Continue, "continue", "ActionOnFailureContinue"),
];

fn failure_name(f: OnFailure) -> &'static str {
    FAILURES.iter().find(|x| x.0 == f).map_or("", |x| x.2)
}

/// The address of one instance of an action.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Act {
    pub module: ModPath,
    pub ty: Str,
    pub name: Str,
    pub key: Key,
}

impl std::fmt::Display for Act {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let m = mod_str(&self.module);
        write!(f, "{m}{}action.{}.{}{}", if m.is_empty() { "" } else { "." }, self.ty, self.name, self.key)
    }
}

/// What makes an action run.
#[derive(Clone, Debug, PartialEq)]
pub enum By {
    Trigger { res: Addr, block: usize, index: usize, event: Event, on_failure: OnFailure },
    /// The command line, on behalf of a resource if the action needs one.
    Cli(Option<Addr>),
}

/// One planned run of an action.
#[derive(Clone)]
pub struct Invocation {
    pub act: Act,
    pub provider: String,
    pub schema: Arc<Block>,
    pub config: Value,
    pub by: By,
}

impl Invocation {
    fn order(&self) -> (bool, Option<&Addr>, usize, usize, &Act) {
        match &self.by {
            By::Trigger { res, block, index, .. } => (true, Some(res), *block, *index, &self.act),
            By::Cli(c) => (false, c.as_ref(), 0, 0, &self.act),
        }
    }

    /// The name shown while it runs.
    fn title(&self) -> String {
        match &self.by {
            By::Trigger { res, .. } => format!("{} (triggered by {res})", self.act),
            By::Cli(None) => format!("{} (triggered by CLI)", self.act),
            By::Cli(Some(c)) => format!("{} (triggered by CLI, called from {c})", self.act),
        }
    }
}

/// Drops what a resource was going to trigger.
pub fn unplan(core: &Core, a: &Addr) {
    lock(&core.invocations).retain(|i| !matches!(&i.by, By::Trigger { res, .. } if res == a));
}

/// Planned invocations in the order they are presented.
pub fn sorted(core: &Core) -> Vec<Invocation> {
    let mut all = lock(&core.invocations).clone();
    all.sort_by(|a, b| a.order().cmp(&b.order()));
    all
}

/// Splits a reference such as `action.a.b[count.index]`.
fn aim(e: &Expr) -> Option<(ActionKey, Option<Expr>)> {
    match &e.k {
        Ek::Paren(x) | Ek::Wrap(x) => aim(x),
        Ek::Index(b, k) => match aim(b)? {
            (a, None) => Some((a, Some((**k).clone()))),
            _ => None,
        },
        Ek::Ref(root, steps) if &**root == "action" => match &steps[..] {
            [Step::Attr(t, _), Step::Attr(n, _)] => Some(((t.clone(), n.clone()), None)),
            [Step::Attr(t, _), Step::Attr(n, _), Step::Index(v, _)] => Some(((t.clone(), n.clone()), Some(Expr { k: Ek::Lit(v.clone()), r: e.r }))),
            _ => None,
        },
        _ => None,
    }
}

/// The actions a resource calls, without duplicates.
pub fn called(r: &Resource) -> Vec<ActionKey> {
    let mut out: Vec<ActionKey> = r.triggers.iter().flat_map(|t| &t.actions).filter_map(|e| Some(aim(e)?.0)).collect();
    out.sort();
    out.dedup();
    out
}

/// Every expression in the definition of an action.
pub fn visit(a: &Resource, f: &mut dyn FnMut(&Expr, &[Str])) {
    a.count.iter().chain(&a.for_each).for_each(|e| f(e, &[]));
    if let Some(c) = settings(a) {
        exprs(&c.body, &mut Vec::new(), &mut |e, b| f(e, b));
    }
}

/// The one nested block that holds what the provider gets.
fn settings(a: &Resource) -> Option<&crate::hcl::Block> {
    a.body.blocks.iter().find(|b| &*b.ty == "config")
}

fn uses_caller(a: &Resource) -> bool {
    let mut hit = false;
    visit(a, &mut |e, bound| e.refs(&mut |root, _, _| hit |= &**root == "caller" && !bound.contains(root)));
    hit
}

pub fn provider_of(core_cfg: &crate::config::Config, m: usize, k: &ActionKey) -> ProvRef {
    let a = &core_cfg.modules[m].actions[k];
    provider_ref(core_cfg, m, a.provider.clone().unwrap_or_else(|| (k.0.split('_').next().unwrap_or("").into(), None)))
}

fn config_name(core: &Core, m: usize, k: &ActionKey) -> String {
    let p = core.cfg.modules[m].path_str();
    format!("{p}{}action.{}.{}", if p.is_empty() { "" } else { "." }, k.0, k.1)
}

fn schema(core: &Core, m: usize, k: &ActionKey) -> Result<(Arc<Provider>, Arc<Block>), ()> {
    let prov = core.provider(&provider_of(&core.cfg, m, k))?;
    match prov.section(11, &k.0) {
        Some(s) => Ok((prov, s)),
        None => {
            let p = &prov.addr;
            core.report(Diag::error(format!("failed to read schema for {} in {p}: provider {p} does not have an action schema for {}", config_name(core, m, k), k.0), ""));
            Err(())
        }
    }
}

// ---- Validation ----

/// Whether every action exists and is one its provider knows.
pub fn ready(core: &Core) -> bool {
    let before = core.failed();
    for md in &core.cfg.modules {
        for r in md.resources.values() {
            for e in r.triggers.iter().flat_map(|t| &t.actions) {
                let Some((k, _)) = aim(e).filter(|(k, _)| !md.actions.contains_key(k)) else { continue };
                let full = |k: &ActionKey| format!("{}{}action.{}.{}", md.path_str(), if md.path.is_empty() { "" } else { "." }, k.0, k.1);
                let names: Vec<String> = md.actions.keys().map(full).collect();
                let hint = suggest(&full(&k), names.iter().map(|n| &**n));
                let mut d = Diag::error("action_trigger actions references non-existent action", format!("The lifecycle action_trigger actions list contains a reference to the action {} that does not exist in the configuration of this module.{hint}", go_quote(&full(&k)))).at(e.r);
                d.around = Some(r.range);
                core.report(d);
            }
        }
    }
    if core.failed() && !before {
        return false;
    }
    let mut good = true;
    for (m, md) in core.cfg.modules.iter().enumerate() {
        for k in md.actions.keys() {
            good &= schema(core, m, k).is_ok();
        }
    }
    good
}

/// Problems with the way an action is referred to.
fn check_key(a: &Resource, key: &Option<Value>, at: Range) -> Option<Diag> {
    let bad = |s: &str, d: String| Some(Diag::error(s, d).at(at));
    let text = |v: &Value| match v.as_str() {
        Some(s) => format!("[{}]", go_quote(s)),
        None => format!("[{}]", v.to_plain_json().compact()),
    };
    match key {
        Some(k) if !k.is_known() => {
            if a.count.is_some() || a.for_each.is_some() { None } else { bad("Invalid index", "Unexpanded action referenced with instance key *".into()) }
        }
        Some(k) => match (k.as_str(), a.count.is_some(), a.for_each.is_some()) {
            (Some(_), true, _) => bad("Invalid index", format!("Invalid string key {} for action with count", text(k))),
            (None, false, true) => bad("Invalid index", format!("Invalid key {} for action with for_each", k.to_plain_json().compact())),
            (Some(s), false, false) => bad("Invalid index", format!("Unexpanded action referenced with instance key %!d(addrs.StringKey={s})")),
            (None, false, false) => bad("Invalid index", format!("Unexpanded action referenced with instance key {}", k.to_plain_json().compact())),
            _ => None,
        },
        None if a.count.is_some() => bad("Missing index", "An action with count must be referenced via an integer key".into()),
        None if a.for_each.is_some() => bad("Missing index", "An action with for_each must be referenced via a string key".into()),
        None => None,
    }
}

/// A key as it may stand in an address: a whole number or a string.
fn index(core: &Core, e: &Expr, s: &crate::core::At) -> Result<Value, ()> {
    let v = core.eval(e, s)?.unmark_deep();
    if !v.is_known() || v.as_str().is_some() || v.as_num().is_some_and(|n| n.to_i64().is_some()) {
        return Ok(v);
    }
    core.report(Diag::error("Invalid index", "Either a whole number or a string is required.").at(e.r));
    Err(())
}

fn unknown_rep(r: &Resource) -> Rep {
    Rep {
        count: r.count.as_ref().map(|_| Value::unknown(Type::Num)),
        each: r.for_each.as_ref().map(|_| (Value::unknown(Type::Str), Value::unknown(Type::Dyn))),
    }
}

/// Checks all actions, from the point of view of each resource that calls
/// them, or on their own when none does. Needs `ready` to have succeeded.
pub fn check(core: &Core) {
    for (m, md) in core.cfg.modules.iter().enumerate() {
        if md.actions.is_empty() {
            continue;
        }
        let Ok(insts) = core.instances(m) else { continue };
        let Some((path, _)) = insts.first() else { continue };
        let mut used = std::collections::BTreeSet::new();
        'calls: for (k, r) in md.resources.iter().filter(|(_, r)| !r.triggers.is_empty()) {
            used.extend(called(r));
            let rep = unknown_rep(r);
            let scope = core.scope(m, path, &rep);
            for t in &r.triggers {
                check_condition(core, k, t);
                if let Some(c) = &t.cond {
                    if let Ok(v) = core.eval(c, &core.scope(m, path, &rep).with_self(Value::unknown(Type::Dyn))) {
                        if let Err(e) = v.convert(&Type::Bool) {
                            core.report(Diag::error("Incorrect value type", format!("Invalid expression value: {e}.")).at(c.r));
                        }
                    }
                }
                for e in &t.actions {
                    let Some((ak, i)) = aim(e) else { continue };
                    let a = &md.actions[&ak];
                    let Ok(i) = i.map(|i| index(core, &i, &scope)).transpose() else { continue };
                    if let Some(d) = check_key(a, &i, e.r) {
                        core.report(d);
                        continue 'calls;
                    }
                    // Works, but `caller` says the same without a cycle.
                    visit(a, &mut |x, bound| x.refs(&mut |root, steps, at| {
                        let own = matches!(steps.first(), Some(Step::Attr(n, _)) if *n == k.name);
                        if !k.data && own && *root == k.ty && !bound.contains(root) {
                            core.report(Diag::warning("Reference to triggering resource", "The triggering resource object can be accessed via the \"caller\" symbol to avoid unexpected graph cycles.").at(at));
                        }
                    }));
                }
            }
            let own = format!("{k}{}", if r.count.is_some() { "[0]" } else if r.for_each.is_some() { "[\"\"]" } else { "" });
            for ak in called(r) {
                check_one(core, m, path, &ak, Some(&own));
            }
        }
        for ak in md.actions.keys().filter(|k| !used.contains(*k)) {
            check_one(core, m, path, ak, None);
        }
    }
}

fn check_condition(core: &Core, k: &crate::config::ResKey, t: &Trigger) {
    let Some(c) = &t.cond else { return };
    let (mut this, mut full) = (false, None);
    c.refs(&mut |root, steps, r| {
        this |= &**root == "self";
        if *root == k.ty && matches!(steps.first(), Some(Step::Attr(n, _)) if *n == k.name) {
            full = Some(r);
        }
    });
    for e in &t.events {
        if *e == Event::BeforeCreate && this {
            core.report(Diag::error("Reference to self in before_create condition", "Computed attributes from self may not be known before the resource is created.").at(c.r));
            break;
        }
        if e.is_destroy() {
            core.report(Diag::error("Condition on destroy action", "Condition expression may not be used with a destroy action.").at(c.r));
        }
    }
    if let Some(r) = full {
        core.report(Diag::error("Self-referential block", format!("Configuration for {k} may not refer to itself.")).at(r));
    }
}

fn check_one(core: &Core, m: usize, path: &ModPath, k: &ActionKey, caller: Option<&str>) {
    let a = &core.cfg.modules[m].actions[k];
    let name = config_name(core, m, k);
    let who = caller.map_or(name.clone(), |c| format!("{name}, called from {c}"));
    for e in a.count.iter().chain(&a.for_each) {
        if core.expand(a.count.as_ref().filter(|c| c.r == e.r), a.for_each.as_ref().filter(|c| c.r == e.r), &core.scope(m, path, &Rep::default())).is_err() {
            return;
        }
    }
    let Ok((prov, s)) = schema(core, m, k) else { return };
    let rep = unknown_rep(a);
    let empty = Body::default();
    if settings(a).is_none() {
        let missing: Vec<_> = s.attrs.iter().filter(|(_, x)| x.required).collect();
        if !missing.is_empty() {
            for (n, _) in missing {
                core.report(Diag::error("Missing required argument", format!("The argument {} is required, but was not set.", go_quote(n))));
            }
            return;
        }
    }
    let (body, at) = settings(a).map_or((&empty, a.range), |c| (&c.body, c.header()));
    let Ok(v) = evaluate(core, m, path, body, at, &s, &rep, Some(Value::unknown(Type::Dyn)), &who) else { return };
    let d = prov.validate_action(&k.0, &s, &v.unmark_deep());
    core.report_provider(d, &who, Some((&empty, a.range)));
}


#[allow(clippy::too_many_arguments)]
fn evaluate(core: &Core, m: usize, path: &ModPath, body: &Body, at: Range, s: &Block, rep: &Rep, caller: Option<Value>, who: &str) -> Result<Value, ()> {
    let mut scope = core.scope(m, path, rep).of(who);
    if let Some(v) = caller {
        scope = scope.with_caller(v);
    }
    let v = decode(body, s, at, &scope, &Vec::new()).map_err(|d| d.into_iter().for_each(|d| core.report(d)))?;
    if crate::ephemeral::report_misplaced(core, &v, s, body, at, who) {
        return Err(());
    }
    Ok(s.mark_sensitive(&v))
}

/// The configuration of one action instance.
fn configured(core: &Core, m: usize, path: &ModPath, k: &ActionKey, s: &Block, rep: &Rep, caller: Option<Value>, by: Option<&str>) -> Result<Value, ()> {
    let a = &core.cfg.modules[m].actions[k];
    let Some(c) = settings(a) else { return Ok(Value::null(s.ty())) };
    let name = config_name(core, m, k);
    let who = by.map_or(name.clone(), |c| format!("{name}, called from {c}"));
    evaluate(core, m, path, &c.body, c.header(), s, rep, caller, &who)
}

// ---- Planning ----

/// Replaces values that must not be stored with nulls.
fn storable(v: &Value) -> Value {
    if v.marks & EPHEMERAL != 0 {
        return Value::null(v.ty.clone());
    }
    if v.deep_marks() & EPHEMERAL == 0 || !v.is_known() {
        return v.clone();
    }
    let new = match (v.entries(), &v.ty) {
        (Some(m), Type::Map(t)) => Value::map((**t).clone(), m.iter().map(|(k, x)| (k.clone(), storable(x))).collect()),
        (Some(m), _) => Value::object(m.iter().map(|(k, x)| (k.clone(), storable(x))).collect()),
        (_, Type::List(t)) => Value::list((**t).clone(), v.seq().iter().map(storable).collect()),
        (_, Type::Set(t)) => Value::set((**t).clone(), v.seq().iter().map(storable).collect()),
        _ => Value::tuple(v.seq().iter().map(storable).collect()),
    };
    new.marked(v.marks)
}

/// One instance of an action that a trigger points at.
struct Aimed {
    act: Act,
    k: ActionKey,
    rep: Rep,
    /// Which instances the action has is still unknown.
    open: bool,
}

fn resolve(core: &Core, m: usize, path: &ModPath, e: &Expr, rep: &Rep) -> Result<Aimed, ()> {
    let (k, i) = aim(e).ok_or(())?;
    let a = core.cfg.modules[m].actions.get(&k).ok_or(())?;
    let i = i.map(|i| index(core, &i, &core.scope(m, path, rep))).transpose()?;
    if let Some(d) = check_key(a, &i, e.r) {
        core.report(d);
        return Err(());
    }
    let key = match i {
        None => Key::None,
        Some(v) => match (v.as_str(), v.as_num().and_then(|n| n.to_i64())) {
            (Some(s), _) => Key::Str(s.into()),
            (_, Some(n)) => Key::Int(n),
            _ => {
                core.report(Diag::error("Invalid index", "The key of an action must be known while planning.").at(e.r));
                return Err(());
            }
        },
    };
    let all = core.expand(a.count.as_ref(), a.for_each.as_ref(), &core.scope(m, path, &Rep::default()))?;
    let act = Act { module: path.clone(), ty: k.0.clone(), name: k.1.clone(), key };
    if all.iter().any(|(x, _)| matches!(x, Key::Str(s) if &**s == crate::state::UNKNOWN_KEY)) {
        return Ok(Aimed { act, k, rep: Rep::default(), open: true });
    }
    match all.into_iter().find(|(x, _)| *x == act.key) {
        Some((_, rep)) => Ok(Aimed { act, k, rep, open: false }),
        None => {
            core.report(Diag::error("Reference to non-existent action instance", format!("The address {act} does not identify an instance of {}", config_name(core, m, &k))).at(e.r));
            Err(())
        }
    }
}

fn own_name(a: &Addr) -> String {
    Addr { module: Vec::new(), ..a.clone() }.to_string()
}

/// A condition's result; `None` while it cannot be known.
fn holds(core: &Core, m: usize, path: &ModPath, rep: &Rep, c: &Expr, this: &Value) -> Result<Option<bool>, ()> {
    let v = core.eval(c, &core.scope(m, path, rep).with_self(this.clone()))?.unmark_deep();
    let bad = |d: &str| {
        core.report(Diag::error("Incorrect value type", format!("Invalid expression value: {d}.")).at(c.r));
        Err(())
    };
    match v.convert(&Type::Bool) {
        Err(e) => bad(&e),
        Ok(v) if !v.is_known() => Ok(None),
        Ok(v) => Ok(Some(v.as_bool().unwrap_or(false))),
    }
}

/// What planning the triggers of one resource instance needs to know.
pub struct Site<'a> {
    pub core: &'a Core,
    pub m: usize,
    pub addr: &'a Addr,
    pub res: &'a Resource,
    pub rep: &'a Rep,
}

/// Plans the actions a change triggers.
pub fn plan(at: &Site, change: Change, before: &Value, after: &Value) -> Result<(), ()> {
    let Site { core, m, addr, res, rep } = *at;
    // Actions wait along with the change that triggers them.
    let waits = || {
        let all = lock(&core.changes);
        all.get(&(addr.clone(), None)).is_some_and(|c| core.delays(c, &all).is_some())
    };
    if !res.triggers.is_empty() && waits() {
        return Ok(());
    }
    let mut found = Vec::new();
    let mut good = true;
    for (block, t) in res.triggers.iter().enumerate() {
        let events: Vec<Event> = t.events.iter().copied().filter(|e| e.fits(change)).collect();
        if events.is_empty() {
            continue;
        }
        if let Some(c) = &t.cond {
            match holds(core, m, &addr.module, rep, c, after) {
                Ok(Some(false)) => continue,
                Ok(_) => {}
                Err(()) => {
                    good = false;
                    continue;
                }
            }
        }
        for event in events {
            for (n, e) in t.actions.iter().enumerate() {
                let caller = if event.is_destroy() { before } else { after };
                match plan_one(at, e, event, caller) {
                    Ok(None) => {
                        lock(&core.held).insert(addr.clone());
                        return if good { Ok(()) } else { Err(()) };
                    }
                    Ok(Some((act, provider, schema, config))) => {
                        let by = By::Trigger { res: addr.clone(), block, index: n, event, on_failure: t.on_failure };
                        found.push(Invocation { act, provider, schema, config, by });
                    }
                    Err(()) => good = false,
                }
            }
        }
    }
    if !good {
        return Err(());
    }
    lock(&core.invocations).extend(found);
    Ok(())
}

fn plan_one(at: &Site, e: &Expr, event: Event, caller: &Value) -> Result<Option<(Act, String, Arc<Block>, Value)>, ()> {
    let Site { core, m, addr, rep, .. } = *at;
    let x = resolve(core, m, &addr.module, e, rep)?;
    if x.open {
        return Ok(None);
    }
    let range = core.cfg.modules[m].actions[&x.k].range;
    let (prov, s) = schema(core, m, &x.k)?;
    let v = configured(core, m, &addr.module, &x.k, &s, &x.rep, Some(caller.clone()), Some(&own_name(addr)))?;
    if event.is_destroy() {
        if !v.wholly_known() {
            core.report(Diag::error("Unknown action config", "Action configuration must be known to plan a destroy action.").at(range));
            return Err(());
        }
        if v.deep_marks() & EPHEMERAL != 0 {
            core.report(Diag::error("Action config contains ephemeral values", "A destroy action configuration must be fully planned, and cannot contain ephemeral values.").at(range));
            return Err(());
        }
    }
    let (d, deferred) = prov.plan_action(&x.k.0, &s, &v.unmark_deep());
    let who = format!("{addr}, called from {}", config_name(core, m, &x.k));
    let bad = core.report_provider(d, &who, Some((&Body::default(), range)));
    if deferred && core.partial {
        return if bad { Err(()) } else { Ok(None) };
    }
    if deferred {
        core.report(Diag::error("Provider deferred changes when Terraform did not allow deferrals", format!("The provider signaled a deferred action for {}, but in this context deferrals are disabled. This is a bug in the provider, please file an issue with the provider developers.", go_quote(&Act { module: Vec::new(), ..x.act.clone() }.to_string()))));
        return Err(());
    }
    if bad {
        return Err(());
    }
    Ok(Some((x.act, provider_of(&core.cfg, m, &x.k).state_string(&core.cfg), s, storable(&v))))
}

/// An action that waits along with the change that triggers it.
pub struct Waiting {
    pub act: Act,
    pub provider: String,
    pub block: usize,
    pub index: usize,
    pub on_failure: OnFailure,
}

/// The actions a waiting change would trigger.
pub fn waiting(core: &Core, a: &Addr) -> Vec<Waiting> {
    let Some(m) = core.module_of(&a.module) else { return Vec::new() };
    let Some(res) = core.cfg_of(a).filter(|_| !a.is_open()) else { return Vec::new() };
    res.triggers.iter().enumerate().flat_map(|(block, t)| {
        t.actions.iter().enumerate().filter_map(move |(index, e)| {
            let k = aim(e)?.0;
            let provider = provider_of(&core.cfg, m, &k).state_string(&core.cfg);
            Some(Waiting { act: Act { module: a.module.clone(), ty: k.0, name: k.1, key: Key::None }, provider, block, index, on_failure: t.on_failure })
        })
    }).collect()
}

/// Reads the address given to `-invoke`.
pub fn parse_target(s: &str) -> Result<Target, String> {
    let (module, rest) = match (s.strip_prefix("action."), s.find(".action.")) {
        (Some(r), _) => ("", r),
        (None, Some(i)) if s.starts_with("module.") => (&s[..i + 1], &s[i + 8..]),
        _ if s == "action" => return Err("Action specification must include an action type and name.".into()),
        _ => return Err("Action specification must start with `action`.".into()),
    };
    if !rest.contains('.') {
        return Err("Action specification must include an action type and name.".into());
    }
    let bad = || "Unexpected extra operators after address.".to_string();
    if rest.split('[').next().is_some_and(|p| p.matches('.').count() > 1) {
        return Err("Action instance key must be given in square brackets.".into());
    }
    let t = Target::parse(&format!("{module}{rest}")).map_err(|_| bad())?;
    match &t.res {
        Some((r, _)) if !r.data => Ok(t),
        _ => Err(bad()),
    }
}

/// Writes such an address back.
pub fn target_text(t: &Target) -> String {
    let m = mod_str(&t.module);
    let (r, k) = t.res.as_ref().map_or((String::new(), Key::None), |(r, k)| (r.to_string(), k.clone().unwrap_or(Key::None)));
    format!("{m}{}action.{r}{k}", if m.is_empty() { "" } else { "." })
}

/// The modules and names an `-invoke` address may stand for.
fn invoked(core: &Core, t: &Target) -> Vec<(usize, ActionKey)> {
    let Some((r, _)) = &t.res else { return Vec::new() };
    let k = (r.ty.clone(), r.name.clone());
    core.cfg.modules.iter().enumerate().filter(|(_, md)| md.path.iter().eq(t.module.iter().map(|(n, _)| n)) && md.actions.contains_key(&k)).map(|(m, _)| (m, k.clone())).collect()
}

/// Resources that call an action which looks at its caller.
fn callers(core: &Core, m: usize, k: &ActionKey) -> Vec<crate::config::ResKey> {
    let md = &core.cfg.modules[m];
    if !uses_caller(&md.actions[k]) {
        return Vec::new();
    }
    md.resources.iter().filter(|(_, r)| called(r).contains(k)).map(|(k, _)| k.clone()).collect()
}

/// Resources that have to be looked at before `-invoke` can run.
pub fn needed(core: &Core, t: &Target) -> Vec<usize> {
    let mut out = Vec::new();
    for (m, k) in invoked(core, t) {
        let own = core.graph.actions.get(&(m, k.clone())).cloned().unwrap_or_default();
        let by = callers(core, m, &k).into_iter().filter_map(|r| core.graph.index.get(&(m, r)).copied());
        for i in own.into_iter().chain(by) {
            out.push(i);
            out.extend(&core.graph.all[i]);
        }
    }
    out.sort();
    out.dedup();
    out
}

/// Whether the address given to `-invoke` stands for anything.
pub fn exists(core: &Core, t: &Target) -> Result<(), Diags> {
    if invoked(core, t).is_empty() {
        return Err(Diag::error(format!("invoke target {} not found", target_text(t)), "").into());
    }
    Ok(())
}

/// Plans what `-invoke` asked for, using objects as they are.
pub fn plan_invoke(core: &Core, t: &Target) {
    let mut any = false;
    for (m, k) in invoked(core, t) {
        let Ok(insts) = core.instances(m) else { return };
        let by = callers(core, m, &k);
        for (path, _) in insts.iter() {
            let here = Target { res: None, ..t.clone() };
            if !here.module.is_empty() && !here.covers(&Addr { module: path.clone(), res: crate::config::ResKey { data: false, ty: "".into(), name: "".into() }, key: Key::None }) {
                continue;
            }
            any = true;
            if by.is_empty() {
                let _ = invoke_from(core, t, m, path, &k, None);
                continue;
            }
            for r in &by {
                let live: Vec<Addr> = lock(&core.state).resources.iter().filter(|(a, i)| a.module == *path && a.res == *r && i.current.is_some()).map(|(a, _)| a.clone()).collect();
                if live.is_empty() {
                    let p = core.cfg.modules[m].path_str();
                    core.report(Diag::error("Partially applied configuration", format!("Caller {p}{}{r} not found for action {}. The resource instance calling the action has not yet been created. Please run a complete plan/apply cycle to ensure the state matches the configuration before using the -invoke argument.", if p.is_empty() { "" } else { "." }, target_text(t))));
                }
                for a in live {
                    if core.opts.targets.is_empty() || core.opts.targets.iter().any(|t| t.covers(&a)) {
                        let _ = invoke_from(core, t, m, path, &k, Some(a));
                    }
                }
            }
        }
    }
    if !any {
        core.report(Diag::error(format!("invoke target {} not found", target_text(t)), ""));
    }
}

fn invoke_from(core: &Core, t: &Target, m: usize, path: &ModPath, k: &ActionKey, caller: Option<Addr>) -> Result<(), ()> {
    let a = &core.cfg.modules[m].actions[k];
    let want = t.res.as_ref().and_then(|(_, k)| k.clone());
    let all = core.expand(a.count.as_ref(), a.for_each.as_ref(), &core.scope(m, path, &Rep::default()))?;
    let all: Vec<_> = all.into_iter().filter(|(k, _)| want.as_ref().is_none_or(|w| w == k)).collect();
    let act = |key: Key| Act { module: path.clone(), ty: k.0.clone(), name: k.1.clone(), key };
    if let (Some(w), true) = (want, all.is_empty()) {
        core.report(Diag::error(format!("invoked target {} not found", act(w)), ""));
        return Err(());
    }
    let (prov, s) = schema(core, m, k)?;
    let this = caller.as_ref().map(|c| core.value_of(c));
    let from = caller.as_ref().map(own_name);
    let ready = all.into_iter().map(|(key, rep)| Ok((act(key), configured(core, m, path, k, &s, &rep, this.clone(), from.as_deref())?))).collect::<Result<Vec<_>, ()>>()?;
    for (act, v) in ready {
        if !v.wholly_known() {
            core.report(Diag::error("Partially applied configuration", format!("The action {act} contains unknown values while planning. This means it is referencing resources that have not yet been created, please run a complete plan/apply cycle to ensure the state matches the configuration before using the -invoke argument.")).at(a.range));
            continue;
        }
        let (d, deferred) = prov.plan_action(&k.0, &s, &v.unmark_deep());
        let place = settings(a).map_or((Body::default(), a.range), |c| (c.body.clone(), c.header()));
        let bad = core.report_provider(d, &Act { key: Key::None, ..act.clone() }.to_string(), Some((&place.0, place.1)));
        if deferred {
            core.report(Diag::error("Provider deferred an action", format!("The provider for {act} ordered the action deferred. This likely means you are executing the action against a configuration that hasn't been completely applied.")).at(a.range));
            continue;
        }
        if !bad {
            let provider = provider_of(&core.cfg, m, k).state_string(&core.cfg);
            lock(&core.invocations).push(Invocation { act, provider, schema: s.clone(), config: storable(&v), by: By::Cli(caller.clone()) });
        }
    }
    Ok(())
}

// ---- Applying ----

/// Runs the actions planned for one stage of a change. An error carries
/// whether the object has to be replaced next time.
pub fn fire(c: &Ctx, events: &[Event], value: &Value, counts: &Counts) -> Result<(), bool> {
    let core = c.core;
    let all: Vec<Invocation> = lock(&core.invocations).iter().filter(|i| matches!(&i.by, By::Trigger { res, event, .. } if *res == c.addr && events.contains(event))).cloned().collect();
    for i in all {
        let By::Trigger { block, index, event, on_failure, .. } = &i.by else { continue };
        let taint = *on_failure == OnFailure::Taint && *event == Event::AfterCreate;
        let Some(t) = c.res.triggers.get(*block) else { return Err(taint) };
        if let Some(e) = &t.cond {
            match holds(core, c.m, &c.addr.module, c.rep, e, value) {
                Ok(Some(true)) => {}
                Ok(Some(false)) => continue,
                Ok(None) => {
                    core.report(Diag::error("Unknown condition when invoking action before apply", "The action trigger condition must be known before it can be invoked.").at(e.r));
                    return Err(taint);
                }
                Err(()) => return Err(taint),
            }
        }
        let soft = *on_failure == OnFailure::Continue;
        let r = crate::core::leniently(soft, || {
            let x = resolve(core, c.m, &c.addr.module, t.actions.get(*index).ok_or(())?, c.rep)?;
            let v = configured(core, c.m, &c.addr.module, &x.k, &i.schema, &x.rep, Some(value.clone()), Some(&own_name(&c.addr)))?;
            run(core, &i, &v, counts)
        });
        if r.is_err() && !soft {
            return Err(taint);
        }
    }
    Ok(())
}

/// Runs the actions around destroying an object, whose configuration was
/// settled while planning.
pub fn fire_destroy(core: &Core, a: &Addr, stage: Event, counts: &Counts) -> Result<(), ()> {
    let all: Vec<Invocation> = lock(&core.invocations).iter().filter(|i| matches!(&i.by, By::Trigger { res, event, .. } if res == a && *event == stage)).cloned().collect();
    for i in all {
        let By::Trigger { on_failure, .. } = &i.by else { continue };
        // Nothing may get in the way of destroying everything.
        let soft = core.opts.destroy || *on_failure == OnFailure::Continue;
        if crate::core::leniently(soft, || run(core, &i, &i.config, counts)).is_err() && !soft {
            return Err(());
        }
    }
    Ok(())
}

/// Runs what `-invoke` planned.
pub fn invoke_all(core: &Core, counts: &Counts) {
    for i in sorted(core).iter().filter(|i| matches!(i.by, By::Cli(_))) {
        if crate::core::STOP.load(Ordering::Relaxed) {
            return;
        }
        let _ = run(core, i, &i.config, counts);
    }
}

fn run(core: &Core, i: &Invocation, config: &Value, counts: &Counts) -> Result<(), ()> {
    let failure = |d: Diag| {
        core.report(d);
        Err(())
    };
    let k = (i.act.ty.clone(), i.act.name.clone());
    let at = core.module_of(&i.act.module).and_then(|m| core.cfg.modules[m].actions.get(&k)).map(|a| a.range);
    let Some(at) = at else {
        return failure(Diag::error(format!("Invoke {} missing action config", i.act), format!("The action config was not found for invocation {}", i.act)));
    };
    let r = ProvRef::from_state(&core.cfg, &i.provider).ok_or(())?;
    let prov = core.provider(&r)?;
    if !config.wholly_known() {
        return failure(Diag::error("Action configuration unknown during apply", format!("The action {} was not fully known during apply. This may be caused by using the caller object in conjunction with a before event.", i.act)).at(at));
    }
    let who = match &i.by {
        By::Trigger { res, .. } | By::Cli(Some(res)) => format!("{}, called from {}", i.act, own_name(res)),
        By::Cli(None) => i.act.to_string(),
    };
    announce(core, i, Stage::Start);
    let (d, done) = prov.invoke_action(&i.act.ty, &i.schema, &config.unmark_deep(), &mut |m| announce(core, i, Stage::Progress(m)));
    let bad = errors(&d);
    let text = summary_of(&d);
    for x in d {
        core.report(x.diag.at(crate::decode::brace(at)).on(&who));
    }
    if !done && !bad {
        return failure(Diag::error("Provider return invalid response", "Provider response did not include any events").at(at));
    }
    counts.invoked.fetch_add(1, Ordering::Relaxed);
    if bad {
        counts.failed.fetch_add(1, Ordering::Relaxed);
        announce(core, i, Stage::Failed(&text));
        return Err(());
    }
    announce(core, i, Stage::Done);
    Ok(())
}

fn summary_of(d: &[PDiag]) -> String {
    let one = |d: &PDiag| if d.diag.detail.is_empty() { d.diag.summary.clone() } else { format!("{}: {}", d.diag.summary, d.diag.detail) };
    match d {
        [] => "no errors".into(),
        [d] => one(d),
        _ => format!("{} problems:\n{}", d.len(), d.iter().map(|d| format!("\n- {}", one(d))).collect::<String>()),
    }
}

#[derive(Clone, Copy)]
pub enum Stage<'a> {
    Start,
    Progress(&'a str),
    Done,
    Failed(&'a str),
}

fn announce(core: &Core, i: &Invocation, s: Stage) {
    if let Some(l) = &core.listener {
        l(crate::core::Seen::Action(i, s));
    }
    if crate::ui::json() {
        return report_json(i, s);
    }
    if core.quiet {
        return;
    }
    // Names may contain bracketed text, so only the frame is colored.
    let on = core.opts.color;
    let c = |s: &'static str| if on { s } else { "" };
    let (b, z, t) = (c("\x1b[0m\x1b[1m"), c("\x1b[0m"), i.title());
    core.say_raw(&match s {
        Stage::Start => format!("{b}Action started: {t}{z}"),
        Stage::Progress(m) => format!("{b}Action {t}:{z} {m}{z}"),
        Stage::Done => format!("{b}{}Action complete: {t}{z}", c("\x1b[32m")),
        Stage::Failed(e) => format!("{b}{}Action failed: {t} - {e}{z}", c("\x1b[31m")),
    });
}

fn act_json(a: &Act) -> Json {
    let own = Act { module: Vec::new(), ..a.clone() };
    let key = match &a.key {
        Key::None => Json::Null,
        Key::Int(i) => Json::int(*i),
        Key::Str(s) => Json::str(&**s),
    };
    obj(vec![
        ("addr", Json::str(a.to_string())), ("module", Json::str(mod_str(&a.module))), ("action", Json::str(own.to_string())),
        ("implied_provider", Json::str(a.ty.split('_').next().unwrap_or(""))), ("action_type", Json::str(&*a.ty)), ("action_name", Json::str(&*a.name)), ("action_key", key),
    ])
}

fn report_json(i: &Invocation, s: Stage) {
    let (block, extra) = match &i.by {
        By::Trigger { res, block, index, event, on_failure } => (Some((res, block)), ("lifecycle", obj(vec![
            ("resource", crate::ui::resource(res)), ("trigger_index", Json::int(*block as i64)), ("actions_index", Json::int(*index as i64)),
            ("trigger_event", Json::str(event.name())), ("on_failure", Json::str(failure_name(*on_failure))),
        ]))),
        By::Cli(_) => (None, ("invoke", obj(Vec::new()))),
    };
    let lead = block.map_or(String::new(), |(r, b)| match s {
        Stage::Start => format!("{r}.trigger[{b}]: "),
        _ => format!("{r} ({b}): "),
    });
    let a = &i.act;
    let mut hook = vec![("action", act_json(a))];
    let (ty, text) = match s {
        Stage::Start => ("action_start", format!("Action started: {a}")),
        Stage::Progress(m) => {
            hook.push(("message", Json::str(m)));
            ("action_progress", format!("{a} - {m}"))
        }
        Stage::Done => ("action_complete", format!("Action complete: {a}")),
        Stage::Failed(e) => {
            hook.push(("error", Json::str(e)));
            ("action_errored", format!("Action errored: {a} - {e}"))
        }
    };
    hook.push(extra);
    emit("info", &(lead + &text), ty, vec![("hook", obj(hook))]);
}

// ---- Presentation ----

/// Announces planned invocations to machines.
pub fn announce_plan(core: &Core) -> usize {
    let all = sorted(core);
    for i in &all {
        let how = match &i.by {
            By::Trigger { res, block, index, event, on_failure } => ("lifecycle_trigger", obj(vec![
                ("triggering_resource", crate::ui::resource(res)), ("triggering_event", Json::str(event.name())), ("action_trigger_block_index", Json::int(*block as i64)),
                ("actions_list_index", Json::int(*index as i64)), ("on_failure", Json::str(failure_name(*on_failure))),
            ])),
            By::Cli(_) => ("action_trigger", obj(Vec::new())),
        };
        emit("info", &format!("planned action invocation: {}", i.act), "planned_action_invocation", vec![("invocation", obj(vec![("action_addr", act_json(&i.act)), how]))]);
    }
    all.len()
}

/// Planned invocations the way `show -json` lists them.
pub fn plan_json(core: &Core, known: &dyn Fn(&Value) -> Json, secret: &dyn Fn(&Value) -> Json, unknown: &dyn Fn(&Value) -> Json) -> Vec<Json> {
    sorted(core).iter().map(|i| {
        let provider = ProvRef::from_state(&core.cfg, &i.provider).map_or(String::new(), |p| p.addr.to_string());
        let mut o = vec![("address", Json::str(i.act.to_string())), ("type", Json::str(&*i.act.ty)), ("name", Json::str(&*i.act.name))];
        if !i.config.is_null() {
            o.extend([("config_values", known(&i.config)), ("config_sensitive", secret(&i.config)), ("config_unknown", unknown(&i.config))]);
        }
        o.push(("provider_name", Json::str(provider)));
        o.push(match &i.by {
            By::Trigger { res, block, index, event, on_failure } => ("lifecycle_action_trigger", obj(vec![
                ("triggering_resource_address", Json::str(res.to_string())), ("action_trigger_event", Json::str(event.name())), ("action_trigger_block_index", Json::int(*block as i64)),
                ("actions_list_index", Json::int(*index as i64)), ("on_failure", Json::str(failure_name(*on_failure))),
            ])),
            By::Cli(c) => ("invoke_action_trigger", obj(c.iter().map(|c| ("calling_resource_address", Json::str(c.to_string()))).collect())),
        });
        obj(o)
    }).collect()
}

/// One invocation inside a plan meant for people.
pub fn render(i: &Invocation, color: bool) -> String {
    let mut o = format!("    # {}\n    action {} {} {{\n", i.act, go_quote(&i.act.ty), go_quote(&i.act.name));
    if i.config.entries().is_some_and(|m| !m.is_empty()) {
        let opts = crate::render::Opts { color, show_unchanged: true, hide_symbols: true, ..Default::default() };
        o += &format!("        config {}\n", crate::render::resource(&i.schema, &i.config, &i.config, &[]).render(2, opts));
    }
    o + "    }\n"
}

// ---- Provider calls ----

impl Provider {
    fn validate_action(&self, ty: &str, s: &Block, config: &Value) -> Vec<PDiag> {
        self.check("ValidateActionConfig", Msg::new().str(1, ty).value(2, config, &s.ty()), 1)
    }

    /// Asks whether an action could run; also says if it was put off.
    fn plan_action(&self, ty: &str, s: &Block, config: &Value) -> (Vec<PDiag>, bool) {
        if self.is_mocked() {
            return (Vec::new(), false);
        }
        match self.call("PlanAction", &Msg::new().str(1, ty).value(2, config, &s.ty()).0) {
            Ok(r) => (diags(&r, 1), field(&r, 2).is_some()),
            Err(m) => (crate::provider::failed(m), false),
        }
    }

    /// Runs an action and passes on its messages. The flag tells whether the
    /// provider said that it had finished.
    fn invoke_action(&self, ty: &str, s: &Block, config: &Value, say: &mut dyn FnMut(&str)) -> (Vec<PDiag>, bool) {
        if self.is_mocked() {
            return (Vec::new(), true);
        }
        let (mut out, mut done) = (Vec::new(), false);
        let end = self.stream("InvokeAction", &Msg::new().str(1, ty).value(2, config, &s.ty()).0, &mut |e| {
            if let Some(p) = field(e, 1) {
                say(field(p.bytes(), 1).map_or("", |m| m.str()));
            }
            if let Some(c) = field(e, 2) {
                out.extend(diags(c.bytes(), 1));
                done = true;
            }
            !done
        });
        if let (Err(m), false) = (end, done) {
            out.extend(crate::provider::failed(m));
        }
        (out, done)
    }
}
