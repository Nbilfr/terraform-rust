//! Carries out planned changes.

use crate::actions;
use crate::core::{go_duration, id_of, id_or_name, lock, Change, Core, Phase, Reason, Rep, STOP};
use crate::decode::decode;
use crate::diag::Diag;
use crate::eval;
use crate::graph::{order, walk, ProvRef, Walk};
use crate::plan::{creates_first, dep_names, read_data, store, Ctx, Part};
use crate::render::{Action, PStep, Path as VPath};
use crate::state::{Addr, Key};
use crate::ui::{self, Hook};
use crate::value::{go_quote, Type, Value, EPHEMERAL, SENSITIVE};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::Read;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Mutex;

/// Somewhere to put state snapshots while an apply is under way.
pub trait Persist: Sync {
    /// `done` counts the operations finished since the last snapshot.
    fn save(&self, s: &crate::state::State, done: i64) -> Result<(), String>;
}

#[derive(Default)]
pub struct Counts {
    pub added: AtomicUsize,
    pub changed: AtomicUsize,
    pub removed: AtomicUsize,
    pub imported: AtomicUsize,
    /// Actions run, including those that failed.
    pub invoked: AtomicUsize,
    pub failed: AtomicUsize,
}

enum Op {
    Create(usize),
    Destroy(Addr, Option<String>),
}

struct Applier<'a> {
    core: &'a Core,
    ops: Vec<Op>,
    changes: BTreeMap<(Addr, Option<String>), Change>,
    /// Keys given to objects set aside by create-before-destroy.
    deposed: Mutex<HashMap<Addr, String>>,
    counts: &'a Counts,
    persist: &'a dyn Persist,
    dirty: AtomicBool,
    /// Operations that changed the state and have not been saved yet.
    done: std::sync::atomic::AtomicI64,
    saving: Mutex<()>,
}

/// Applies every planned change. Problems are reported to the core.
pub fn run(core: &Core, persist: &dyn Persist, counts: &Counts) {
    // What the plan already knows about outputs, read before values are dropped.
    // Planning has said all there is to say about them.
    let said = lock(&core.diags).len();
    let settled = if core.opts.destroy || !core.opts.targets.is_empty() { Vec::new() } else { crate::plan::outputs(core) };
    lock(&core.diags).truncate(said);
    core.enter(Phase::Apply);
    crate::policy::modules(&core.cfg);
    let changes = lock(&core.changes).clone();
    // What stays as it is gets judged all the same.
    for ((a, d), c) in &changes {
        if d.is_none() && c.action == Action::NoOp {
            crate::policy::record(a, &c.provider, crate::policy::Operation::NoOp, Some(&c.after), Some(&c.before));
        }
    }
    let mut ops: Vec<Op> = Vec::new();
    if !core.opts.destroy {
        ops.extend((0..core.graph.res.len()).map(Op::Create));
    }
    for ((a, d), c) in &changes {
        if c.action.is_replace() || matches!(c.action, Action::Delete | Action::Forget) {
            ops.push(Op::Destroy(a.clone(), d.clone()));
        }
    }
    let deps = ordering(core, &ops, &changes);
    let w = Applier { core, ops, changes, deposed: Mutex::default(), counts, persist, dirty: AtomicBool::new(false), done: Default::default(), saving: Mutex::new(()) };
    counts.imported.fetch_add(w.changes.values().filter(|c| c.import.is_some()).count(), Ordering::Relaxed);
    // Outputs the plan knows in full are in the state from the start.
    for o in settled {
        if let Some(v) = o.after.filter(|v| !v.is_null() && v.wholly_known()) {
            if core.cfg.modules[0].outputs.get(&o.name).is_some_and(|c| !c.ephemeral) {
                lock(&core.state).outputs.insert(o.name, v);
            }
        }
    }
    w.persist();
    walk(&deps, core.opts.parallelism, &w);
    if !core.opts.targets.is_empty() && core.opts.invoke.is_none() {
        core.report(Diag::warning("Applied changes may be incomplete", "The plan was created with the -target option in effect, so some changes requested in the configuration may have been ignored and the output values may not be fully updated. Run the following command to verify that no other changes are pending:\n    terraform plan\n\nNote that the -target option is not suitable for routine use, and is provided only for exceptional situations such as recovering from errors or mistakes, or when Terraform specifically suggests to use it as part of an error message."));
    }
    if core.opts.invoke.is_some() && !core.failed() {
        crate::actions::invoke_all(core, counts);
    }
    w.persist();
    if core.failed() || STOP.load(Ordering::Relaxed) {
        core.close_ephemerals();
        return;
    }
    let mut outs = BTreeMap::new();
    if !core.opts.destroy {
        for m in 0..core.cfg.modules.len() {
            for (path, _) in core.instances(m).unwrap_or_default().iter() {
                core.every_local(m, path);
            }
        }
        for (name, _) in core.cfg.modules[0].outputs.iter().filter(|(_, o)| !o.ephemeral) {
            if let Ok(v) = core.output(0, &Vec::new(), name) {
                if !v.is_null() {
                    outs.insert(name.clone(), v);
                }
            }
        }
    }
    if core.opts.invoke.is_none() && (core.opts.targets.is_empty() || !core.opts.destroy) {
        lock(&core.state).outputs = outs;
    }
    // Data sources describe the world for one run; none outlive their users.
    if core.opts.destroy && core.opts.targets.is_empty() && core.opts.excludes.is_empty() {
        lock(&core.state).resources.retain(|a, _| !a.res.data);
    }
}

/// Decides what has to wait for what.
fn ordering(core: &Core, ops: &[Op], changes: &BTreeMap<(Addr, Option<String>), Change>) -> Vec<Vec<usize>> {
    let g = &core.graph;
    let creators = if core.opts.destroy { 0 } else { g.res.len() };
    let mut deps: Vec<Vec<usize>> = (0..ops.len()).map(|i| if i < creators { g.direct[i].clone() } else { Vec::new() }).collect();
    let st = lock(&core.state);
    let stored = |a: &Addr, d: &Option<String>| -> Vec<String> {
        let i = st.resources.get(a);
        let o = i.and_then(|i| match d { None => i.current.as_ref(), Some(k) => i.deposed.get(k) });
        o.map(|o| o.deps.clone()).unwrap_or_default()
    };
    let config_name = |i: usize| {
        let (m, k) = &g.res[i];
        let p = core.cfg.modules[*m].path_str();
        if p.is_empty() { k.to_string() } else { format!("{p}.{k}") }
    };
    let by_name: HashMap<String, usize> = (0..creators).map(|i| (config_name(i), i)).collect();
    let busy: HashSet<usize> = changes.values().filter(|c| !matches!(c.action, Action::NoOp | Action::Delete | Action::Forget)).filter_map(|c| by_name.get(&c.addr.config_str()).copied()).collect();
    let mut users = vec![Vec::new(); g.res.len()];
    for (i, d) in g.all.iter().enumerate() {
        d.iter().for_each(|d| users[*d].push(i));
    }
    let destroys: Vec<(usize, &Addr, &Option<String>, bool)> = ops.iter().enumerate().filter_map(|(n, o)| match o {
        Op::Destroy(a, d) => Some((n, a, d, changes[&(a.clone(), d.clone())].action.creates_first())),
        Op::Create(_) => None,
    }).collect();
    let mut by_res: HashMap<String, Vec<(usize, bool)>> = HashMap::new();
    for (n, a, _, cbd) in &destroys {
        by_res.entry(a.config_str()).or_default().push((*n, *cbd));
    }
    let mut extra: Vec<(usize, usize)> = Vec::new();
    for (n, a, d, cbd) in &destroys {
        let own = by_name.get(&a.config_str()).copied();
        if *cbd {
            if let Some(i) = own {
                extra.push((*n, i));
                extra.extend(users[i].iter().filter(|u| busy.contains(u)).map(|u| (*n, *u)));
            }
        } else if let (Some(i), true) = (own, d.is_none()) {
            extra.push((i, *n));
        }
        for dep in stored(a, d) {
            for (other, _) in by_res.get(&dep).into_iter().flatten().filter(|(o, _)| o != n) {
                extra.push((*other, *n));
            }
            if let (Some(c), false, true) = (by_name.get(&dep), *cbd, d.is_none()) {
                if busy.contains(c) {
                    extra.push((*c, *n));
                }
            }
        }
    }
    for i in &busy {
        let (m, k) = &g.res[*i];
        let path = &core.cfg.modules[*m].path;
        let names: HashSet<String> = st.resources.iter().filter(|(a, _)| a.res == *k && a.module.iter().map(|(n, _)| n).eq(path)).flat_map(|(_, i)| i.current.iter().flat_map(|o| o.deps.clone())).collect();
        for d in names {
            extra.extend(by_res.get(&d).into_iter().flatten().filter(|(_, cbd)| !cbd).map(|(n, _)| (*i, *n)));
        }
    }
    extra.sort();
    extra.dedup();
    let mut full = deps.clone();
    extra.iter().for_each(|(a, b)| full[*a].push(*b));
    if order(&full).is_some() {
        return full;
    }
    // Stored dependencies can contradict the current configuration, which
    // then takes precedence.
    for (a, b) in extra {
        deps[a].push(b);
        if order(&deps).is_none() {
            deps[a].pop();
        }
    }
    deps
}

/// Describes where a result breaks the promises made while planning.
pub fn mismatch(want: &Value, got: &Value, path: &mut VPath) -> Option<String> {
    if !want.is_known() {
        return None;
    }
    let at = |p: &VPath| p.iter().fold(String::new(), |s, p| match p {
        PStep::Attr(n) => format!("{s}.{n}"),
        PStep::Index(k) => format!("{s}[{}]", k.as_str().map_or_else(|| k.to_plain_json().compact(), go_quote)),
    });
    if want.is_null() || got.is_null() || !got.is_known() {
        if want.is_null() && got.is_null() {
            return None;
        }
        let why = if want.is_null() { "was null, but now has a value" } else if got.is_null() { "was present, but now absent" } else { "was known, but now unknown" };
        return Some(format!("{}: {why}", at(path)));
    }
    if let (Some(w), Some(g)) = (want.entries(), got.entries()) {
        for (k, v) in w {
            path.push(PStep::Attr(k.clone()));
            let r = match g.get(k) {
                Some(x) => mismatch(v, x, path),
                None => Some(format!("{}: was present, but now absent", at(path))),
            };
            path.pop();
            if r.is_some() {
                return r;
            }
        }
        let extra = g.keys().find(|k| !w.contains_key(*k))?;
        return Some(format!("{}: new element {} has appeared", at(path), go_quote(extra)));
    }
    match (&want.ty, want.is_known()) {
        (Type::List(_) | Type::Tuple(_), true) => {
            let (w, g) = (want.seq(), got.seq());
            if w.len() != g.len() {
                return Some(format!("{}: block count changed from {} to {}", at(path), w.len(), g.len()));
            }
            w.iter().zip(g).enumerate().find_map(|(i, (a, b))| {
                path.push(PStep::Index(Value::int(i as i64)));
                let r = mismatch(a, b, path);
                path.pop();
                r
            })
        }
        (Type::Set(_), true) if !want.wholly_known() => None,
        _ if want.raw_eq(got) => None,
        _ if want.deep_marks() & SENSITIVE != 0 => Some(format!("{}: inconsistent values for sensitive attribute", at(path))),
        _ => Some(format!("{}: was {}, but now {}", at(path), want.to_plain_json().compact(), got.to_plain_json().compact())),
    }
}

fn first_unknown(v: &Value, path: &mut VPath) -> bool {
    if !v.is_known() {
        return true;
    }
    if let Some(m) = v.entries() {
        return m.iter().any(|(k, x)| {
            path.push(PStep::Attr(k.clone()));
            let hit = first_unknown(x, path);
            if !hit {
                path.pop();
            }
            hit
        });
    }
    !v.wholly_known()
}

/// Replaces anything still unknown with null so it can be stored.
fn settle(v: &Value) -> Value {
    if v.wholly_known() {
        return v.clone();
    }
    if !v.is_known() {
        return Value::null(v.ty.clone());
    }
    let settled = match (v.entries(), &v.ty) {
        (Some(m), Type::Map(t)) => Value::map((**t).clone(), m.iter().map(|(k, x)| (k.clone(), settle(x))).collect()),
        (Some(m), _) => Value::object(m.iter().map(|(k, x)| (k.clone(), settle(x))).collect()),
        (_, Type::List(t)) => Value::list((**t).clone(), v.seq().iter().map(settle).collect()),
        (_, Type::Set(t)) => Value::set((**t).clone(), v.seq().iter().map(settle).collect()),
        _ => Value::tuple(v.seq().iter().map(settle).collect()),
    };
    settled.marked(v.marks)
}

impl Walk for Applier<'_> {
    type Part = Option<Part>;

    fn prepare(&self, n: usize) -> Result<Vec<Option<Part>>, ()> {
        let Op::Create(i) = &self.ops[n] else { return Ok(vec![None]) };
        let core = self.core;
        let (m, k) = &core.graph.res[*i];
        let r = &core.cfg.modules[*m].resources[k];
        let todo: HashSet<(&_, &Key)> = self.changes.values()
            .filter(|c| c.addr.res == *k && (c.import.is_some() || !matches!(c.action, Action::NoOp | Action::Delete | Action::Forget)))
            .map(|c| (&c.addr.module, &c.addr.key)).collect();
        if todo.is_empty() {
            return Ok(Vec::new());
        }
        let mut out = Vec::new();
        for (path, _) in core.instances(*m)?.iter() {
            if !todo.iter().any(|(p, _)| *p == path) {
                continue;
            }
            for (key, rep) in core.expand_res(r, &core.scope(*m, path, &Rep::default()))? {
                if todo.contains(&(path, &key)) {
                    out.push(Some(Part { path: path.clone(), key, rep }));
                }
            }
        }
        Ok(out)
    }

    fn run(&self, n: usize, part: &Option<Part>) -> bool {
        if self.core.halted() {
            return false;
        }
        let r = match (&self.ops[n], part) {
            (Op::Create(i), Some(p)) => self.create(*i, p),
            (Op::Destroy(a, d), _) => self.destroy(a, d),
            _ => Ok(()),
        };
        self.persist();
        // Telling that the object is done fails first, then that the state
        // changed.
        let data = matches!(self.ops[n], Op::Create(i) if self.core.graph.res[i].1.data);
        let halted = self.core.halted() && (data || self.core.halted());
        r.is_ok() && !halted
    }

    fn finish(&self, _: usize, ok: bool) -> bool {
        ok
    }
}

impl Applier<'_> {
    /// Saves the state, merging requests that arrive during a save.
    fn persist(&self) {
        self.dirty.store(true, Ordering::SeqCst);
        while self.dirty.load(Ordering::SeqCst) {
            let Ok(_g) = self.saving.try_lock() else { return };
            if self.dirty.swap(false, Ordering::SeqCst) {
                let s = lock(&self.core.state).clone();
                if let Err(e) = self.persist.save(&s, self.done.swap(0, Ordering::SeqCst)) {
                    self.core.report(Diag::error("Failed to save state", e));
                    STOP.store(true, Ordering::Relaxed);
                    return;
                }
            }
        }
    }

    fn create(&self, i: usize, part: &Part) -> Result<(), ()> {
        let core = self.core;
        let addr = Addr { module: part.path.clone(), res: core.graph.res[i].1.clone(), key: part.key.clone() };
        let ch = &self.changes[&(addr.clone(), None)];
        if let Some(by) = &ch.import {
            core.event(&addr.to_string(), &format!("Importing... [{by}]"), &None);
            core.event(&addr.to_string(), &format!("Import complete [{by}]"), &None);
        }
        if ch.action == Action::NoOp {
            return Ok(());
        }
        let c = Ctx::new(core, i, part)?;
        let config = c.config()?;
        if !c.conditions(None, true) {
            return Err(());
        }
        if ch.action == Action::Read {
            let r = read_data(&c, i, &config);
            if r.is_ok() {
                self.done.fetch_add(1, Ordering::SeqCst);
            }
            return r;
        }
        let s = &*c.schema;
        let updating = ch.action == Action::Update;
        let old = lock(&core.state).resources.get(&c.addr).and_then(|x| x.current.clone());
        let old_private = old.as_ref().map_or(Vec::new(), |o| o.private.clone());
        let prior = updating.then_some(&ch.before);
        let old_id = ch.ids.0.as_ref().filter(|_| updating);
        core.settling(&c.addr, &ch.provider, false);
        let p = c.propose(prior, &config, if updating { &old_private } else { &[] }, old_id)?;
        core.settling(&c.addr, &ch.provider, true);
        if !p.legacy {
            if let Some(why) = mismatch(&ch.after.unmark_deep(), &p.after.unmark_deep(), &mut Vec::new()) {
                core.report(Diag::error("Provider produced inconsistent final plan", format!("When expanding the plan for {} to include new values learned so far during apply, provider {} produced an invalid new value for {why}.\n\nThis is a bug in the provider, which should be reported in the provider's own issue tracker.", c.name, go_quote(&c.prov.addr.to_string()))));
                return Err(());
            }
        }
        let mut set_aside = None;
        if ch.action.creates_first() {
            let mut st = lock(&core.state);
            if let Some(inst) = st.resources.get_mut(&c.addr) {
                if let Some(o) = inst.current.take() {
                    let key = deposed_key();
                    inst.deposed.insert(key.clone(), o);
                    lock(&self.deposed).insert(c.addr.clone(), key.clone());
                    set_aside = Some(key);
                }
            }
        }
        if set_aside.is_some() {
            self.persist();
        }
        let (what, act, after) = if updating { ("Modifying...", Action::Update, "Modifications complete") } else { ("Creating...", Action::Create, "Creation complete") };
        let id = if updating { id_or_name(&ch.before) } else { None };
        core.event(&c.name, what, &id);
        core.tell(&c.addr, None, &ch.provider, Hook::Start(act, &id));
        // An object set aside is the current one again if none takes its place.
        let undo = || {
            if let Some(k) = &set_aside {
                let mut st = lock(&core.state);
                if let Some(inst) = st.resources.get_mut(&c.addr) {
                    inst.current = inst.deposed.remove(k);
                }
                lock(&self.deposed).remove(&c.addr);
            }
        };
        core.set_value(&c.addr, p.after.clone());
        if actions::fire(&c, &actions::BEFORE, &p.after, self.counts).is_err() {
            undo();
            return Err(());
        }
        let started = std::time::Instant::now();
        let none = Value::null(s.ty());
        let before = prior.map_or(none, |p| p.unmark_deep());
        let (r, took) = core.track(&c.addr, &c.name, act, id, || {
            c.prov.apply(&c.addr.res.ty, s, &before, &p.after.unmark_deep(), &config.unmark_deep(), &p.private, &c.meta(), p.identity.as_ref())
        });
        self.done.fetch_add(1, Ordering::SeqCst);
        let mut bad = core.report_provider(r.diags, &c.name, Some((&c.res.body, c.res.range)));
        let mut got = r.state.unwrap_or(before.clone());
        let mut path = Vec::new();
        if !got.is_null() && first_unknown(&got, &mut path) {
            if !bad {
                let at = path.iter().map(|p| match p { PStep::Attr(n) => format!(".{n}"), PStep::Index(_) => String::new() }).collect::<String>();
                core.report(Diag::error("Provider returned invalid result object after apply", format!("After the apply operation, the provider still indicated an unknown value for {}{at}. All values must be known after apply, so this is always a bug in the provider and should be reported in the provider's own repository. Terraform will still save the other known object values in the state.", c.name)));
                bad = true;
            }
            got = settle(&got);
        }
        if !bad && got.is_null() {
            core.report(Diag::error("Provider returned invalid result object after apply", format!("After applying a {} plan, the provider returned a null object for {}. Only destroying should always produce a null value, so this is always a bug in the provider and should be reported in the provider's own repository.", if updating { "Update" } else { "Create" }, c.name)));
            bad = true;
        }
        if !bad && !r.legacy {
            if let Some(why) = mismatch(&p.after.unmark_deep(), &got, &mut Vec::new()) {
                core.report(Diag::error("Provider produced inconsistent result after apply", format!("When applying changes to {}, provider {} produced an unexpected new value: {why}.\n\nThis is a bug in the provider, which should be reported in the provider's own issue tracker.", c.name, go_quote(&format!("provider[\"{}\"]", c.prov.addr)))));
                bad = true;
            }
        }
        if bad {
            core.tell(&c.addr, None, &ch.provider, Hook::Failed(act, took));
        }
        if got.is_null() {
            undo();
            return Err(());
        }
        let value = c.mark(&got, &config);
        let mut obj = store(&value, s, r.private, dep_names(core, i), creates_first(core)[i]);
        obj.tainted = bad && !updating;
        obj.identity = c.prov.keep_id(&c.addr.res.ty, r.identity.or(p.identity).as_ref());
        let provider = ch.provider.clone();
        {
            let mut st = lock(&core.state);
            let e = st.resources.entry(c.addr.clone()).or_default();
            e.provider = provider;
            e.current = Some(obj);
        }
        if bad {
            return Err(());
        }
        core.set_value(&c.addr, value.clone());
        let operation = if updating { crate::policy::Operation::Update } else { crate::policy::Operation::Create };
        // What replaces an object starts from nothing of the same shape.
        let fresh = ch.action.is_replace().then(|| Value::null(ch.before.ty.clone()));
        crate::policy::record(&c.addr, &ch.provider, operation, Some(&value), Some(fresh.as_ref().unwrap_or(&ch.before)));
        let taint = || {
            if let Some(o) = lock(&core.state).resources.get_mut(&c.addr).and_then(|i| i.current.as_mut()) {
                o.tainted = true;
            }
        };
        let mut failed = false;
        if !updating && c.res.provisioners.iter().any(|p| !p.on_destroy) {
            self.persist();
            if self.provision(&c, &value, false).is_err() {
                taint();
                failed = true;
            }
        }
        // Actions run even for an object its provisioners could not finish.
        if let Err(replace) = actions::fire(&c, &actions::AFTER, &value, self.counts) {
            if replace {
                taint();
            }
            failed = true;
        }
        if failed {
            core.tell(&c.addr, None, &ch.provider, Hook::Failed(act, started.elapsed()));
            return Err(());
        }
        core.event(&c.name, &format!("{after} after {}", go_duration(started.elapsed())), &id_or_name(&value));
        core.tell(&c.addr, None, &ch.provider, Hook::Done(act, &id_of(&value), started.elapsed()));
        if updating { &self.counts.changed } else { &self.counts.added }.fetch_add(1, Ordering::Relaxed);
        if !c.conditions(Some(&value), true) {
            return Err(());
        }
        Ok(())
    }

    fn destroy(&self, a: &Addr, d: &Option<String>) -> Result<(), ()> {
        let core = self.core;
        let ch = &self.changes[&(a.clone(), d.clone())];
        let key = match d {
            Some(k) => Some(k.clone()),
            None if ch.action.creates_first() => match lock(&self.deposed).get(a) {
                Some(k) => Some(k.clone()),
                None => return Ok(()),
            },
            None => None,
        };
        let forget = |core: &Core| {
            let mut st = lock(&core.state);
            if let Some(i) = st.resources.get_mut(a) {
                match &key {
                    Some(k) => drop(i.deposed.remove(k)),
                    None => i.current = None,
                }
                if i.current.is_none() && i.deposed.is_empty() {
                    st.remove(a);
                }
            }
        };
        if ch.action == Action::Forget || ch.action.leaves() {
            forget(core);
            self.done.fetch_add(1, Ordering::SeqCst);
            return Ok(());
        }
        let name = key.as_ref().map_or(a.to_string(), |k| format!("{a} (deposed object {k})"));
        let prov = core.provider_for(&ProvRef::from_state(&core.cfg, &ch.provider).ok_or(())?, crate::mock::Kind::Resource, a)?;
        let old = lock(&core.state).resources.get(a).and_then(|i| match &key {
            Some(k) => i.deposed.get(k).cloned(),
            None => i.current.clone(),
        });
        if old.is_none() {
            return Ok(());
        }
        let m = core.module_of(&a.module);
        let gone = crate::moves::farewell(core, a).filter(|_| core.cfg_of(a).is_none());
        let res = m.and_then(|m| core.cfg.modules[m].resources.get(&a.res).map(|r| (m, r))).or(gone.as_ref().map(|(m, r)| (*m, r)));
        let s = &*ch.schema;
        let id = id_of(&ch.before);
        let started = std::time::Instant::now();
        core.event(&name, "Destroying...", &id);
        core.tell(a, key.as_deref(), &ch.provider, Hook::Start(Action::Delete, &id));
        let tainted = old.as_ref().is_some_and(|o| o.tainted);
        if let Some((m, r)) = res.filter(|(_, r)| !tainted && r.provisioners.iter().any(|p| p.on_destroy)) {
            let rep = Rep::of(&a.key);
            let Some(pref) = ProvRef::from_state(&core.cfg, &ch.provider) else { return Err(()) };
            let c = Ctx { core, addr: a.clone(), name: name.clone(), res: r, prov: prov.clone(), schema: ch.schema.clone(), m, rep: &rep, pref };
            if self.provision(&c, &ch.before, true).is_err() {
                core.tell(a, key.as_deref(), &ch.provider, Hook::Failed(Action::Delete, started.elapsed()));
                return Err(());
            }
        }
        if d.is_none() {
            actions::fire_destroy(core, a, actions::Event::BeforeDestroy, self.counts)?;
        }
        let none = Value::null(s.ty());
        let before = ch.before.unmark_deep();
        let known_id = ch.ids.1.as_ref().or(ch.ids.0.as_ref()).filter(|v| v.wholly_known());
        let mut private = ch.private.clone();
        if d.is_none() && key.is_some() && prov.plan_destroy {
            // The plan was about the replacement, so ask about this one now.
            let p = prov.plan(&a.res.ty, s, &before, &none, &none, &old.as_ref().map_or(Vec::new(), |o| o.private.clone()), &m.map_or(Vec::new(), |m| core.meta(m, &prov)), known_id);
            if core.report_bare(p.diags) {
                core.tell(a, key.as_deref(), &ch.provider, Hook::Failed(Action::Delete, started.elapsed()));
                return Err(());
            }
            private = p.private;
        }
        let (r, took) = core.track(a, &name, Action::Delete, id, || prov.apply(&a.res.ty, s, &before, &none, &none, &private, &m.map_or(Vec::new(), |m| core.meta(m, &prov)), known_id));
        self.done.fetch_add(1, Ordering::SeqCst);
        let mut bad = core.report_bare(r.diags);
        let left = r.state.filter(|v| !v.is_null());
        if let (Some(v), false) = (&left, bad) {
            core.report(Diag::error("Provider returned invalid result object after apply", format!("After applying a Delete plan, the provider returned a non-null object for {a}. Destroying should always produce a null value, so this is always a bug in the provider and should be reported in the provider's own repository. Terraform will still save this errant object in the state for debugging and recovery.")));
            bad = v.is_known();
        }
        let remains = left.clone().or_else(|| bad.then(|| ch.before.clone()));
        crate::policy::record(a, &ch.provider, crate::policy::Operation::Delete, remains.as_ref(), Some(&ch.before));
        if bad {
            if key.is_none() {
                let _ = actions::fire_destroy(core, a, actions::Event::AfterDestroy, self.counts);
            }
            core.tell(a, key.as_deref(), &ch.provider, Hook::Failed(Action::Delete, took));
            // Whatever is left may have changed on the way.
            if let Some(v) = left {
                let mut st = lock(&core.state);
                if let Some(i) = st.resources.get_mut(a) {
                    let o = match &key { Some(k) => i.deposed.get_mut(k), None => i.current.as_mut() };
                    if let Some(o) = o {
                        o.attrs = Some(settle(&v).to_json(&s.ty()));
                    }
                }
            }
            return Err(());
        }
        forget(core);
        if d.is_none() && actions::fire_destroy(core, a, actions::Event::AfterDestroy, self.counts).is_err() {
            core.tell(a, key.as_deref(), &ch.provider, Hook::Failed(Action::Delete, started.elapsed()));
            return Err(());
        }
        core.event(&a.to_string(), &format!("Destruction complete after {}", go_duration(took)), &None);
        core.tell(a, key.as_deref(), &ch.provider, Hook::Done(Action::Delete, &None, took));
        self.counts.removed.fetch_add(1, Ordering::Relaxed);
        Ok(())
    }

    fn provision(&self, c: &Ctx, this: &Value, destroying: bool) -> Result<(), ()> {
        if self.core.halted() {
            return Err(());
        }
        for p in c.res.provisioners.iter().filter(|p| p.on_destroy == destroying) {
            if self.core.partial && &*p.ty == "local-exec" {
                self.core.report(Diag::error("local-exec provisioners are not supported in stack components; use provider functionality or remote provisioners instead", ""));
                return Err(());
            }
            self.core.event(&c.name, &format!("Provisioning with '{}'...", p.ty), &None);
            ui::event(&c.addr, Hook::ProvisionStart(&p.ty));
            let r = if &*p.ty == "local-exec" { self.local_exec(c, p, this) } else { self.remote(c, p, this) };
            ui::event(&c.addr, Hook::ProvisionDone(&p.ty, r.is_ok()));
            if let Err(e) = r {
                let Some(mut d) = e else { return Err(()) };
                if d.range.is_none() {
                    d = d.at(crate::decode::brace(p.range));
                }
                d.addr = Some(c.name.clone());
                if p.continue_on_failure {
                    crate::log::event(crate::log::Level::Warn, || format!("Errors while provisioning {} with {}, but continuing as requested in configuration", c.name, crate::value::go_quote(&p.ty)));
                } else {
                    self.core.report(d);
                    return Err(());
                }
            }
            if self.core.halted() {
                return Err(());
            }
        }
        Ok(())
    }

    fn say(&self, c: &Ctx, ty: &str, l: &str) {
        let core = self.core;
        let (b, z) = if core.opts.color { ("\x1b[0m\x1b[1m", "\x1b[0m") } else { ("", "") };
        ui::event(&c.addr, Hook::ProvisionOutput(ty, l));
        if !core.quiet && !ui::json() {
            core.say_raw(&format!("{b}{} ({ty}):{z} {l}", c.name));
        }
    }

    /// Runs a provisioner that connects to another machine.
    fn remote(&self, c: &Ctx, p: &crate::config::Provisioner, this: &Value) -> Result<(), Option<Diag>> {
        let core = self.core;
        let scope = core.scope(c.m, &c.addr.module, c.rep).with_self(this.clone());
        let eval = |b: &crate::hcl::Body, s: &crate::schema::Block, r| {
            decode(b, s, r, &scope, &Vec::new()).map_err(|d| {
                let mut d = d.into_iter();
                let first = d.next().filter(|d| !d.summary.is_empty());
                d.for_each(|d| core.report(d));
                first
            })
        };
        let schema = crate::remote::provisioner_schema(&p.ty).ok_or_else(|| Some(Diag::error("Unsupported provisioner", format!("There is no provisioner named {}.", go_quote(&p.ty)))))?;
        let cfg = eval(&p.body, &schema, p.range)?;
        let conn = p.conn.as_ref().map(|(b, r)| eval(b, &crate::remote::connection_schema(), *r)).transpose()?;
        let say = |l: &str| self.say(c, &p.ty, l);
        let hidden = hidden(cfg.deep_marks());
        if let Some(why) = hidden {
            say(&format!("(output suppressed due to {why} value in config)"));
        }
        let quiet = |_: &str| {};
        let conn = conn.map(|v| v.unmark_deep());
        let r = crate::remote::run(&p.ty, &cfg.unmark_deep(), conn.as_ref(), if hidden.is_some() { &quiet } else { &say });
        r.map_err(|e| Some(Diag::error(format!("{} provisioner error", p.ty), e)))
    }

    fn local_exec(&self, c: &Ctx, p: &crate::config::Provisioner, this: &Value) -> Result<(), Option<Diag>> {
        let core = self.core;
        let scope = core.scope(c.m, &c.addr.module, c.rep).with_self(this.clone());
        let mut marks = crate::value::Marks::default();
        let mut get = |name: &str, ty: Type| -> Result<Option<Value>, Option<Diag>> {
            let Some(a) = p.body.attr(name) else { return Ok(None) };
            let v = eval::eval(&a.expr, &scope).map_err(|e| Some(Diag::from(e)).filter(|d| !d.summary.is_empty()))?;
            let v = v.convert(&ty).map_err(|m| Some(Diag::error("Incorrect attribute value type", format!("Inappropriate value for attribute {}: {m}.", go_quote(name))).at(a.expr.r)))?;
            marks |= v.deep_marks();
            Ok(Some(v).filter(|v| !v.is_null()))
        };
        let command = get("command", Type::Str)?.and_then(|v| v.as_str().map(String::from)).unwrap_or_default();
        let dir = get("working_dir", Type::Str)?;
        let shell = get("interpreter", Type::list(Type::Str))?;
        let env = get("environment", Type::map(Type::Str))?;
        let quiet = get("quiet", Type::Bool)?.and_then(|v| v.as_bool()).unwrap_or(false);
        if command.is_empty() {
            return Err(Some(Diag::error("Invalid local-exec provisioner command", "The command must be a non-empty string.")));
        }
        let mut argv: Vec<String> = shell.iter().flat_map(|v| v.seq().iter().filter_map(|x| x.as_str().map(String::from)).collect::<Vec<_>>()).collect();
        let default_shell = argv.is_empty();
        if default_shell {
            argv = if cfg!(windows) { vec!["cmd".into(), "/C".into()] } else { vec!["/bin/sh".into(), "-c".into()] };
        }
        argv.push(command.clone());
        let say = |l: &str| self.say(c, &p.ty, l);
        let hidden = hidden(marks);
        if let Some(why) = hidden {
            say(&format!("(output suppressed due to {why} value in config)"));
        } else if quiet {
            say("local-exec: Executing: Suppressed by quiet=true");
        } else {
            say(&format!("Executing: [{}]", argv.iter().map(|a| go_quote(a)).collect::<Vec<_>>().join(" ")));
        }
        let mut cmd = std::process::Command::new(&argv[0]);
        #[cfg(windows)]
        if default_shell {
            use std::os::windows::process::CommandExt;
            // cmd.exe parses its own command line, so pass it unescaped.
            cmd.arg("/C").raw_arg(&command);
        } else {
            cmd.args(&argv[1..]);
        }
        #[cfg(not(windows))]
        cmd.args(&argv[1..]);
        if let Some(d) = dir.as_ref().and_then(|d| d.as_str()).filter(|d| !d.is_empty()) {
            cmd.current_dir(d);
        }
        for (k, v) in env.iter().filter_map(|e| e.entries()).flatten() {
            if let Some(v) = v.as_str() {
                cmd.env::<&str, &str>(k, v);
            }
        }
        let fail = |e: String, out: &[u8]| Some(Diag::error("local-exec provisioner error", format!("Error running command '{command}': {e}. Output: {}", String::from_utf8_lossy(out))));
        let (mut rd, wr) = std::io::pipe().map_err(|e| fail(e.to_string(), b""))?;
        let wr2 = wr.try_clone().map_err(|e| fail(e.to_string(), b""))?;
        let mut child = cmd.stdin(std::process::Stdio::null()).stdout(wr).stderr(wr2).spawn().map_err(|e| fail(e.to_string(), b""))?;
        // The command still holds the writing ends; end-of-file needs them gone.
        drop(cmd);
        let (mut tail, mut line, mut buf) = (Vec::new(), Vec::new(), [0u8; 4096]);
        let flush = |line: &mut Vec<u8>| {
            if hidden.is_none() {
                say(String::from_utf8_lossy(line).trim_end_matches('\r'));
            }
            line.clear();
        };
        while let Ok(n @ 1..) = rd.read(&mut buf) {
            tail.extend_from_slice(&buf[..n]);
            let extra = tail.len().saturating_sub(8 * 1024);
            tail.drain(..extra);
            for b in &buf[..n] {
                if *b == b'\n' { flush(&mut line) } else { line.push(*b) }
            }
        }
        if !line.is_empty() {
            flush(&mut line);
        }
        let status = child.wait().map_err(|e| fail(e.to_string(), &tail))?;
        if status.success() {
            return Ok(());
        }
        let why = status.code().map_or("terminated by a signal".into(), |c| format!("exit status {c}"));
        Err(fail(why, if hidden.is_some() { b"(suppressed)" } else { &tail }))
    }
}

fn deposed_key() -> String {
    crate::funcs::uuid4().unwrap_or_default().chars().take(8).collect()
}

/// Whether a plan would do anything at all.
pub fn is_empty(changes: &BTreeMap<(Addr, Option<String>), Change>) -> bool {
    changes.values().all(|c| c.action == Action::NoOp && c.prev.is_none() && c.import.is_none() && c.reason == Reason::None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::Str;

    #[test]
    fn broken_promises_are_found() {
        let o = |a: Value, b: Value| Value::object([(Str::from("a"), a), (Str::from("b"), b)].into_iter().collect());
        let want = o(Value::unknown(Type::Str), Value::list(Type::Num, vec![Value::int(1)]));
        assert_eq!(mismatch(&want, &o(Value::str("x"), Value::list(Type::Num, vec![Value::int(1)])), &mut vec![]), None);
        let got = mismatch(&want, &o(Value::str("x"), Value::list(Type::Num, vec![Value::int(2)])), &mut vec![]);
        assert_eq!(got.unwrap(), ".b[0]: was 1, but now 2");
        assert!(settle(&want).wholly_known());
    }
}

/// Why a provisioner's output must not be shown, if it must not.
fn hidden(marks: crate::value::Marks) -> Option<&'static str> {
    match (marks & SENSITIVE != 0, marks & EPHEMERAL != 0) {
        (true, true) => Some("sensitive, ephemeral"),
        (true, false) => Some("sensitive"),
        (false, true) => Some("ephemeral"),
        _ => None,
    }
}
