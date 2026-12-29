//! Planning: refreshes existing objects and decides what must change.

use crate::analysis::Checked;
use crate::config::{ResKey, Resource};
use crate::core::{id_of, lock, Change, Core, Drift, Phase, Reason, Rep};
use crate::decode::{decode, Vars};
use crate::diag::Diag;
use crate::graph::{walk, ProvRef, Walk};
use crate::hcl::{Ek, Step};
use crate::imports::By;
use crate::json::Json;
use crate::provider::Provider;
use crate::render::{Action, PStep, Path as VPath};
use crate::schema::{planned_data, proposed_new, Block};
use crate::state::{get_path, marked_paths, update_path, Addr, Inst, Key, ModPath, Obj, Target};
use crate::ui::Hook;
use crate::value::{Str, Type, Value, SENSITIVE, V};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};

pub struct OutputChange {
    pub name: Str,
    pub before: Option<Value>,
    pub after: Option<Value>,
}

/// One resource instance to work on.
pub struct Part {
    pub path: ModPath,
    pub key: Key,
    pub rep: Rep,
}

pub struct Planner<'a> {
    pub core: &'a Core,
    imports: Mutex<BTreeMap<Addr, By>>,
    included: Vec<bool>,
    seen: Mutex<BTreeSet<Addr>>,
}

/// Everything needed to talk to a provider about one resource.
pub struct Ctx<'a> {
    pub core: &'a Core,
    pub addr: Addr,
    pub name: String,
    pub res: &'a Resource,
    pub prov: Arc<Provider>,
    pub schema: Arc<Block>,
    pub m: usize,
    pub rep: &'a Rep,
    pub pref: ProvRef,
}

pub struct Proposal {
    /// The planned object with its sensitivity marks.
    pub after: Value,
    pub replace: Vec<VPath>,
    pub private: Vec<u8>,
    pub legacy: bool,
    pub identity: Option<Value>,
}

impl<'a> Ctx<'a> {
    pub fn new(core: &'a Core, i: usize, part: &'a Part) -> Result<Ctx<'a>, ()> {
        let (m, k) = &core.graph.res[i];
        let res = &core.cfg.modules[*m].resources[k];
        let addr = Addr { module: part.path.clone(), res: k.clone(), key: part.key.clone() };
        let pref = core.instance_provider(*m, &addr, &part.rep)?;
        let prov = core.provider_for(&pref, if k.data { crate::mock::Kind::Data } else { crate::mock::Kind::Resource }, &addr)?;
        let schema = core.schema(&prov, k, Some(res.range))?;
        Ok(Ctx { core, name: addr.to_string(), addr, res, prov, schema, m: *m, rep: &part.rep, pref })
    }

    pub fn meta(&self) -> Vec<u8> {
        self.core.meta(self.m, &self.prov)
    }

    /// Evaluates and validates the configuration of this instance.
    pub fn config(&self) -> Result<Value, ()> {
        let core = self.core;
        let v = decode(&self.res.body, &self.schema, self.res.range, &core.scope(self.m, &self.addr.module, self.rep).of(&self.name), &Vars::new())
            .map_err(|d| d.into_iter().for_each(|d| core.report(d.on(&self.name))))?;
        if crate::ephemeral::report_misplaced(core, &v, &self.schema, &self.res.body, self.res.range, &self.name) {
            return Err(());
        }
        let d = self.prov.validate_resource(&(self.addr.res.data, self.addr.res.ty.clone()), &self.schema, &v.unmark_deep());
        if core.report_provider(d, &self.name, Some((&self.res.body, self.res.range))) {
            return Err(());
        }
        Ok(v)
    }

    pub fn conditions(&self, post: Option<&Value>, error: bool) -> bool {
        let rep = self.rep;
        let s = self.core.scope(self.m, &self.addr.module, rep);
        let of = (self.m, &self.addr.module, Checked::Resource(self.addr.res.clone(), self.addr.key.clone()));
        match post {
            None => self.core.check(&self.res.pre, "Resource precondition", Some(&self.name), &s, error, of),
            Some(v) => self.core.check(&self.res.post, "Resource postcondition", Some(&self.name), &s.with_self(v.clone()), error, of),
        }
    }

    /// Asks the provider what an object would become.
    pub fn propose(&self, prior: Option<&Value>, config: &Value, private: &[u8], id: Option<&Value>) -> Result<Proposal, ()> {
        let s = &*self.schema;
        let none = Value::null(s.ty());
        let before = prior.map_or(none.clone(), |p| p.unmark_deep());
        let plain = config.unmark_deep();
        let conf = match prior {
            Some(_) => ignore_changes(self.res, s, &before, &plain),
            None => plain.clone(),
        };
        let conf = s.prepare_computed(&conf);
        let proposed = proposed_new(s, &before, &conf);
        let p = self.prov.plan(&self.addr.res.ty, s, &before, &proposed, &conf, private, &self.meta(), id);
        if self.core.report_provider(p.diags, &self.name, Some((&self.res.body, self.res.range))) {
            return Err(());
        }
        let after = p.state.ok_or(())?;
        // Plugins built on the old SDK cannot be held to this exactly.
        let faults = crate::objchange::plan_valid(s, &before, &conf, &after.unmark_deep());
        if !p.legacy && !faults.is_empty() {
            for (path, why) in faults {
                self.core.report(Diag::error("Provider produced invalid plan", format!("Provider {} planned an invalid value for {}{path}: {why}.\n\nThis is a bug in the provider, which should be reported in the provider's own issue tracker.", crate::value::go_quote(&self.prov.addr.to_string()), self.addr)));
            }
            return Err(());
        }
        let mut replace: Vec<VPath> = Vec::new();
        if prior.is_some() {
            for path in p.replace {
                let (x, y) = (get_path(&before, &path), get_path(&after, &path));
                let same = match (&x, &y) {
                    (Some(x), Some(y)) => y.is_known() && x.raw_eq(y),
                    (None, None) => true,
                    (a, b) => a.as_ref().or(b.as_ref()).is_some_and(|v| v.is_null()),
                };
                if !same {
                    replace.push(path);
                }
            }
        }
        Ok(Proposal { after: self.mark(&after, config), replace, private: p.private, legacy: p.legacy, identity: p.identity })
    }

    /// The identity an object was saved with.
    pub fn identity(&self, o: &Obj) -> Result<Option<Value>, ()> {
        stored_id(self.core, &self.prov, &self.name, &self.addr, o)
    }

    /// Whether an object was saved with the current versions of its schemas.
    fn up_to_date(&self, o: &Obj) -> bool {
        let id = self.prov.identity(&self.addr.res.ty).map(|s| s.version);
        o.schema_version == self.schema.version && o.identity.as_ref().is_none_or(|i| Some(i.0) == id)
    }

    /// Carries marks over from the configuration and the schema.
    pub fn mark(&self, v: &Value, config: &Value) -> Value {
        let v = marked_paths(config).iter().fold(v.clone(), |v, p| update_path(&v, p, &|x| x.clone().marked(SENSITIVE)));
        self.schema.mark_sensitive(&v)
    }
}

/// Keeps prior values wherever `ignore_changes` says so.
fn ignore_changes(r: &Resource, s: &Block, prior: &Value, config: &Value) -> Value {
    if r.ignore_all {
        let m = prior.entries().into_iter().flatten().map(|(k, v)| {
            let fixed = s.attrs.get(k).is_some_and(|a| a.computed && !a.optional);
            (k.clone(), if fixed { Value::null(v.ty.clone()) } else { v.clone() })
        });
        return Value::object(m.collect());
    }
    r.ignore.iter().fold(config.clone(), |c, p| {
        let old = get_path(prior, p);
        let Some((last, up)) = p.split_last() else { return c };
        let key = match last {
            PStep::Attr(n) => Some(n.clone()),
            PStep::Index(k) => k.as_str().map(Str::from),
        };
        let parent = get_path(&c, up);
        match (key, &parent) {
            // Map elements may come and go, unlike object attributes.
            (Some(k), Some(Value { ty: Type::Map(t), .. })) => {
                let mut m = parent.as_ref().and_then(|p| p.entries()).cloned().unwrap_or_default();
                match old {
                    Some(o) => m.insert(k, o),
                    None => m.remove(&k),
                };
                let empty = m.is_empty() && get_path(prior, up).is_none_or(|p| p.is_null());
                let v = if empty { Value::null(Type::Map(t.clone())) } else { Value::map((**t).clone(), m) };
                update_path(&c, up, &|_| v.clone())
            }
            _ => match old {
                Some(o) => update_path(&c, p, &|_| o.clone()),
                None => c,
            },
        }
    })
}

/// Decodes a stored object through the provider's upgrade path.
pub fn load(core: &Core, prov: &Provider, s: &Block, name: &str, a: &Addr, o: &Obj) -> Result<Value, ()> {
    let none = Json::Null;
    let attrs = o.attrs.as_ref().or(if o.flat.is_none() { Some(&none) } else { None });
    // Providers only upgrade managed resources; data is read afresh instead.
    let v = if a.res.data {
        Value::from_json(attrs.unwrap_or(&none), &s.ty()).map_err(|e| core.report(Diag::error("Failed to decode data from the state", e).on(name)))?
    } else {
        prov.upgrade(&a.res.ty, s, o.schema_version, attrs, o.flat.as_ref()).map_err(|d| {
            core.report_provider(d, name, core.cfg_of(a).map(|r| (&r.body, r.range)));
        })?
    };
    let v = o.sensitive.iter().fold(v, |v, p| update_path(&v, p, &|x| x.clone().marked(SENSITIVE)));
    Ok(s.mark_sensitive(&v))
}

pub fn stored_id(core: &Core, prov: &Provider, name: &str, a: &Addr, o: &Obj) -> Result<Option<Value>, ()> {
    prov.stored_id(&a.res.ty, o.identity.as_ref()).map_err(|d| {
        core.report_provider(d, name, None);
    })
}

pub fn store(v: &Value, s: &Block, private: Vec<u8>, deps: Vec<String>, cbd: bool) -> Obj {
    Obj { schema_version: s.version, attrs: Some(v.unmark_deep().to_json(&s.ty())), sensitive: marked_paths(v), private, deps, cbd, ..Obj::default() }
}

/// Configuration addresses a resource depends on, for later destruction.
pub fn dep_names(core: &Core, i: usize) -> Vec<String> {
    let mut v: Vec<String> = core.graph.all[i].iter().map(|d| {
        let (m, k) = &core.graph.res[*d];
        let p = core.cfg.modules[*m].path_str();
        format!("{p}{}{k}", if p.is_empty() { "" } else { "." })
    }).collect();
    v.sort();
    v
}

/// A resource's arguments may not be written in terms of the resource itself.
fn refers_to_itself(core: &Core, c: &Ctx) -> Result<(), ()> {
    let res = &c.addr.res;
    let mut all = Vec::new();
    crate::refcheck::gather(&c.res.body, &c.schema, &[], &mut all);
    let mut found = None;
    for (e, _) in &all {
        e.refs(&mut |root, steps, at| {
            let name = |i: usize| match steps.get(i) {
                Some(Step::Attr(n, _)) => Some(&**n),
                _ => None,
            };
            let (own, next) = match res.data {
                true => (&**root == "data" && name(0) == Some(&*res.ty) && name(1) == Some(&*res.name), 2),
                false => (**root == *res.ty && name(0) == Some(&*res.name), 1),
            };
            // Another instance of the same resource is fair game.
            let elsewhere = matches!(steps.get(next), Some(Step::Index(v, _)) if to_key(v).is_some_and(|k| k != c.addr.key));
            if own && !elsewhere {
                found.get_or_insert(at);
            }
        });
    }
    let Some(at) = found else { return Ok(()) };
    core.report(Diag::error("Self-referential block", format!("Configuration for {} may not refer to itself.", c.name)).at(at));
    Err(())
}

/// Whether replacement must create first, for itself or something above it.
pub fn creates_first(core: &Core) -> Vec<bool> {
    let own: Vec<bool> = core.graph.res.iter().map(|(m, k)| core.cfg.modules[*m].resources[k].create_before_destroy).collect();
    let mut out = own.clone();
    for (i, _) in own.iter().enumerate().filter(|(_, c)| **c) {
        core.graph.all[i].iter().for_each(|d| out[*d] = true);
    }
    out
}

impl Walk for Planner<'_> {
    type Part = Part;

    fn prepare(&self, i: usize) -> Result<Vec<Part>, ()> {
        let (m, k) = &self.core.graph.res[i];
        let r = &self.core.cfg.modules[*m].resources[k];
        let mut out = Vec::new();
        let mut wanted = match self.included[i] && !self.core.opts.destroy && !self.core.opts.refresh_only && !k.data {
            true => crate::imports::resolve(self.core, *m, k)?,
            false => BTreeMap::new(),
        };
        lock(&self.imports).extend(wanted.clone());
        for (path, _) in self.core.instances(*m)?.iter().filter(|(p, _)| !self.core.mocks.hides(p)) {
            lock(&self.core.values).entry((path.clone(), k.clone())).or_default();
            for (key, rep) in self.core.expand_res(r, &self.core.scope(*m, path, &Rep::default()))? {
                wanted.remove(&Addr { module: path.clone(), res: k.clone(), key: key.clone() });
                out.push(Part { path: path.clone(), key, rep });
            }
        }
        for a in wanted.keys() {
            self.core.report(Diag::error("Configuration for import target does not exist", format!("The configuration for the given import {a} does not exist. All target instances must have an associated configuration to be imported.")));
        }
        if wanted.is_empty() { Ok(out) } else { Err(()) }
    }

    fn run(&self, i: usize, part: &Part) -> bool {
        let (_, k) = &self.core.graph.res[i];
        let addr = Addr { module: part.path.clone(), res: k.clone(), key: part.key.clone() };
        lock(&self.seen).insert(addr.clone());
        if !self.included[i] || !self.wanted(&addr) {
            self.keep(&addr);
            return true;
        }
        if self.core.halted() {
            return false;
        }
        // Nothing is done for what hangs off a value that was rejected, not
        // even reading it back.
        let (m, root) = (self.core.graph.res[i].0, ModPath::new());
        let checked = |v: &Str| self.core.cfg.modules[0].vars.get(v).is_some_and(|v| !v.validations.is_empty());
        if crate::graph::inputs_behind(&self.core.cfg, crate::graph::Node::Res(m, k.clone())).iter().any(|v| checked(v) && self.core.variable(0, &root, v).is_err()) {
            return false;
        }
        let Ok(ctx) = Ctx::new(self.core, i, part) else { return false };
        let ok = if k.data { self.data(i, &ctx) } else { self.managed(i, &ctx) }.is_ok();
        ok && !self.core.halted()
    }

    fn finish(&self, _: usize, ok: bool) -> bool {
        ok
    }
}

/// Objects that `-allow-destroy` lifts `prevent_destroy` for.
pub static ALLOW_DESTROY: std::sync::OnceLock<Vec<Target>> = std::sync::OnceLock::new();

impl<'a> Planner<'a> {
    pub fn new(core: &'a Core) -> Planner<'a> {
        let g = &core.graph;
        let hit = |i: usize, ts: &[Target]| {
            let (m, k) = &g.res[i];
            let path = &core.cfg.modules[*m].path;
            ts.iter().any(|t| {
                t.module.len() <= path.len() && t.module.iter().zip(path.iter()).all(|((n, _), p)| crate::state::like(n, p))
                    && t.res.as_ref().is_none_or(|_| path.len() == t.module.len() && t.names(k))
            })
        };
        let n = g.res.len();
        if let Some(t) = &core.opts.invoke {
            let need = crate::actions::needed(core, t);
            return Planner { core, imports: Mutex::default(), included: (0..n).map(|i| need.contains(&i)).collect(), seen: Mutex::default() };
        }
        let mut included: Vec<bool> = (0..n).map(|i| core.opts.targets.is_empty() || hit(i, &core.opts.targets)).collect();
        for i in (0..n).filter(|i| hit(*i, &core.opts.targets)) {
            g.all[i].iter().for_each(|d| included[*d] = true);
        }
        // Whatever needs an excluded resource has to wait for it too.
        let whole: Vec<Target> = core.opts.excludes.iter().filter(|t| t.res.as_ref().is_none_or(|(_, k)| k.is_none())).cloned().collect();
        let out: Vec<usize> = (0..n).filter(|i| hit(*i, &whole)).collect();
        for i in 0..n {
            included[i] &= !out.contains(&i) && !out.iter().any(|x| g.all[i].contains(x));
        }
        Planner { core, imports: Mutex::default(), included, seen: Mutex::default() }
    }

    /// Applies instance keys in -target and -exclude.
    fn wanted(&self, a: &Addr) -> bool {
        let o = &self.core.opts;
        // Targets that could select an instance of this configuration block.
        // A block none of them speaks of is here as a dependency, whole.
        let same = |t: &&Target| {
            t.module.len() <= a.module.len()
                && t.module.iter().zip(a.module.iter()).all(|((n, _), (p, _))| crate::state::like(n, p))
                && t.res.as_ref().is_none_or(|_| t.module.len() == a.module.len() && t.names(&a.res))
        };
        let mut direct = o.targets.iter().filter(same).peekable();
        (direct.peek().is_none() || direct.any(|t| t.covers(a))) && !o.excludes.iter().any(|t| t.covers(a))
    }

    /// Leaves an untargeted instance as the state describes it.
    fn keep(&self, a: &Addr) {
        let v = self.current(a).and_then(|o| {
            let inst = lock(&self.core.state).resources.get(a).cloned()?;
            let p = self.core.provider(&ProvRef::from_state(&self.core.cfg, &inst.provider)?).ok()?;
            let s = p.schema(&(a.res.data, a.res.ty.clone()))?;
            load(self.core, &p, &s, &a.to_string(), a, &o).ok()
        });
        self.core.set_value(a, v.unwrap_or(Value::unknown(Type::Dyn)));
    }

    fn current(&self, a: &Addr) -> Option<Obj> {
        lock(&self.core.state).resources.get(a)?.current.clone()
    }

    /// Reads the latest version of an object. `None` means it is gone.
    fn refresh(&self, name: &str, prov: &Provider, s: &Arc<Block>, a: &Addr, o: &mut Obj, current: bool) -> Result<Option<Value>, ()> {
        let core = self.core;
        let old = load(core, prov, s, name, a, o)?;
        if !core.opts.refresh || (core.opts.minimal && core.cfg_of(a).is_none()) {
            return Ok(Some(old));
        }
        core.event(name, "Refreshing state...", &id_of(&old));
        crate::ui::event(a, crate::ui::Hook::RefreshStart(&id_of(&old)));
        let id = stored_id(core, prov, name, a, o)?;
        let r = prov.read(&a.res.ty, s, &old.unmark_deep(), &o.private, &core.module_of(&a.module).map_or(Vec::new(), |m| core.meta(m, prov)), id.as_ref());
        if core.report_provider(r.diags, name, None) {
            return Err(());
        }
        let mut v = r.state.ok_or(())?;
        if !crate::decode::modern(s) {
            v = s.normalize_legacy(&v);
        }
        crate::ui::event(a, crate::ui::Hook::RefreshDone(&id_of(&v)));
        if !r.private.is_empty() {
            o.private = r.private;
        }
        let new_id = r.identity.or_else(|| id.clone());
        o.identity = prov.keep_id(&a.res.ty, new_id.as_ref());
        if current && !v.raw_eq(&old.unmark_deep()) {
            lock(&core.drift).push(Drift { addr: a.clone(), before: old.clone(), after: v.clone(), ids: (id, new_id.filter(|_| !v.is_null())), schema: s.clone() });
        }
        if v.is_null() {
            return Ok(None);
        }
        let v = marked_paths(&old).iter().fold(v, |v, p| update_path(&v, p, &|x| x.clone().marked(SENSITIVE)));
        Ok(Some(v))
    }

    fn managed(&self, i: usize, c: &Ctx) -> Result<(), ()> {
        let core = self.core;
        let a = &c.addr;
        let deps = dep_names(core, i);
        let provider = c.pref.state_string(&core.cfg);
        let mut obj = self.current(a);
        let mut import = None;
        let mut prior = None;
        let wanted = lock(&self.imports).get(a).cloned();
        if let (None, Some(by)) = (&obj, wanted) {
            core.event(&c.name, &format!("Preparing import... [{by}]"), &None);
            let p = c.prov.import(&a.res.ty, &c.schema, &by).map_err(|d| {
                core.report_bare(d);
            })?;
            let v = p.state.ok_or(())?;
            obj = Some(Obj { identity: c.prov.keep_id(&a.res.ty, p.identity.as_ref()), ..store(&v, &c.schema, p.private, deps.clone(), false) });
            // The provider may have filled in parts of the identity.
            import = Some(match by {
                By::Identity(v) => By::Identity(p.identity.unwrap_or(v)),
                by => by,
            });
        }
        if let (true, Some(o), None) = (core.opts.minimal && obj.as_ref().is_some_and(|o| c.up_to_date(o)), &obj, &import) {
            // Only what the configuration changes is worth a closer look.
            let v = load(core, &c.prov, &c.schema, &c.name, a, o)?;
            let (r, said) = crate::core::aside(|| self.decide(i, c, obj.clone(), Some(v), None, provider.clone(), None));
            let changed = r.is_ok() && lock(&core.changes).get(&(a.clone(), None)).is_some_and(|c| c.action != Action::NoOp);
            if !changed {
                core.report_all(said);
                self.deposed(a, c, &provider);
                return r;
            }
            lock(&core.changes).remove(&(a.clone(), None));
            crate::actions::unplan(core, a);
        }
        if let Some(o) = &mut obj {
            prior = self.refresh(&c.name, &c.prov, &c.schema, a, o, true)?;
            if let (Some(By::Identity(v)), Ok(Some(id))) = (&mut import, c.identity(o)) {
                *v = id;
            }
            if import.is_some() && prior.is_none() {
                core.report(Diag::error("Cannot import non-existent remote object", format!("While attempting to import an existing object to {}, the provider detected that no object exists with the given id. Only pre-existing objects can be imported; check that the id is correct and that it is associated with the provider's configured region or endpoint, or use \"terraform apply\" to create a new remote object for this resource.", crate::value::go_quote(&c.name))));
                return Err(());
            }
            let mut st = lock(&core.state);
            match &prior {
                Some(v) => {
                    let keep = Obj { tainted: o.tainted, identity: o.identity.clone(), ..store(v, &c.schema, o.private.clone(), deps.clone(), o.cbd) };
                    let e = st.resources.entry(a.clone()).or_default();
                    e.provider = provider.clone();
                    e.current = Some(keep.clone());
                    *o = keep;
                }
                None => {
                    if let Some(e) = st.resources.get_mut(a) {
                        e.current = None;
                        if e.deposed.is_empty() {
                            st.remove(a);
                        }
                    }
                }
            }
        }
        self.deposed(a, c, &provider);
        if core.opts.refresh_only {
            crate::policy::record(a, &provider, crate::policy::Operation::NoOp, prior.as_ref(), prior.as_ref());
        }
        if core.opts.refresh_only || core.opts.destroy {
            // Conditions are still looked at when only refreshing, as warnings.
            if let Some(v) = prior.as_ref().filter(|_| !core.opts.destroy) {
                c.conditions(None, false);
                core.set_value(a, v.clone());
                c.conditions(Some(v), false);
            }
            core.set_value(a, prior.unwrap_or_else(|| Value::unknown(c.schema.ty())));
            return Ok(());
        }
        let Some(cell) = &c.res.generated else { return self.decide(i, c, obj, prior, import, provider, None) };
        let Some(v) = &prior else { return Ok(()) };
        let (res, text) = match cell.get() {
            Some(x) => x,
            None => {
                let x = self.generate(c, v)?;
                cell.get_or_init(|| x)
            }
        };
        let own = Ctx { core, addr: a.clone(), name: c.name.clone(), res, prov: c.prov.clone(), schema: c.schema.clone(), m: c.m, rep: c.rep, pref: c.pref.clone() };
        let id = c.identity(obj.as_ref().ok_or(())?)?;
        let done = self.decide(i, &own, obj, prior.clone(), import, provider.clone(), Some(text.clone()));
        if done.is_err() {
            // The text is worth keeping even if it needs work.
            let ch = Change {
                addr: a.clone(), prev: None, deposed: None, action: Action::NoOp, reason: Reason::None, before: v.clone(), after: v.clone(), replace: Vec::new(),
                private: Vec::new(), provider, import: None, generated: Some(text.clone()), ids: (id.clone(), id), schema: c.schema.clone(), cbd: false,
            };
            lock(&core.changes).insert((a.clone(), None), ch);
        }
        done
    }

    /// Writes configuration for an object that has none.
    fn generate(&self, c: &Ctx, v: &Value) -> Result<(Box<Resource>, String), ()> {
        let core = self.core;
        let k = &c.addr.res;
        let config = c.prov.configure_from(&k.ty, &c.schema, &v.unmark_deep()).map_err(|d| {
            core.report_provider(d, &c.name, None);
        })?;
        let implied = k.ty.split('_').next().unwrap_or("");
        let provider = match &c.res.provider {
            Some((n, Some(alias))) => Some(format!("{n}.{alias}")),
            Some((n, None)) if &**n != implied => Some(n.to_string()),
            _ => None,
        };
        let text = crate::genconfig::resource(&k.ty, &k.name, &c.schema, provider, &config);
        let name = core.opts.generate.as_deref().map(std::path::Path::new).and_then(|p| p.file_name()).map_or("generated.tf".into(), |n| n.to_string_lossy());
        let mut body = crate::hcl::parse_body(crate::hcl::add_source(&name, &text)).map_err(|e| core.report(e.into()))?;
        let Some(mut b) = body.blocks.pop() else { return Err(()) };
        b.body.attrs.retain(|a| &*a.name != "provider");
        let range = b.header();
        Ok((Box::new(Resource { body: b.body, provider: c.res.provider.clone(), ..Resource::bare(range) }), text))
    }

    /// Compares an object with its configuration and records what to do.
    #[allow(clippy::too_many_arguments)]
    fn decide(&self, i: usize, c: &Ctx, obj: Option<Obj>, prior: Option<Value>, import: Option<By>, provider: String, generated: Option<String>) -> Result<(), ()> {
        let core = self.core;
        let a = &c.addr;
        let old_id = obj.as_ref().filter(|_| prior.is_some()).map_or(Ok(None), |o| c.identity(o))?;
        refers_to_itself(core, c)?;
        let config = c.config()?;
        if !c.conditions(None, true) {
            return Err(());
        }
        let private = obj.as_ref().map_or(Vec::new(), |o| o.private.clone());
        let tainted = obj.as_ref().is_some_and(|o| o.tainted) && prior.is_some();
        let none = Value::null(c.schema.ty());
        let mut reason = Reason::None;
        let mut paths = Vec::new();
        let (mut p, mut action) = match &prior {
            Some(old) if !tainted => {
                let p = c.propose(Some(old), &config, &private, old_id.as_ref())?;
                let same = p.after.raw_eq(old) && same_marks(&p.after, old);
                if !p.replace.is_empty() {
                    paths = p.replace.clone();
                    (p, Action::DeleteThenCreate)
                } else if core.opts.replace.contains(a) {
                    reason = Reason::Requested;
                    (p, Action::DeleteThenCreate)
                } else if self.triggered(c) {
                    reason = Reason::Triggers;
                    (p, Action::DeleteThenCreate)
                } else {
                    (p, if same { Action::NoOp } else { Action::Update })
                }
            }
            Some(_) => {
                reason = Reason::Tainted;
                (c.propose(None, &config, &[], None)?, Action::DeleteThenCreate)
            }
            None => (c.propose(None, &config, &[], None)?, Action::Create),
        };
        let cbd = creates_first(core)[i];
        if action.is_replace() {
            if !tainted {
                let id = p.identity.take();
                p = c.propose(None, &config, &[], id.as_ref())?;
            }
            if !c.res.forget && self.protected(c.res, &c.addr, c.m) {
                self.prevented(&c.name, c.res);
                return Err(());
            }
            action = match (c.res.forget, cbd) {
                (true, true) => Action::CreateThenForget,
                (true, false) => Action::ForgetThenCreate,
                (false, true) => Action::CreateThenDelete,
                (false, false) => action,
            };
        }
        // What failed its own conditions is still part of the plan, but
        // nothing can build on it.
        let good = c.conditions(Some(&p.after), true);
        if good {
            core.set_value(a, p.after.clone());
        }
        let prev = core.moves.get(a).cloned();
        // The policy engine also judges what stays as it is.
        if action != Action::NoOp || prev.is_some() || import.is_some() || core.partial || crate::policy::loaded() {
            let ch = Change {
                addr: a.clone(), prev, deposed: None, action, reason, before: prior.unwrap_or(none), after: p.after.clone(), replace: paths,
                private: p.private, provider, import, generated, ids: (old_id, p.identity), schema: c.schema.clone(), cbd,
            };
            let shown = ch.action;
            let before = ch.before.clone();
            lock(&core.changes).insert((a.clone(), None), ch);
            if !good {
                return Err(());
            }
            crate::actions::plan(&crate::actions::Site { core, m: c.m, addr: a, res: c.res, rep: c.rep }, shown, &before, &p.after)?;
        } else if let Some(o) = lock(&core.state).resources.get_mut(a).and_then(|i| i.current.as_mut()) {
            // Settings that live only in the state need no provider action.
            o.cbd = cbd;
        }
        if good { Ok(()) } else { Err(()) }
    }

    /// Whether this object may not be destroyed.
    fn protected(&self, r: &Resource, a: &Addr, m: usize) -> bool {
        if ALLOW_DESTROY.get().is_some_and(|ts| ts.iter().any(|t| t.covers(a))) {
            return false;
        }
        let Some(e) = &r.prevent_if else { return r.prevent_destroy };
        let rep = Rep::default();
        let Ok(v) = self.core.eval(e, &self.core.scope(m, &a.module, &rep)) else { return true };
        match v.unmark_deep().convert(&crate::value::Type::Bool).ok().and_then(|v| v.as_bool()) {
            Some(on) => on,
            None => {
                self.core.report(Diag::error("Invalid prevent_destroy value", "The prevent_destroy argument must be a known boolean value, not null or one that is decided during apply.").at(e.r));
                true
            }
        }
    }

    fn prevented(&self, name: &str, r: &Resource) {
        self.core.report(Diag::error("Instance cannot be destroyed", format!("Resource {name} has lifecycle.prevent_destroy set, but the plan calls for this resource to be destroyed. To avoid this error and continue with the plan, either disable lifecycle.prevent_destroy or reduce the scope of the plan using the -target option.")).at(r.range));
    }

    /// Whether anything in `replace_triggered_by` is about to change.
    fn triggered(&self, c: &Ctx) -> bool {
        let core = self.core;
        c.res.triggered_by.iter().any(|e| {
            let (base, key) = match &e.k {
                Ek::Index(b, k) => (&**b, core.eval(k, &core.scope(c.m, &c.addr.module, c.rep)).ok()),
                _ => (e, None),
            };
            let mut steps = Vec::new();
            let inner = match &base.k {
                Ek::Rel(b, s) => {
                    steps = s.clone();
                    &**b
                }
                _ => base,
            };
            let (inner, key) = match &inner.k {
                Ek::Index(b, k) => (&**b, core.eval(k, &core.scope(c.m, &c.addr.module, c.rep)).ok()),
                _ => (inner, key),
            };
            let Ek::Ref(ty, s) = &inner.k else { return false };
            let Some(Step::Attr(name, _)) = s.first() else { return false };
            let res = ResKey { data: false, ty: ty.clone(), name: name.clone() };
            let mut rest: Vec<Step> = s[1..].iter().cloned().chain(steps).collect();
            let mut want = key.and_then(|k| to_key(&k));
            if let (None, Some(Step::Index(k, _))) = (&want, rest.first()) {
                want = to_key(k);
                rest.remove(0);
            }
            let path: VPath = rest.iter().map(|s| match s {
                Step::Attr(n, _) => PStep::Attr(n.clone()),
                Step::Index(v, _) => PStep::Index(v.clone()),
            }).collect();
            let changes = lock(&core.changes);
            let hit = changes.values().filter(|x| x.addr.module == c.addr.module && x.addr.res == res && want.as_ref().is_none_or(|k| *k == x.addr.key));
            let mut hit = hit.filter(|x| x.action == Action::Update || x.action.is_replace());
            hit.any(|x| path.is_empty() || match (get_path(&x.before, &path), get_path(&x.after, &path)) {
                (Some(b), Some(a)) => !a.is_known() || !b.raw_eq(&a),
                (None, None) => false,
                _ => true,
            })
        })
    }

    fn deposed(&self, a: &Addr, c: &Ctx, provider: &str) {
        let Some(inst) = lock(&self.core.state).resources.get(a).cloned() else { return };
        for (k, o) in inst.deposed {
            let forget = c.res.forget || self.core.forget;
            let _ = self.old_object(a, &c.prov, &c.schema, k, o, forget, provider);
        }
    }

    /// An object set aside by an earlier replacement: looked up like any other,
    /// and then destroyed unless only refreshing.
    #[allow(clippy::too_many_arguments)]
    fn old_object(&self, a: &Addr, prov: &Arc<Provider>, s: &Arc<Block>, key: String, mut o: Obj, forget: bool, provider: &str) -> Result<(), ()> {
        let core = self.core;
        let name = a.to_string();
        let v = match forget {
            true => Some(load(core, prov, s, &name, a, &o)?),
            false => self.refresh(&name, prov, s, a, &mut o, false)?,
        };
        let Some(v) = v else {
            let mut st = lock(&core.state);
            if let Some(i) = st.resources.get_mut(a) {
                i.deposed.remove(&key);
                if i.current.is_none() && i.deposed.is_empty() {
                    st.remove(a);
                }
            }
            return Ok(());
        };
        let keep = Obj { identity: o.identity.clone(), ..store(&v, s, o.private.clone(), o.deps.clone(), o.cbd) };
        if let Some(x) = lock(&core.state).resources.get_mut(a).and_then(|i| i.deposed.get_mut(&key)) {
            *x = keep.clone();
        }
        if !core.opts.refresh_only {
            self.delete(a, if forget { Action::Forget } else { Action::Delete }, Some(key), v, keep, s, provider, Reason::None);
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn delete(&self, a: &Addr, action: Action, deposed: Option<String>, before: Value, o: Obj, s: &Arc<Block>, provider: &str, reason: Reason) {
        let core = self.core;
        let name = a.to_string();
        let module = core.module_of(&a.module);
        let Some(prov) = ProvRef::from_state(&core.cfg, provider).and_then(|p| core.provider_for(&p, crate::mock::Kind::Resource, a).ok()) else { return };
        let Ok(id) = stored_id(core, &prov, &name, a, &o) else { return };
        let (mut private, mut after_id) = (o.private, id.clone());
        // Some providers want to have a say, or to leave themselves a note.
        if prov.plan_destroy && action == Action::Delete {
            let none = Value::null(s.ty());
            let meta = module.map_or(Vec::new(), |m| core.meta(m, &prov));
            let p = prov.plan(&a.res.ty, s, &before.unmark_deep(), &none, &none, &private, &meta, id.as_ref());
            let at = module.and_then(|m| core.cfg.modules[m].resources.get(&a.res)).map(|r| (&r.body, r.range));
            let bad = if at.is_some() { core.report_provider(p.diags, &name, at) } else { core.report_bare(p.diags) };
            if bad {
                return;
            }
            if p.state.is_some_and(|v| !v.is_null()) {
                core.report(Diag::error("Provider produced invalid plan", format!("Provider {} planned a non-null destroy value for {name}.\n\nThis is a bug in the provider, which should be reported in the provider's own issue tracker.", crate::value::go_quote(&prov.addr.to_string()))));
                return;
            }
            (private, after_id) = (p.private, p.identity);
        }
        let ch = Change {
            addr: a.clone(), prev: self.core.moves.get(a).cloned().filter(|_| deposed.is_none()), deposed: deposed.clone(), action, reason, before,
            after: Value::null(s.ty()), replace: Vec::new(), private, provider: provider.into(), import: None, generated: None, ids: (id, after_id), schema: s.clone(), cbd: o.cbd,
        };
        let current = deposed.is_none() && action == Action::Delete;
        let before = ch.before.clone();
        lock(&core.changes).insert((a.clone(), deposed), ch);
        if let (true, Some((m, r))) = (current, module.and_then(|m| Some((m, core.cfg.modules[m].resources.get(&a.res)?)))) {
            let rep = Rep::of(&a.key);
            let _ = crate::actions::plan(&crate::actions::Site { core, m, addr: a, res: r, rep: &rep }, action, &before, &Value::null(s.ty()));
        }
    }

    fn data(&self, i: usize, c: &Ctx) -> Result<(), ()> {
        let core = self.core;
        let config = c.config()?;
        if !c.conditions(None, !core.opts.refresh_only) {
            return Err(());
        }
        let pending = {
            let ch = lock(&core.changes);
            core.graph.explicit[i].iter().any(|d| {
                let (m, k) = &core.graph.res[*d];
                let path = &core.cfg.modules[*m].path;
                !k.data && ch.values().any(|x| x.action != Action::NoOp && x.addr.res == *k && x.addr.module.iter().map(|(n, _)| n).eq(path))
            })
        };
        let reason = if !config.wholly_known() { Reason::ConfigUnknown } else { Reason::DepPending };
        if pending || !config.wholly_known() {
            let after = c.mark(&planned_data(&c.schema, &config.unmark_deep()), &config);
            core.set_value(&c.addr, after.clone());
            let ch = Change {
                addr: c.addr.clone(), prev: None, deposed: None, action: Action::Read, reason, before: Value::null(c.schema.ty()), after, replace: Vec::new(),
                private: Vec::new(), provider: c.pref.state_string(&core.cfg), import: None, generated: None, ids: (None, None), schema: c.schema.clone(), cbd: false,
            };
            lock(&core.changes).insert((c.addr.clone(), None), ch);
            return Ok(());
        }
        read_data(c, i, &config)
    }

    /// Handles everything in the state that no longer has configuration.
    pub fn orphans(&self) {
        let seen = lock(&self.seen);
        let left: Vec<(Addr, Inst)> = lock(&self.core.state).resources.iter().filter(|(a, _)| !seen.contains(a)).map(|(a, i)| (a.clone(), i.clone())).collect();
        drop(seen);
        let o = &self.core.opts;
        let left: Vec<_> = left.into_iter().filter(|(a, _)| (o.targets.is_empty() || o.targets.iter().any(|t| t.covers(a))) && !o.excludes.iter().any(|t| t.covers(a))).collect();
        let w = Orphans { p: self, left };
        walk(&vec![Vec::new(); w.left.len()], o.parallelism, &w);
    }

    fn orphan(&self, a: &Addr, inst: &Inst) -> Result<(), ()> {
        let core = self.core;
        if a.res.data {
            lock(&core.state).remove(a);
            return Ok(());
        }
        let name = a.to_string();
        let forget = crate::moves::forgotten(core, a) || core.cfg_of(a).is_some_and(|r| r.forget);
        let Some(pr) = ProvRef::from_state(&core.cfg, &inst.provider) else {
            core.report(Diag::error("Invalid provider in state", format!("The provider address recorded for {name} is not valid.")));
            return Err(());
        };
        // Another configuration of the provider must not stand in for one
        // that has been taken out: it may point somewhere else entirely.
        if pr.lost_alias(&core.cfg, &inst.provider) {
            let name = format!("{name} (orphan)");
            core.report(Diag::error("Provider configuration not present", format!("To work with {name} its original provider configuration at {} is required, but it has been removed. This occurs when a provider configuration is removed while objects created by that provider still exist in the state. Re-add the provider configuration to destroy {name}, after which you can remove the provider configuration again.", inst.provider)));
            return Err(());
        }
        let prov = core.provider_for(&pr, crate::mock::Kind::Resource, a)?;
        let s = core.schema(&prov, &a.res, None)?;
        let reason = self.orphan_reason(a);
        if let Some(mut o) = inst.current.clone() {
            let now = if forget { Some(load(core, &prov, &s, &name, a, &o)?) } else { self.refresh(&name, &prov, &s, a, &mut o, true)? };
            match now {
                Some(v) => {
                    let keep = Obj { tainted: o.tainted, identity: o.identity.clone(), ..store(&v, &s, o.private.clone(), o.deps.clone(), o.cbd) };
                    if let Some(i) = lock(&core.state).resources.get_mut(a) {
                        i.current = Some(keep.clone());
                    }
                    if !core.opts.refresh_only && !core.opts.destroy {
                        // Taking one instance away is destroying it too.
                        let m = core.module_of(&a.module);
                        if let Some((m, r)) = m.and_then(|m| Some((m, core.cfg.modules[m].resources.get(&a.res)?))) {
                            if !(forget || core.forget) && self.protected(r, a, m) {
                                self.prevented(&name, r);
                                return Err(());
                            }
                        }
                        self.delete(a, if forget || core.forget { Action::Forget } else { Action::Delete }, None, v, keep, &s, &inst.provider, reason);
                    }
                }
                None => {
                    let mut st = lock(&core.state);
                    if let Some(i) = st.resources.get_mut(a) {
                        i.current = None;
                        if i.deposed.is_empty() {
                            st.remove(a);
                        }
                    }
                }
            }
        }
        for (k, o) in &inst.deposed {
            self.old_object(a, &prov, &s, k.clone(), o.clone(), forget || core.forget, &inst.provider)?;
        }
        Ok(())
    }

    fn orphan_reason(&self, a: &Addr) -> Reason {
        let core = self.core;
        // Without any configuration for the resource that is the reason given,
        // even when its whole module has gone too.
        let Some(m) = core.module_of(&a.module).filter(|m| core.cfg.modules[*m].resources.contains_key(&a.res)) else { return Reason::NoConfig };
        if core.instances(m).is_ok_and(|i| !i.iter().any(|(p, _)| *p == a.module)) {
            return Reason::NoModule;
        }
        match (core.cfg.modules[m].resources.get(&a.res), &a.key) {
            (None, _) => Reason::NoConfig,
            (Some(r), _) if r.enabled.is_some() => Reason::None,
            (Some(r), Key::Int(_)) if r.count.is_some() => Reason::CountIndex,
            (Some(r), Key::Str(_)) if r.for_each.is_some() => Reason::EachKey,
            _ => Reason::WrongRepetition,
        }
    }

    /// Plans to destroy every managed object left after refreshing.
    pub fn destroy_all(&self) {
        let core = self.core;
        let all = lock(&core.state).resources.clone();
        let o = &core.opts;
        // Whatever depends on a targeted object has to go along with it.
        let mut after: BTreeSet<String> = BTreeSet::new();
        if !o.targets.is_empty() {
            let seed: BTreeSet<String> = all.keys().filter(|a| o.targets.iter().any(|t| t.covers(a))).map(|a| a.config_str()).collect();
            loop {
                let more: Vec<String> = all.iter().filter(|(a, i)| !after.contains(&a.config_str()) && i.current.iter().any(|c| c.deps.iter().any(|d| seed.contains(d) || after.contains(d)))).map(|(a, _)| a.config_str()).collect();
                if more.is_empty() {
                    break;
                }
                after.extend(more);
            }
        }
        for (a, inst) in all.iter().filter(|(a, _)| !a.res.data) {
            let direct = o.targets.iter().any(|t| t.covers(a));
            let cs = a.config_str();
            if (!o.targets.is_empty() && !direct && !after.contains(&cs)) || o.excludes.iter().any(|t| t.covers(a)) {
                continue;
            }
            let res = core.module_of(&a.module).and_then(|m| Some((m, core.cfg.modules[m].resources.get(&a.res)?)));
            if let Some((_, r)) = res.filter(|(m, r)| !r.forget && self.protected(r, a, *m)) {
                self.prevented(&a.to_string(), r);
                continue;
            }
            let run = || -> Result<(), ()> {
                let prov = core.provider(&ProvRef::from_state(&core.cfg, &inst.provider).ok_or(())?)?;
                let s = core.schema(&prov, &a.res, None)?;
                for (k, ob) in inst.current.iter().map(|c| (None, c)).chain(inst.deposed.iter().map(|(k, c)| (Some(k.clone()), c))) {
                    let v = load(core, &prov, &s, &a.to_string(), a, ob)?;
                    let action = if core.forget || core.cfg_of(a).is_some_and(|r| r.forget) { Action::Forget } else { Action::Delete };
                    self.delete(a, action, k, v, ob.clone(), &s, &inst.provider, Reason::None);
                }
                Ok(())
            };
            let _ = run();
        }
    }
}

struct Orphans<'a> {
    p: &'a Planner<'a>,
    left: Vec<(Addr, Inst)>,
}

impl Walk for Orphans<'_> {
    type Part = ();
    fn prepare(&self, _: usize) -> Result<Vec<()>, ()> {
        Ok(vec![()])
    }
    fn run(&self, i: usize, _: &()) -> bool {
        !self.p.core.halted() && self.p.orphan(&self.left[i].0, &self.left[i].1).is_ok() && !self.p.core.halted()
    }
    fn finish(&self, _: usize, ok: bool) -> bool {
        ok
    }
}

pub fn to_key(v: &Value) -> Option<Key> {
    match &v.v {
        V::Str(s) => Some(Key::Str(s.clone())),
        V::Num(n) => n.to_i64().map(Key::Int),
        _ => None,
    }
}

fn same_marks(a: &Value, b: &Value) -> bool {
    let p = |v: &Value| format!("{:?}", marked_paths(v));
    p(a) == p(b)
}

/// Reads a data source now and records the result.
pub fn read_data(c: &Ctx, i: usize, config: &Value) -> Result<(), ()> {
    let core = c.core;
    let provider = c.pref.state_string(&core.cfg);
    core.event(&c.name, "Reading...", &None);
    core.tell(&c.addr, None, &provider, Hook::Start(Action::Read, &None));
    let ((v, d), took) = core.track(&c.addr, &c.name, Action::Read, None, || {
        c.prov.read_data(&c.addr.res.ty, &c.schema, &config.unmark_deep(), std::path::Path::new(""), &c.meta())
    });
    if core.report_provider(d, &c.name, Some((&c.res.body, c.res.range))) {
        core.tell(&c.addr, None, &provider, Hook::Failed(Action::Read, took));
        return Err(());
    }
    let v = c.mark(&v.ok_or(())?, config);
    core.event(&c.name, &format!("Read complete after {}", crate::core::go_duration(took)), &id_of(&v));
    core.tell(&c.addr, None, &provider, Hook::Done(Action::Read, &id_of(&v), took));
    let mut obj = store(&v, &c.schema, Vec::new(), Vec::new(), false);
    obj.deps = dep_names(core, i);
    lock(&core.state).resources.insert(c.addr.clone(), Inst { provider, current: Some(obj), deposed: BTreeMap::new() });
    if !c.conditions(Some(&v), !core.opts.refresh_only) {
        return Err(());
    }
    core.set_value(&c.addr, v);
    Ok(())
}

/// Runs a whole plan, leaving the results in the core.
pub fn run(core: &Core) -> Vec<OutputChange> {
    let give_up = || core.unplanned.store(true, std::sync::atomic::Ordering::Relaxed);
    if core.failed() {
        give_up();
        return Vec::new();
    }
    let before = lock(&core.diags).len();
    if !core.opts.destroy {
        crate::policy::modules(&core.cfg);
    }
    let out = walk_all(core);
    if crate::moves::validate(core, before) {
        give_up();
    }
    crate::policy::resources(core);
    out
}

fn walk_all(core: &Core) -> Vec<OutputChange> {
    core.enter(Phase::Plan);
    let vars: Vec<Str> = core.cfg.modules[0].vars.keys().cloned().collect();
    for v in vars {
        let _ = core.variable(0, &Vec::new(), &v);
    }
    // A bad variable only stops what uses it; errors after this point stop the plan.
    let errors = || lock(&core.diags).iter().filter(|d| d.error).count();
    let bad_vars = errors();
    let broken = || errors() > bad_vars;
    if !core.opts.destroy && core.opts.invoke.is_none() {
        if !core.opts.refresh_only {
            crate::moves::check_removed(core);
        }
        if broken() {
            core.unplanned.store(true, std::sync::atomic::Ordering::Relaxed);
            return Vec::new();
        }
        // An unclaimed import still leaves a plan to show, with nothing in it.
        crate::imports::unclaimed(core);
        if broken() {
            return Vec::new();
        }
    }
    let p = Planner::new(core);
    let ok = walk(&core.graph.direct, core.opts.parallelism, &p);
    if let Some(t) = &core.opts.invoke {
        if ok.iter().all(|o| *o) && !core.failed() {
            crate::actions::plan_invoke(core, t);
        }
        return Vec::new();
    }
    if ok.iter().all(|o| *o) && !core.failed() {
        p.orphans();
        if core.opts.destroy && !core.failed() {
            p.destroy_all();
        }
        // Locals nobody reads are evaluated in this walk too.
        if !core.opts.destroy && !core.failed() {
            for m in 0..core.cfg.modules.len() {
                for (path, _) in core.instances(m).unwrap_or_default().iter() {
                    core.every_local(m, path);
                }
            }
        }
    }
    let left: Vec<String> = lock(&core.changes).values().filter(|c| c.action == Action::Forget || c.action.leaves()).map(|c| format!(" - {}", c.addr)).collect();
    if !left.is_empty() {
        core.report(Diag::warning("Some objects will no longer be managed by Terraform", format!("If you apply this plan, Terraform will discard its tracking information for the following objects, but it will not delete them:\n{}\n\nAfter applying this plan, Terraform will no longer manage these objects. You will need to import them into Terraform to manage them again.", left.join("\n"))));
    }
    outputs(core)
}

pub fn outputs(core: &Core) -> Vec<OutputChange> {
    let mut out = Vec::new();
    let cfg = &core.cfg.modules[0].outputs;
    let ephemeral = |n: &Str| cfg.get(n).is_some_and(|o| o.ephemeral);
    // With targets, an output is only looked at when it comes from resources
    // and every one of them is part of the run.
    let reached = |n: &Str| {
        let o = &core.opts;
        if o.targets.is_empty() || o.destroy {
            return true;
        }
        let behind = crate::graph::behind(&core.cfg, crate::graph::Node::Out(0, n.clone()));
        !behind.is_empty() && behind.iter().all(|(m, k)| {
            let path = &core.cfg.modules[*m].path;
            o.targets.iter().any(|t| {
                t.module.len() <= path.len() && t.module.iter().zip(path.iter()).all(|((a, _), p)| crate::state::like(a, p))
                    && t.res.as_ref().is_none_or(|_| path.len() == t.module.len() && t.names(k))
            })
        })
    };
    for name in cfg.keys().filter(|n| !ephemeral(n) && reached(n)) {
        let mut before = core.prior.outputs.get(name).cloned();
        if core.opts.destroy && core.opts.refresh && before.is_some() {
            // Show what the value is now rather than when it was last saved.
            let n = lock(&core.diags).len();
            match core.output(0, &Vec::new(), name) {
                Ok(v) if v.wholly_known() => before = Some(v),
                _ => lock(&core.diags).truncate(n),
            }
        }
        let after = if core.opts.destroy { None } else { core.output(0, &Vec::new(), name).ok() };
        if core.opts.destroy || after.is_some() {
            out.push(OutputChange { name: name.clone(), before, after: after.filter(|a| !a.is_null()) });
        }
    }
    for (name, v) in core.prior.outputs.iter().filter(|(n, _)| !cfg.contains_key(*n)) {
        out.push(OutputChange { name: name.clone(), before: Some(v.clone()), after: None });
    }
    out
}

/// Evaluates `check` blocks, whose failures are only warnings, and records
/// the outcome of all conditions in the state.
pub fn checks(core: &Core) {
    if !core.opts.destroy {
        // Outputs nobody refers to still have conditions and can be wrong.
        if core.opts.targets.is_empty() && core.opts.excludes.is_empty() {
            for (m, md) in core.cfg.modules.iter().enumerate().skip(1) {
                let Ok(insts) = core.instances(m) else { continue };
                for (path, _) in insts.iter() {
                    md.outputs.keys().for_each(|n| {
                        let _ = core.output(m, path, n);
                    });
                }
            }
        }
        for (m, md) in core.cfg.modules.iter().enumerate() {
            let Ok(insts) = core.instances(m) else { continue };
            for (path, _) in insts.iter() {
                md.ephemerals.keys().filter(|_| !core.mocks.hides(path)).for_each(|k| {
                    let _ = core.ephemeral(m, path, k);
                });
            }
        }
        check_blocks(core);
    }
    core.close_ephemerals();
    let r = crate::analysis::results(core);
    lock(&core.state).checks = r;
}

fn check_blocks(core: &Core) {
    for (m, md) in core.cfg.modules.iter().enumerate() {
        for c in &md.checks {
            let Ok(insts) = core.instances(m) else { continue };
            for (path, _) in insts.iter() {
                let rep = Rep::default();
                core.check(&c.asserts, "Check block assertion", None, &core.scope(m, path, &rep).in_check(&c.name), false, (m, path, Checked::Check(c.name.clone())));
            }
        }
    }
}
