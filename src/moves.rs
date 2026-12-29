//! `moved` and `removed` blocks: renaming what the state holds and checking
//! that the statements make sense.

use crate::config::{Config, Resource, ResKey};
use crate::core::{lock, Core, Phase};
use crate::diag::{place, Diag, Diags};
use crate::graph::ProvRef;
use crate::hcl::Range;
use crate::state::{mod_str, Addr, Key, ModPath, Target};
use crate::value::{go_quote, Str};
use std::collections::{BTreeMap, BTreeSet};

/// What both ends of a statement refer to.
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Call,
    ModuleInstance,
    Resource,
    ResourceInstance,
}

impl Kind {
    fn nouns(self) -> (&'static str, &'static str) {
        match self {
            Kind::Call => ("module call", "call"),
            Kind::ModuleInstance => ("module instance", "instance"),
            Kind::Resource => ("resource", "resource"),
            Kind::ResourceInstance => ("resource instance", "instance"),
        }
    }

    fn of_module(self) -> bool {
        matches!(self, Kind::Call | Kind::ModuleInstance)
    }
}

/// One end of a statement, relative to the module declaring it. A whole call
/// has no key on its last step, a whole resource none on the resource.
#[derive(Clone, PartialEq)]
struct End {
    module: ModPath,
    res: Option<(ResKey, Key)>,
}

/// An instance key in a pattern; `None` stands for any.
type AnyKey<'a> = Option<&'a Key>;

struct Shape<'a> {
    module: Vec<(&'a Str, AnyKey<'a>)>,
    res: Option<(&'a ResKey, AnyKey<'a>)>,
}

struct Stmt {
    /// The module declaring the statement.
    m: usize,
    path: Vec<Str>,
    kind: Kind,
    from: End,
    to: End,
    /// Follows from a change of `count` rather than from a block.
    implied: bool,
    range: Range,
}

impl Stmt {
    fn shape<'a>(&'a self, e: &'a End) -> Shape<'a> {
        let own = self.path.iter().map(|n| (n, None));
        let last = e.module.len().wrapping_sub(1);
        let rel = e.module.iter().enumerate().map(|(i, (n, k))| (n, Some(k).filter(|_| self.kind != Kind::Call || i != last)));
        Shape { module: own.chain(rel).collect(), res: e.res.as_ref().map(|(r, k)| (r, Some(k).filter(|_| self.kind == Kind::ResourceInstance))) }
    }

    /// The end as seen from one instance of the declaring module.
    fn text(&self, base: &ModPath, e: &End) -> String {
        let m = mod_str(&[base.as_slice(), &e.module].concat());
        match &e.res {
            Some((r, k)) => format!("{m}{}{r}{k}", if m.is_empty() { "" } else { "." }),
            None => m,
        }
    }

    /// Only gives a module other instance keys.
    fn reindexes(&self) -> bool {
        self.kind == Kind::ModuleInstance && self.from.module.iter().map(|s| &s.0).eq(self.to.module.iter().map(|s| &s.0))
    }

    /// Whether another statement has to be carried out first.
    fn waits_for(&self, o: &Stmt) -> bool {
        let (af, at, bf, bt) = (self.shape(&self.from), self.shape(&self.to), o.shape(&o.from), o.shape(&o.to));
        if af.chains(&bt) {
            return true;
        }
        if !(nested((self, &af), (o, &bt)) || nested((self, &at), (o, &bt)) || nested((o, &bf), (self, &af)) || nested((o, &bt), (self, &af))) {
            return false;
        }
        at.module.len() >= bt.module.len() || !self.reindexes()
    }

    /// Where an instance of a module goes, if this statement concerns it.
    fn module_dest(&self, m: &ModPath) -> Option<ModPath> {
        let n = self.path.len();
        let (base, rel) = m.split_at_checked(n)?;
        let len = self.from.module.len();
        if !base.iter().map(|s| &s.0).eq(&self.path) || rel.len() < len {
            return None;
        }
        let mut new = self.to.module.clone();
        if self.kind == Kind::Call {
            let (step, outer) = (&rel[len - 1], &rel[..len - 1]);
            if outer != &self.from.module[..len - 1] || step.0 != self.from.module[len - 1].0 {
                return None;
            }
            new.last_mut()?.1 = step.1.clone();
        } else if rel[..len] != self.from.module[..] {
            return None;
        }
        Some(base.iter().cloned().chain(new).chain(rel[len..].iter().cloned()).collect())
    }

    /// The same for a resource or an instance of one.
    fn resource_dest(&self, a: &Addr) -> Option<Addr> {
        let (base, rel) = a.module.split_at_checked(self.path.len())?;
        let ((from, fk), (to, tk)) = (self.from.res.as_ref()?, self.to.res.as_ref()?);
        if !base.iter().map(|s| &s.0).eq(&self.path) || rel != &self.from.module[..] || *from != a.res {
            return None;
        }
        let key = match self.kind {
            Kind::Resource => a.key.clone(),
            _ if *fk == a.key => tk.clone(),
            _ => return None,
        };
        Some(Addr { module: base.iter().chain(&self.to.module).cloned().collect(), res: to.clone(), key })
    }
}

impl Shape<'_> {
    /// Whether everything here could be something in the other pattern.
    fn within(&self, outer: &Shape) -> bool {
        let same = |a: AnyKey, b: AnyKey| a.is_none() || b.is_none() || a == b;
        self.module.len() >= outer.module.len()
            && outer.module.iter().zip(&self.module).all(|(a, b)| a.0 == b.0 && same(a.1, b.1))
            && match (&outer.res, &self.res) {
                (None, _) => true,
                (Some(o), Some(s)) => self.module.len() == outer.module.len() && o.0 == s.0 && same(o.1, s.1),
                _ => false,
            }
    }

    /// Whether a move away from here can follow one that ends there.
    fn chains(&self, end: &Shape) -> bool {
        let any = |s: &Shape| s.res.as_ref().map(|r| r.1.is_none());
        self.module.len() == end.module.len() && any(self) == any(end) && self.within(end)
    }
}

fn nested((s, e): (&Stmt, &Shape), (os, o): (&Stmt, &Shape)) -> bool {
    e.within(o)
        && match (&o.res, &e.res) {
            (Some(o), e) => o.1.is_none() && e.as_ref().is_some_and(|e| e.1.is_some()),
            (None, None) if e.module.len() == o.module.len() => os.kind == Kind::Call && s.kind == Kind::ModuleInstance,
            _ => true,
        }
}

/// All `moved` blocks. Ends of different kinds are reported.
fn statements(cfg: &Config) -> (Vec<Stmt>, Diags) {
    let (mut out, mut bad) = (Vec::new(), Diags::new());
    // Parents come before what they call, as they do in the tree.
    let mut order = Vec::new();
    let mut todo = vec![0];
    while let Some(m) = todo.pop() {
        order.push(m);
        todo.extend(cfg.modules[m].calls.values().rev().map(|c| c.child).filter(|c| *c != 0));
    }
    for m in order {
        let md = &cfg.modules[m];
        for s in &md.moved {
            let ends = (Target::parse(&s.from), Target::parse(&s.to));
            let (Ok(f), Ok(t)) = ends else {
                bad.push(Diag::error("Invalid address", ends.0.err().or(ends.1.err()).unwrap_or_default()).at(s.range));
                continue;
            };
            let kind = match (&f.res, &t.res) {
                (Some(f), Some(t)) if f.1.is_some() || t.1.is_some() => Kind::ResourceInstance,
                (Some(_), Some(_)) => Kind::Resource,
                (None, None) if f.module_keyed || t.module_keyed => Kind::ModuleInstance,
                (None, None) => Kind::Call,
                _ => {
                    bad.push(Diag::error("Invalid \"moved\" addresses", "The \"from\" and \"to\" addresses must either both refer to resources or both refer to modules.").at(s.range));
                    continue;
                }
            };
            let end = |t: Target| End { module: t.module, res: t.res.map(|(r, k)| (r, k.unwrap_or(Key::None))) };
            out.push(Stmt { m, path: md.path.clone(), kind, from: end(f), to: end(t), implied: false, range: s.range });
        }
    }
    (out, bad)
}

/// Statements nobody has to write: a resource gaining or losing `count`.
fn implied(core: &Core, explicit: &[Stmt]) -> Vec<Stmt> {
    let st = lock(&core.state);
    let mut out = Vec::new();
    for a in st.resources.keys() {
        let Some(m) = core.module_of(&a.module) else { continue };
        let Some(r) = core.cfg.modules[m].resources.get(&a.res) else { continue };
        let to = match a.key {
            Key::None if r.count.is_some() => Key::Int(0),
            Key::Int(0) if r.count.is_none() && r.for_each.is_none() => Key::None,
            _ => continue,
        };
        let named = |s: &Stmt, e: &End| {
            e.res.as_ref().is_some_and(|x| x.0 == a.res) && a.module.len() == s.path.len() + e.module.len() && a.module.iter().map(|p| &p.0).take(s.path.len()).eq(&s.path) && a.module[s.path.len()..] == e.module[..]
        };
        if explicit.iter().any(|s| named(s, &s.from) || named(s, &s.to)) {
            continue;
        }
        let end = |k: &Key| End { module: a.module.clone(), res: Some((a.res.clone(), k.clone())) };
        out.push(Stmt { m: 0, path: Vec::new(), kind: Kind::ResourceInstance, from: end(&a.key), to: end(&to), implied: true, range: r.count.as_ref().map_or(r.range, |c| c.r) });
    }
    out
}

/// For each statement those that have to come first.
fn waits(all: &[Stmt]) -> Vec<Vec<usize>> {
    all.iter().enumerate().map(|(i, a)| all.iter().enumerate().filter(|(j, b)| i != *j && a.waits_for(b)).map(|(j, _)| j).collect()).collect()
}

/// An order in which all statements can be carried out, unless some of them
/// wait for each other.
fn ordered(waits: &[Vec<usize>]) -> Option<Vec<usize>> {
    let mut out: Vec<usize> = Vec::new();
    let mut done = vec![false; waits.len()];
    while out.len() < waits.len() {
        let i = (0..waits.len()).find(|i| !done[*i] && waits[*i].iter().all(|d| done[*d]))?;
        done[i] = true;
        out.push(i);
    }
    Some(out)
}

/// Groups of statements that all wait for each other.
fn cycles(waits: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let reach: Vec<BTreeSet<usize>> = (0..waits.len()).map(|i| {
        let (mut seen, mut todo) = (BTreeSet::new(), waits[i].clone());
        while let Some(j) = todo.pop() {
            if seen.insert(j) {
                todo.extend(&waits[j]);
            }
        }
        seen
    }).collect();
    let mut taken = vec![false; waits.len()];
    let mut out = Vec::new();
    for i in 0..waits.len() {
        if taken[i] || !reach[i].contains(&i) {
            continue;
        }
        let group: Vec<usize> = (0..waits.len()).filter(|j| reach[i].contains(j) && reach[*j].contains(&i)).collect();
        group.iter().for_each(|j| taken[*j] = true);
        out.push(group);
    }
    out
}

/// Renames state entries according to `moved` blocks and to changes between
/// single and counted resources.
pub fn apply(core: &mut Core) {
    let (mut all, bad) = statements(&core.cfg);
    core.report_all(bad);
    let more = implied(core, &all);
    all.extend(more);
    let Some(order) = ordered(&waits(&all)) else { return };
    let mut moved: BTreeMap<Addr, Addr> = BTreeMap::new();
    let mut blocked: BTreeMap<String, String> = BTreeMap::new();
    let record = |moved: &mut BTreeMap<Addr, Addr>, old: Addr, new: Addr| {
        let origin = moved.remove(&old).unwrap_or(old);
        moved.insert(new, origin);
    };
    for s in order.into_iter().map(|i| &all[i]) {
        if s.kind.of_module() {
            let there: BTreeSet<ModPath> = lock(&core.state).resources.keys().map(|a| a.module.clone()).collect();
            for m in there {
                let Some(new) = s.module_dest(&m).filter(|n| *n != m) else { continue };
                let mut st = lock(&core.state);
                if st.resources.keys().any(|a| a.module == new) {
                    blocked.insert(mod_str(&m), mod_str(&new));
                    continue;
                }
                let own: Vec<Addr> = st.resources.keys().filter(|a| a.module == m).cloned().collect();
                for a in own {
                    let n = Addr { module: new.clone(), ..a.clone() };
                    if let Some(i) = st.resources.remove(&a) {
                        st.resources.insert(n.clone(), i);
                        record(&mut moved, a, n);
                    }
                }
            }
            continue;
        }
        let there: Vec<Addr> = lock(&core.state).resources.keys().cloned().collect();
        let whole = |a: &Addr| Addr { key: Key::None, ..a.clone() }.to_string();
        // Decided for the resource as a whole, before any instance moves.
        let taken: BTreeSet<Addr> = there.iter().filter_map(|a| s.resource_dest(a)).filter(|n| there.iter().any(|x| if s.kind == Kind::Resource { x.module == n.module && x.res == n.res } else { x == n })).collect();
        for a in &there {
            let Some(n) = s.resource_dest(a).filter(|n| n != a) else { continue };
            if taken.contains(&n) {
                if s.kind == Kind::Resource {
                    blocked.insert(whole(a), whole(&n));
                } else {
                    blocked.insert(a.to_string(), n.to_string());
                }
                continue;
            }
            if convert(core, s, a, &n).is_err() {
                continue;
            }
            let mut st = lock(&core.state);
            if let Some(i) = st.resources.remove(a) {
                st.resources.insert(n.clone(), i);
                record(&mut moved, a.clone(), n);
            }
        }
    }
    core.moves = moved;
    core.blocked = blocked;
    targeted(core);
}

/// Has the provider of the new resource type take over an object of another.
fn convert(core: &Core, s: &Stmt, old: &Addr, new: &Addr) -> Result<(), ()> {
    let Some(m) = core.module_of(&new.module).filter(|m| core.cfg.modules[*m].resources.contains_key(&new.res)) else { return Ok(()) };
    let Ok(to) = core.instance_provider(m, new, &crate::core::Rep::of_key(&new.key)) else { return Err(()) };
    let Some(inst) = lock(&core.state).resources.get(old).cloned() else { return Ok(()) };
    let from = ProvRef::from_state(&core.cfg, &inst.provider);
    let from = from.map_or_else(|| inst.provider.clone(), |p| p.addr.to_string());
    if from == to.addr.to_string() && old.res.ty == new.res.ty {
        return Ok(());
    }
    let prov = core.provider(&to)?;
    if !prov.moves {
        core.report(Diag::error("Unsupported `moved` across resource types", format!("The provider {} does not support moved operations across resource types and providers.", go_quote(&to.addr.to_string()))).at(s.range));
        return Err(());
    }
    let schema = core.schema(&prov, &new.res, None)?;
    let Some(o) = &inst.current else { return Ok(()) };
    let r = prov.take_over(&from, &old.res.ty, o, &new.res.ty, &schema);
    if core.report_bare(r.diags) {
        return Err(());
    }
    let Some(v) = r.state.filter(|v| !v.is_null()) else {
        core.report(Diag::error("Provider returned invalid value", format!("The provider returned an invalid value during an across type move operation to {new}. This is a bug in the relevant provider; Please report it.")).at(s.range));
        return Err(());
    };
    if !v.wholly_known() {
        core.report(Diag::error("Provider returned invalid value", format!("The provider {} returned an invalid value during an across type move operation: The returned state contains unknown values. This is a bug in the relevant provider; Please report it.", to.state_string(&core.cfg))).at(s.range));
        return Err(());
    }
    let next = crate::state::Obj { tainted: o.tainted, identity: prov.keep_id(&new.res.ty, r.identity.as_ref()), ..crate::plan::store(&v, &schema, r.private, o.deps.clone(), o.cbd) };
    if let Some(i) = lock(&core.state).resources.get_mut(old) {
        i.current = Some(next);
        i.provider = to.state_string(&core.cfg);
    }
    Ok(())
}

/// Objects that moved need both of their addresses to be planned.
fn targeted(core: &Core) {
    let targets = &core.opts.targets;
    if targets.is_empty() {
        return;
    }
    let left: BTreeSet<&Addr> = core.moves.iter().flat_map(|(to, from)| [from, to]).filter(|a| !targets.iter().any(|t| t.covers(a))).collect();
    let mut names: Vec<String> = left.into_iter().map(|a| format!("\n  -target={}", go_quote(&Addr { key: Key::None, ..a.clone() }.to_string()))).collect();
    names.dedup();
    if !names.is_empty() {
        core.report(Diag::error("Moved resource instances excluded by targeting", format!("Resource instances in your current state have moved to new addresses in the latest configuration. Terraform must include those resource instances while planning in order to ensure a correct result, but your -target=... options do not fully cover all of those resource instances.\n\nTo create a valid plan, either remove your -target=... options altogether or add the following additional target options:{}\n\nNote that adding these options may include further additional resource instances in your plan, in order to respect object dependencies.", names.concat())));
    }
}

/// Checks the statements against what is declared now that all instances are
/// known. Any problem replaces whatever else went wrong; returns whether
/// there was one.
pub fn validate(core: &Core, before: usize) -> bool {
    let (all, _) = statements(&core.cfg);
    let mut bad = Diags::new();
    let mut from: BTreeMap<(String, bool), (String, Range)> = BTreeMap::new();
    let mut to = from.clone();
    for s in &all {
        let insts = quietly(core, || core.instances(s.m));
        for (base, _) in insts.iter().flat_map(|i| i.iter()) {
            let (f, t) = (s.text(base, &s.from), s.text(base, &s.to));
            let (noun, short) = s.kind.nouns();
            if f == t {
                bad.push(Diag::error("Redundant move statement", format!("This statement declares a move from {f} to the same address, which is the same as not declaring this move at all.")).at(s.range));
                continue;
            }
            if let Some(at) = declared(core, s, base) {
                bad.push(Diag::error("Moved object still exists", format!("This statement declares a move from {f}, but that {noun} is still declared at {}.\n\nChange your configuration so that this {short} will be declared as {t} instead.", place(at))).at(s.range));
            }
            let whole = matches!(s.kind, Kind::Call | Kind::Resource);
            match from.get(&(f.clone(), whole)) {
                Some((other, at)) if *other != t => bad.push(Diag::error("Ambiguous move statements", format!("A statement at {} declared that {f} moved to {other}, but this statement instead declares that it moved to {t}.\n\nEach {noun} can move to only one destination {short}.", place(*at))).at(s.range)),
                Some(_) => {}
                None => drop(from.insert((f.clone(), whole), (t.clone(), s.range))),
            }
            match to.get(&(t.clone(), whole)) {
                Some((other, at)) if *other != f => bad.push(Diag::error("Ambiguous move statements", format!("A statement at {} declared that {other} moved to {t}, but this statement instead declares that {f} moved there.\n\nEach {noun} can have moved from only one source {short}.", place(*at))).at(s.range)),
                Some(_) => {}
                None => drop(to.insert((t, whole), (f, s.range))),
            }
        }
    }
    if bad.is_empty() {
        for c in cycles(&waits(&all)) {
            let mut lines: Vec<String> = c.into_iter().map(|i| {
                let s = &all[i];
                let star = |e: &End| {
                    let own: String = s.path.iter().map(|n| format!("module.{n}[*].")).collect();
                    own + &s.text(&Vec::new(), e) + if matches!(s.kind, Kind::Call | Kind::Resource) { "[*]" } else { "" }
                };
                format!("\n  - {}: {} → {}", place(s.range), star(&s.from), star(&s.to))
            }).collect();
            lines.sort();
            bad.push(Diag::error("Cyclic dependency in move statements", format!("The following chained move statements form a cycle, and so there is no final location to move objects to:{}\n\nA chain of move statements must end with an address that doesn't appear in any other statements, and which typically also refers to an object still declared in the configuration.", lines.concat())));
        }
    }
    if !bad.is_empty() {
        lock(&core.diags).truncate(before);
        core.report_all(bad);
        return true;
    }
    if !core.blocked.is_empty() && !core.failed() {
        let items: String = core.blocked.iter().map(|(a, b)| format!("\n  - {a} could not move to {b}")).collect();
        core.report(Diag::warning("Unresolved resource instance address changes", format!("Terraform tried to adjust resource instance addresses in the prior state based on change information recorded in the configuration, but some adjustments did not succeed due to existing objects already at the intended addresses:{items}\n\nTerraform has planned to destroy these objects. If Terraform's proposed changes aren't appropriate, you must first resolve the conflicts using the \"terraform state\" subcommands and then create a new plan.")));
    }
    false
}

/// Runs something whose problems are known already.
fn quietly<T>(core: &Core, f: impl FnOnce() -> Result<T, ()>) -> Option<T> {
    let n = lock(&core.diags).len();
    let r = f();
    lock(&core.diags).truncate(n);
    r.ok()
}

/// Where the object a statement moves away from is still declared.
fn declared(core: &Core, s: &Stmt, base: &ModPath) -> Option<Range> {
    let path: ModPath = base.iter().chain(&s.from.module).cloned().collect();
    let has = |p: &ModPath| {
        let m = core.module_of(p)?;
        let l = quietly(core, || core.instances(m))?;
        l.iter().any(|(q, _)| q == p).then_some(m)
    };
    let Some((r, key)) = &s.from.res else {
        let (name, outer) = path.split_last().map(|(l, o)| (&l.0, o.to_vec()))?;
        let c = core.cfg.modules[has(&outer)?].calls.get(name)?;
        if s.kind == Kind::Call {
            return Some(c.range);
        }
        has(&path)?;
        return Some(c.for_each.as_ref().or(c.count.as_ref()).map_or(c.range, |e| e.r));
    };
    let m = has(&path)?;
    let res = core.cfg.modules[m].resources.get(r)?;
    if s.kind == Kind::Resource {
        return Some(res.range);
    }
    let rep = Default::default();
    let keys = quietly(core, || core.expand(res.count.as_ref(), res.for_each.as_ref(), &core.scope(m, &path, &rep)))?;
    keys.iter().any(|(k, _)| k == key).then(|| res.for_each.as_ref().or(res.count.as_ref()).map_or(res.range, |e| e.r))
}

/// Reports `removed` blocks for things that are still there.
pub fn check_removed(core: &Core) {
    for (t, _, _) in removals(&core.cfg) {
        let Some(m) = core.module_of(&t.module) else { continue };
        let name = mod_str(&t.module);
        match &t.res {
            Some((r, _)) => {
                if let Some(x) = core.cfg.modules[m].resources.get(r) {
                    core.report(Diag::error("Removed resource still exists", format!("This statement declares that {name}{}{r} was removed, but it is still declared in configuration.", if name.is_empty() { "" } else { "." })).at(x.range));
                }
            }
            None => {
                let md = &core.cfg.modules[m];
                let call = md.parent.zip(md.path.last()).and_then(|(p, n)| core.cfg.modules[p].calls.get(n));
                if let Some(c) = call {
                    core.report(Diag::error("Removed module still exists", format!("This statement declares that {name} was removed, but it is still declared in configuration.")).at(c.range));
                }
            }
        }
    }
}

/// All `removed` blocks by absolute address with their module; one closer to
/// the root wins over others for the same address.
fn removals(cfg: &Config) -> Vec<(Target, usize, &crate::config::Removed)> {
    let mut out: Vec<(Target, usize, &crate::config::Removed)> = Vec::new();
    let mut order: Vec<usize> = (0..cfg.modules.len()).collect();
    order.sort_by_key(|m| cfg.modules[*m].path.len());
    for m in order {
        let md = &cfg.modules[m];
        for r in &md.removed {
            let Ok(mut t) = Target::parse(&r.from) else { continue };
            t.module = md.path.iter().map(|n| (n.clone(), Key::None)).chain(t.module).collect();
            if !out.iter().any(|(o, _, _)| *o == t) {
                out.push((t, m, r));
            }
        }
    }
    out
}

/// Whether an object is to be left alone when it goes from the state.
pub fn forgotten(core: &Core, a: &Addr) -> bool {
    removals(&core.cfg).iter().any(|(t, _, r)| !r.destroy && t.covers(a))
}

/// Provisioners a `removed` block still asks to run, with the module of it.
pub fn farewell(core: &Core, a: &Addr) -> Option<(usize, Resource)> {
    let all = removals(&core.cfg);
    let (_, m, r) = all.iter().find(|(t, _, r)| !r.provisioners.is_empty() && t.res.is_some() && t.covers(a))?;
    Some((*m, Resource { provisioners: r.provisioners.clone(), ..Resource::bare(r.range) }))
}

/// Prepares the state for planning; the phase stays what it was before.
pub fn prepare(core: &mut Core) {
    let before = core.phase();
    core.enter(Phase::Validate);
    apply(core);
    core.enter(before);
}
