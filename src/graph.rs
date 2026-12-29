//! Dependencies between configuration objects, and a parallel walk over them.

use crate::config::{local_provider, Config, ResKey, Validation};
use crate::decode::{exprs, names};
use crate::diag::{Diag, Diags};
use crate::hcl::{Expr, Step};
use crate::registry::ProviderAddr;
use crate::value::Str;
use std::collections::{BTreeSet, HashMap, VecDeque};
use std::sync::{Condvar, Mutex};

pub type ProvKey = (Str, Option<Str>);

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Node {
    Res(usize, ResKey),
    Var(usize, Str),
    Local(usize, Str),
    Out(usize, Str),
    Eph(usize, (Str, Str)),
    /// The set of instances of a module.
    Expand(usize),
    Prov(usize, ProvKey),
}

/// The configuration block that a provider reference resolves to.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProvRef {
    pub module: usize,
    pub key: ProvKey,
    pub addr: ProviderAddr,
    /// Which instance of a configuration with `for_each`.
    pub inst: Option<Str>,
}

pub fn provider_ref(cfg: &Config, mut m: usize, mut key: ProvKey) -> ProvRef {
    let addr = cfg.modules[m].provider_addr(&key.0);
    loop {
        let md = &cfg.modules[m];
        let call = md.parent.and_then(|p| Some((p, cfg.modules[p].calls.get(md.path.last()?)?)));
        match call {
            Some((p, c)) if c.providers.contains_key(&key) => {
                key = c.providers[&key].clone();
                m = p;
            }
            Some((p, _)) if !md.providers.contains_key(&key) && key.1.is_none() => {
                let pm = &cfg.modules[p];
                let same = pm.required.iter().find(|(_, (a, _))| *a == addr).map(|(l, _)| l.clone());
                key.0 = same.or_else(|| pm.providers.keys().map(|k| &k.0).find(|l| pm.provider_addr(l) == addr).cloned()).unwrap_or(addr.name.as_str().into());
                m = p;
            }
            _ => return ProvRef { module: m, key, addr, inst: None },
        }
    }
}

/// The provider of a resource that may have no configuration yet.
pub fn resource_provider_of(cfg: &Config, m: usize, k: &ResKey, given: Option<&ProvKey>) -> ProvRef {
    if cfg.modules[m].resources.contains_key(k) {
        return resource_provider(cfg, m, k);
    }
    provider_ref(cfg, m, given.cloned().unwrap_or_else(|| (k.ty.split('_').next().unwrap_or("").into(), None)))
}

pub fn resource_provider(cfg: &Config, m: usize, k: &ResKey) -> ProvRef {
    let r = &cfg.modules[m].resources[k];
    let alias = r.provider.as_ref().and_then(|p| p.1.clone());
    provider_ref(cfg, m, (local_provider(k, r), alias))
}

impl ProvRef {
    pub fn state_string(&self, cfg: &Config) -> String {
        let m = cfg.modules[self.module].path_str();
        let alias = self.key.1.as_ref().map_or(String::new(), |a| format!(".{a}"));
        let inst = self.inst.as_ref().map_or(String::new(), |i| format!("[{}]", crate::value::go_quote(i)));
        format!("{m}{}provider[\"{}\"]{alias}{inst}", if m.is_empty() { "" } else { "." }, self.addr)
    }

    /// Finds the configuration for a provider recorded in the state.
    pub fn from_state(cfg: &Config, s: &str) -> Option<ProvRef> {
        let at = s.find("provider[\"")?;
        let (addr, rest) = s[at + 10..].split_once("\"]")?;
        let addr = ProviderAddr::parse(addr).ok()?;
        let (rest, inst) = match rest.split_once('[') {
            Some((alias, key)) => (alias, Some(Str::from(crate::json::Json::parse(key.strip_suffix(']')?).ok()?.as_str()?))),
            None => (rest, None),
        };
        let alias = rest.strip_prefix('.').map(Str::from);
        let path = s[..at].trim_end_matches('.');
        let find = |m: usize| {
            let md = &cfg.modules[m];
            md.providers.keys().find(|(l, a)| *a == alias && md.provider_addr(l) == addr).cloned()
        };
        let own = cfg.modules.iter().position(|m| m.path_str() == path);
        let (module, key) = own.and_then(|m| Some((m, find(m)?))).or_else(|| Some((0, find(0)?)))
            .unwrap_or((0, (addr.name.as_str().into(), None)));
        Some(ProvRef { module, key, addr, inst })
    }

    /// Whether the state names an aliased configuration its module no longer has.
    pub fn lost_alias(&self, cfg: &Config, recorded: &str) -> bool {
        let Some(at) = recorded.find("provider[\"") else { return false };
        let Some((_, rest)) = recorded[at + 10..].split_once("\"]") else { return false };
        let Some(alias) = rest.strip_prefix('.').map(|a| a.split('[').next().unwrap_or(a)) else { return false };
        let path = recorded[..at].trim_end_matches('.');
        !cfg.modules.iter().filter(|m| m.path_str() == path).any(|m| m.providers.keys().any(|(l, a)| a.as_deref() == Some(alias) && m.provider_addr(l) == self.addr))
    }
}

#[derive(Default, Debug)]
pub struct Graph {
    pub res: Vec<(usize, ResKey)>,
    pub index: HashMap<(usize, ResKey), usize>,
    /// Resources each action refers to.
    pub actions: HashMap<(usize, crate::config::ActionKey), Vec<usize>>,
    /// Nearest resources each resource depends on.
    pub direct: Vec<Vec<usize>>,
    /// Every resource it depends on, however indirectly.
    pub all: Vec<BTreeSet<usize>>,
    /// Resources that must settle before a data source is read.
    pub explicit: Vec<BTreeSet<usize>>,
}

/// Objects a reference points at; `deep` includes everything in a module.
fn targets(cfg: &Config, m: usize, root: &Str, steps: &[Step], deep: bool, out: &mut Vec<Node>) {
    let md = &cfg.modules[m];
    let n = names(steps);
    match (&**root, n.first()) {
        ("var", Some(v)) if md.vars.contains_key(*v) => out.push(Node::Var(m, (*v).clone())),
        ("local", Some(v)) if md.locals.contains_key(*v) => out.push(Node::Local(m, (*v).clone())),
        ("module", Some(v)) => {
            let Some(c) = md.calls.get(*v) else { return };
            out.push(Node::Expand(c.child));
            // Look past one index for the output name.
            let named = steps.iter().skip(1).filter_map(|s| match s { Step::Attr(n, _) => Some(n), _ => None }).next();
            match named.filter(|_| !deep || steps.len() > 1).filter(|n| cfg.modules[c.child].outputs.contains_key(*n)) {
                Some(o) => out.push(Node::Out(c.child, o.clone())),
                None => out.extend(cfg.modules[c.child].outputs.keys().map(|o| Node::Out(c.child, o.clone()))),
            }
            if deep && steps.len() == 1 {
                let base = &cfg.modules[c.child].path;
                for (i, x) in cfg.modules.iter().enumerate().filter(|(_, x)| x.path.starts_with(base)) {
                    out.extend(x.resources.keys().map(|k| Node::Res(i, k.clone())));
                }
            }
        }
        ("ephemeral", Some(ty)) => {
            let k = n.get(1).map(|name| ((*ty).clone(), (*name).clone()));
            out.extend(k.filter(|k| md.ephemerals.contains_key(k)).map(|k| Node::Eph(m, k)));
        }
        ("data", Some(ty)) => {
            if let Some(name) = n.get(1) {
                resource(cfg, m, true, ty, name, out);
            }
        }
        ("resource", Some(ty)) => {
            if let Some(name) = n.get(1) {
                resource(cfg, m, false, ty, name, out);
            }
        }
        (ty, Some(name)) => resource(cfg, m, false, &ty.into(), name, out),
        _ => {}
    }
}

fn resource(cfg: &Config, m: usize, data: bool, ty: &Str, name: &Str, out: &mut Vec<Node>) {
    let k = ResKey { data, ty: ty.clone(), name: name.clone() };
    if cfg.modules[m].resources.contains_key(&k) {
        out.push(Node::Res(m, k));
    }
}

/// Every resource block that `from` depends on, however indirectly.
pub fn behind(cfg: &Config, from: Node) -> Vec<(usize, ResKey)> {
    let (mut seen, mut todo, mut out) = (std::collections::HashSet::new(), vec![from], Vec::new());
    while let Some(n) = todo.pop() {
        // Naming a whole module means waiting for everything inside it.
        let mut next = edges(cfg, &n);
        match &n {
            Node::Out(m, o) => expr_nodes(cfg, *m, &cfg.modules[*m].outputs[o].expr, &[], true, &mut next),
            Node::Local(m, l) => expr_nodes(cfg, *m, &cfg.modules[*m].locals[l].expr, &[], true, &mut next),
            _ => {}
        }
        for d in next {
            if seen.insert(d.clone()) {
                if let Node::Res(m, k) = &d {
                    out.push((*m, k.clone()));
                }
                todo.push(d);
            }
        }
    }
    out
}

/// The root variables that `from` depends on, however indirectly.
pub fn inputs_behind(cfg: &Config, from: Node) -> Vec<Str> {
    let (mut seen, mut todo, mut out) = (std::collections::HashSet::new(), vec![from], Vec::new());
    while let Some(n) = todo.pop() {
        for d in edges(cfg, &n) {
            if seen.insert(d.clone()) {
                if let Node::Var(0, v) = &d {
                    out.push(v.clone());
                }
                todo.push(d);
            }
        }
    }
    out
}

pub fn expr_nodes(cfg: &Config, m: usize, e: &Expr, bound: &[Str], deep: bool, out: &mut Vec<Node>) {
    e.refs(&mut |root, steps, _| {
        if !bound.contains(root) {
            targets(cfg, m, root, steps, deep, out);
        }
    });
}

fn edges(cfg: &Config, n: &Node) -> Vec<Node> {
    let mut out = Vec::new();
    let md = |m: usize| &cfg.modules[m];
    let add = |m: usize, es: &mut dyn Iterator<Item = &Expr>, deep: bool, out: &mut Vec<Node>| es.for_each(|e| expr_nodes(cfg, m, e, &[], deep, out));
    let conds = |v: &'_ [Validation]| v.iter().flat_map(|v| [v.cond.clone(), v.message.clone()]).collect::<Vec<_>>();
    let expand = |m: usize| (m > 0).then_some(Node::Expand(m));
    match n {
        Node::Var(m, v) => {
            if let Some(p) = md(*m).parent {
                let call = md(*m).path.last().and_then(|n| md(p).calls.get(n));
                add(p, &mut call.iter().flat_map(|c| &c.args).filter(|a| a.name == *v).map(|a| &a.expr), false, &mut out);
            }
            add(*m, &mut conds(&md(*m).vars[v].validations).iter(), false, &mut out);
            out.retain(|x| x != n);
            out.extend(expand(*m));
        }
        Node::Local(m, l) => add(*m, &mut std::iter::once(&md(*m).locals[l].expr), false, &mut out),
        Node::Out(m, o) => {
            let o = &md(*m).outputs[o];
            add(*m, &mut std::iter::once(&o.expr), false, &mut out);
            add(*m, &mut conds(&o.preconditions).iter(), false, &mut out);
            add(*m, &mut o.depends_on.iter(), true, &mut out);
            out.extend(expand(*m));
        }
        Node::Expand(m) => {
            if let (Some(p), Some(n)) = (md(*m).parent, md(*m).path.last()) {
                let c = &md(p).calls[n];
                add(p, &mut c.count.iter().chain(&c.for_each).chain(c.provider_keys.values()), false, &mut out);
                add(p, &mut c.depends_on.iter(), true, &mut out);
                out.extend(expand(p));
            }
        }
        Node::Prov(m, k) => {
            if let Some(p) = md(*m).providers.get(k).filter(|p| !p.test) {
                exprs(&p.body, &mut Vec::new(), &mut |e, b| expr_nodes(cfg, *m, e, b, false, &mut out));
                add(*m, &mut p.for_each.iter(), false, &mut out);
            }
        }
        Node::Eph(..) => {}
        Node::Res(m, k) => {
            let r = &md(*m).resources[k];
            exprs(&r.body, &mut Vec::new(), &mut |e, b| expr_nodes(cfg, *m, e, b, false, &mut out));
            for p in &r.provisioners {
                exprs(&p.body, &mut Vec::new(), &mut |e, b| expr_nodes(cfg, *m, e, b, false, &mut out));
            }
            add(*m, &mut r.count.iter().chain(&r.for_each).chain(&r.enabled).chain(&r.triggered_by).chain(&r.provider_key), false, &mut out);
            add(*m, &mut conds(&r.pre).iter().chain(&conds(&r.post)), false, &mut out);
            add(*m, &mut r.depends_on.iter(), true, &mut out);
            for (from, i) in crate::imports::of(cfg, *m, k) {
                add(from, &mut i.id.iter().chain(&i.identity).chain(&i.for_each), false, &mut out);
                out.extend(expand(from));
            }
            // Triggered actions run as part of the resource itself.
            for a in crate::actions::called(r).iter().filter(|a| md(*m).actions.contains_key(*a)) {
                out.extend(action_edges(cfg, *m, a));
            }
            for t in &r.triggers {
                add(*m, &mut t.cond.iter().chain(&t.actions), false, &mut out);
            }
            out.retain(|x| x != n);
            out.extend(expand(*m));
            let p = resource_provider(cfg, *m, k);
            out.push(Node::Prov(p.module, p.key));
        }
    }
    if let Node::Eph(m, k) = n {
        let r = &md(*m).ephemerals[k];
        exprs(&r.body, &mut Vec::new(), &mut |e, b| expr_nodes(cfg, *m, e, b, false, &mut out));
        add(*m, &mut r.count.iter().chain(&r.for_each).chain(&r.enabled), false, &mut out);
        add(*m, &mut conds(&r.pre).iter().chain(&conds(&r.post)), false, &mut out);
        add(*m, &mut r.depends_on.iter(), true, &mut out);
        out.retain(|x| x != n);
        out.extend(expand(*m));
        let p = crate::ephemeral::eph_provider(cfg, *m, k);
        out.push(Node::Prov(p.module, p.key));
    }
    out.sort();
    out.dedup();
    out
}

fn action_edges(cfg: &Config, m: usize, k: &crate::config::ActionKey) -> Vec<Node> {
    let mut out = Vec::new();
    crate::actions::visit(&cfg.modules[m].actions[k], &mut |e, b| expr_nodes(cfg, m, e, b, false, &mut out));
    let p = crate::actions::provider_of(cfg, m, k);
    out.push(Node::Prov(p.module, p.key));
    out
}

fn node_name(cfg: &Config, n: &Node) -> String {
    let (m, s) = match n {
        Node::Res(m, k) => (*m, k.to_string()),
        Node::Eph(m, (t, n)) => (*m, format!("ephemeral.{t}.{n}")),
        Node::Var(m, v) => (*m, format!("var.{v}")),
        Node::Local(m, v) => (*m, format!("local.{v} (expand)")),
        Node::Out(m, v) => (*m, format!("output.{v} (expand)")),
        Node::Expand(m) => return format!("{} (expand)", cfg.modules[*m].path_str()),
        Node::Prov(m, k) => (*m, format!("provider[\"{}\"]{}", cfg.modules[*m].provider_addr(&k.0), k.1.as_ref().map_or(String::new(), |a| format!(".{a}")))),
    };
    let p = cfg.modules[m].path_str();
    if p.is_empty() { s } else { format!("{p}.{s}") }
}

impl Graph {
    pub fn build(cfg: &Config) -> Result<Graph, Diags> {
        let mut g = Graph::default();
        for (m, md) in cfg.modules.iter().enumerate() {
            for k in md.resources.keys() {
                g.index.insert((m, k.clone()), g.res.len());
                g.res.push((m, k.clone()));
            }
        }
        let mut seen: HashMap<Node, Vec<Node>> = HashMap::new();
        let mut stack = Vec::new();
        let roots = g.res.iter().map(|(m, k)| Node::Res(*m, k.clone())).chain(cfg.modules.iter().enumerate().flat_map(|(m, md)| {
            let l = md.locals.keys().map(move |l| Node::Local(m, l.clone()));
            l.chain(md.outputs.keys().map(move |o| Node::Out(m, o.clone()))).chain(md.vars.keys().map(move |v| Node::Var(m, v.clone()))).chain(md.ephemerals.keys().map(move |k| Node::Eph(m, k.clone())))
        }));
        for r in roots.collect::<Vec<_>>() {
            visit(cfg, r, &mut seen, &mut stack)?;
        }
        g.direct = g.res.iter().map(|(m, k)| g.nearest(&seen, seen[&Node::Res(*m, k.clone())].clone())).collect();
        for (m, md) in cfg.modules.iter().enumerate() {
            for k in md.actions.keys() {
                let e = action_edges(cfg, m, k);
                for n in &e {
                    visit(cfg, n.clone(), &mut seen, &mut stack)?;
                }
                let near = g.nearest(&seen, e);
                g.actions.insert((m, k.clone()), near);
            }
        }
        // Dependencies were checked to be acyclic, so closures can be built
        // in dependency order.
        g.all = vec![BTreeSet::new(); g.res.len()];
        for i in g.order() {
            let mut a: BTreeSet<usize> = g.direct[i].iter().copied().collect();
            for d in &g.direct[i] {
                a.extend(&g.all[*d]);
            }
            g.all[i] = a;
        }
        for (m, k) in &g.res {
            let mut n = Vec::new();
            for e in &cfg.modules[*m].resources[k].depends_on {
                expr_nodes(cfg, *m, e, &[], true, &mut n);
            }
            let mut up = *m;
            while let (Some(p), Some(name)) = (cfg.modules[up].parent, cfg.modules[up].path.last()) {
                for e in &cfg.modules[p].calls[name].depends_on {
                    expr_nodes(cfg, p, e, &[], true, &mut n);
                }
                up = p;
            }
            g.explicit.push(g.nearest(&seen, n).into_iter().flat_map(|i| g.all[i].iter().copied().chain([i])).collect());
        }
        if std::env::var_os("TF_GRAPH_TRACE").is_some_and(|v| !v.is_empty()) {
            for (n, to) in &seen {
                crate::log::event(crate::log::Level::Trace, || {
                    let mut to: Vec<String> = to.iter().map(|d| node_name(cfg, d)).collect();
                    to.sort();
                    format!("graph: {} -> [{}]", node_name(cfg, n), to.join(", "))
                });
            }
        }
        Ok(g)
    }

    fn nearest(&self, edges: &HashMap<Node, Vec<Node>>, mut todo: Vec<Node>) -> Vec<usize> {
        let mut done = BTreeSet::new();
        let mut out = BTreeSet::new();
        while let Some(n) = todo.pop() {
            if let Node::Res(m, k) = &n {
                out.insert(self.index[&(*m, k.clone())]);
            } else if done.insert(n.clone()) {
                todo.extend(edges.get(&n).into_iter().flatten().cloned());
            }
        }
        out.into_iter().collect()
    }

    /// Resource indices, dependencies first.
    fn order(&self) -> Vec<usize> {
        order(&self.direct).unwrap_or_default()
    }
}

fn visit(cfg: &Config, n: Node, seen: &mut HashMap<Node, Vec<Node>>, stack: &mut Vec<Node>) -> Result<(), Diags> {
    if let Some(i) = stack.iter().position(|s| *s == n) {
        let mut names: Vec<String> = stack[i..].iter().map(|n| node_name(cfg, n)).collect();
        names.sort();
        return Err(Diag::error(format!("Cycle:\n  {}", names.join("\n  ")), "").into());
    }
    if seen.contains_key(&n) {
        return Ok(());
    }
    let e = edges(cfg, &n);
    stack.push(n);
    // Evaluation reports values that are defined by themselves.
    let me = stack.last().cloned();
    for d in e.iter().filter(|d| !matches!(d, Node::Local(..)) || me.as_ref() != Some(d)) {
        visit(cfg, d.clone(), seen, stack)?;
    }
    if let Some(n) = stack.pop() {
        seen.insert(n, e);
    }
    Ok(())
}

/// Topological order, or `None` if there is a cycle.
pub fn order(deps: &[Vec<usize>]) -> Option<Vec<usize>> {
    let mut left: Vec<usize> = deps.iter().map(Vec::len).collect();
    let mut users = vec![Vec::new(); deps.len()];
    for (i, d) in deps.iter().enumerate() {
        d.iter().for_each(|d| users[*d].push(i));
    }
    let mut out: Vec<usize> = (0..deps.len()).filter(|i| left[*i] == 0).collect();
    let mut at = 0;
    while at < out.len() {
        for u in &users[out[at]] {
            left[*u] -= 1;
            if left[*u] == 0 {
                out.push(*u);
            }
        }
        at += 1;
    }
    (out.len() == deps.len()).then_some(out)
}

// ---- Parallel walk ----

/// Work on one node: a preparation, independent parts, and a conclusion.
pub trait Walk: Sync {
    type Part: Send + Sync;
    fn prepare(&self, node: usize) -> Result<Vec<Self::Part>, ()>;
    fn run(&self, node: usize, part: &Self::Part) -> bool;
    fn finish(&self, node: usize, ok: bool) -> bool;
}

enum Task<P> {
    Prepare(usize),
    Run(usize, P),
    Finish(usize),
}

struct Sched<P> {
    queue: VecDeque<Task<P>>,
    waiting: Vec<usize>,
    parts: Vec<usize>,
    ok: Vec<bool>,
    left: usize,
}

/// Visits nodes after their dependencies, with bounded parallelism. Nodes
/// whose dependencies failed are skipped. An interruption is for the walk to
/// notice when it runs a node. Returns whether each succeeded.
pub fn walk<W: Walk>(deps: &[Vec<usize>], parallelism: usize, w: &W) -> Vec<bool> {
    let n = deps.len();
    let mut users = vec![Vec::new(); n];
    for (i, d) in deps.iter().enumerate() {
        d.iter().for_each(|d| users[*d].push(i));
    }
    let sched = Mutex::new(Sched {
        queue: (0..n).filter(|i| deps[*i].is_empty()).map(Task::Prepare).collect(),
        waiting: deps.iter().map(Vec::len).collect(),
        parts: vec![0; n],
        ok: vec![true; n],
        left: n,
    });
    let ready = Condvar::new();
    let done = |i: usize, ok: bool| {
        let mut s = sched.lock().unwrap_or_else(|e| e.into_inner());
        s.ok[i] &= ok;
        s.left -= 1;
        for u in &users[i] {
            s.ok[*u] &= s.ok[i];
            s.waiting[*u] -= 1;
            if s.waiting[*u] == 0 {
                s.queue.push_back(Task::Prepare(*u));
            }
        }
        ready.notify_all();
    };
    let worker = || loop {
        let (task, ok) = {
            let mut s = sched.lock().unwrap_or_else(|e| e.into_inner());
            loop {
                if s.left == 0 {
                    return;
                }
                if let Some(t) = s.queue.pop_front() {
                    let (Task::Prepare(i) | Task::Run(i, _) | Task::Finish(i)) = &t;
                    let ok = s.ok[*i];
                    break (t, ok);
                }
                s = ready.wait(s).unwrap_or_else(|e| e.into_inner());
            }
        };
        match task {
            Task::Prepare(i) if !ok => done(i, false),
            Task::Prepare(i) => match w.prepare(i) {
                Err(()) => done(i, false),
                Ok(parts) if parts.is_empty() => done(i, w.finish(i, true)),
                Ok(parts) => {
                    let mut s = sched.lock().unwrap_or_else(|e| e.into_inner());
                    s.parts[i] = parts.len();
                    s.queue.extend(parts.into_iter().map(|p| Task::Run(i, p)));
                    ready.notify_all();
                }
            },
            Task::Run(i, p) => {
                let ok = w.run(i, &p);
                let mut s = sched.lock().unwrap_or_else(|e| e.into_inner());
                s.ok[i] &= ok;
                s.parts[i] -= 1;
                if s.parts[i] == 0 {
                    s.queue.push_front(Task::Finish(i));
                    ready.notify_one();
                }
            }
            Task::Finish(i) => done(i, w.finish(i, ok)),
        }
    };
    std::thread::scope(|s| {
        for _ in 0..parallelism.max(1) {
            // Stack is reserved rather than committed; deep expressions use it.
            let t = std::thread::Builder::new().stack_size(32 << 20).spawn_scoped(s, worker);
            t.expect("cannot start worker thread");
        }
    });
    sched.into_inner().unwrap_or_else(|e| e.into_inner()).ok
}

#[cfg(test)]
mod tests {
    use super::*;

    struct T(Mutex<Vec<String>>);

    impl Walk for T {
        type Part = usize;
        fn prepare(&self, n: usize) -> Result<Vec<usize>, ()> {
            Ok((0..n).collect())
        }
        fn run(&self, n: usize, p: &usize) -> bool {
            self.0.lock().unwrap().push(format!("{n}.{p}"));
            n != 2
        }
        fn finish(&self, n: usize, ok: bool) -> bool {
            self.0.lock().unwrap().push(format!("{n} {ok}"));
            ok
        }
    }

    #[test]
    fn walk_orders_nodes_and_skips_after_failure() {
        let t = T(Mutex::default());
        // 3 -> 2 -> 1 -> 0, with 4 only depending on 1.
        let ok = walk(&[vec![], vec![0], vec![1], vec![2], vec![1]], 4, &t);
        assert_eq!(ok, [true, true, false, false, true]);
        let log = t.0.into_inner().unwrap();
        let at = |s: &str| log.iter().position(|l| l == s).unwrap();
        assert!(at("0 true") < at("1.0") && at("1 true") < at("2.0") && at("2.1") < at("2 false"));
        assert!(!log.iter().any(|l| l.starts_with('3')));
        assert!(order(&[vec![1], vec![0]]).is_none());
    }
}
