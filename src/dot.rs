//! The detailed graph of the steps in an operation, for `terraform graph`.

use crate::actions;
use crate::config::{Check, Config, Output, ResKey, Validation};
use crate::core::Change;
use crate::decode::exprs;
use crate::diag::{Diag, Diags};
use crate::graph::{resource_provider, ProvRef};
use crate::hcl::{Expr, Step};
use crate::render::Action;
use crate::state::{Addr, Key, State};
use crate::value::{go_quote, Str};
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Plan,
    PlanDestroy,
    Apply,
    ApplyDestroy,
}

/// The planned changes that an apply graph is about.
pub type Changes = BTreeMap<(Addr, Option<String>), Change>;

#[derive(Default)]
struct Node {
    name: String,
    /// Label and shape; nodes without them are only drawn as ends of edges.
    look: Option<(String, &'static str)>,
    /// Drawn only with `-verbose`.
    quiet: bool,
    module: Option<Vec<Str>>,
    creates: Option<Addr>,
    destroys: Option<Addr>,
    /// An object set aside, and whether an earlier run left it behind.
    deposed: Option<bool>,
    cbd: bool,
    deps: Vec<String>,
    provider: Option<String>,
    /// Whether it can refer to other objects.
    refers: bool,
    /// Kept when a graph for destroying is reduced to what it needs.
    lasting: bool,
    ephemeral: bool,
}

type RefKey = (usize, String);

/// The configuration that decides what a node refers to.
#[derive(Clone)]
enum What<'a> {
    Nothing,
    Resource(usize, &'a ResKey),
    Ephemeral(usize, &'a (Str, Str)),
    Action(usize, &'a (Str, Str)),
    /// An argument of a module call.
    Input(usize, &'a Str),
    Conditions(usize, &'a [Validation]),
    Local(usize, &'a Expr),
    Output(usize, &'a Output),
    Check(usize, &'a Check),
    /// The instances of a module.
    Module(usize),
    Provider(ProvRef),
}

struct Builder<'a> {
    cfg: &'a Config,
    nodes: Vec<Node>,
    what: Vec<What<'a>>,
    to: Vec<BTreeSet<usize>>,
    named: HashMap<RefKey, Vec<usize>>,
    providers: BTreeMap<String, usize>,
}

/// A set of node numbers.
#[derive(Clone)]
struct Bits(Vec<u64>);

impl Bits {
    fn new(n: usize) -> Bits {
        Bits(vec![0; n.div_ceil(64)])
    }
    fn has(&self, i: usize) -> bool {
        self.0[i / 64] >> (i % 64) & 1 == 1
    }
    /// Adds an element, reporting whether it was missing.
    fn add(&mut self, i: usize) -> bool {
        let new = !self.has(i);
        self.0[i / 64] |= 1 << (i % 64);
        new
    }
    fn join(&mut self, o: &Bits) {
        self.0.iter_mut().zip(&o.0).for_each(|(a, b)| *a |= b);
    }
}

fn within(path: &str, s: &str) -> String {
    if path.is_empty() { s.into() } else { format!("{path}.{s}") }
}

fn key_text(s: &Step) -> Option<String> {
    match s {
        Step::Index(v, _) => crate::plan::to_key(v).map(|k| k.to_string()),
        Step::Attr(..) => None,
    }
}

/// Names under which a reference looks for its target, best first.
fn keys(root: &str, steps: &[Step]) -> Vec<String> {
    let attr = |i: usize| match steps.get(i) {
        Some(Step::Attr(n, _)) => Some(&**n),
        _ => None,
    };
    let (start, prefix) = match root {
        "var" | "local" => return attr(0).map(|n| format!("{root}.{n}")).into_iter().collect(),
        "module" => {
            let Some(n) = attr(0) else { return Vec::new() };
            let call = format!("module.{n}");
            let keyed = steps.get(1).and_then(key_text).is_some();
            return match attr(1 + keyed as usize) {
                Some(o) if keyed => vec![format!("{call}.{o}"), call],
                Some(o) => vec![format!("{call}.{o}")],
                None => vec![call],
            };
        }
        "each" | "count" | "self" | "path" | "terraform" | "caller" => return Vec::new(),
        "resource" => (0, String::new()),
        "data" | "ephemeral" | "action" => (0, format!("{root}.")),
        _ => {
            let Some(n) = attr(0) else { return Vec::new() };
            let base = format!("{root}.{n}");
            let own = steps.get(1).and_then(key_text).map(|k| format!("{base}{k}"));
            return own.into_iter().chain([base]).collect();
        }
    };
    let (Some(t), Some(n)) = (attr(start), attr(start + 1)) else { return Vec::new() };
    let base = format!("{prefix}{t}.{n}");
    let own = steps.get(start + 2).and_then(key_text).map(|k| format!("{base}{k}"));
    own.into_iter().chain([base]).collect()
}

fn plain(a: &Addr) -> Vec<Str> {
    a.module.iter().map(|m| m.0.clone()).collect()
}

/// Objects of the same module that belong to different instances of it.
fn apart(a: &Node, b: &Node) -> bool {
    let own = |n: &Node| n.creates.clone().or(n.destroys.clone());
    match (own(a), own(b)) {
        (Some(a), Some(b)) => !a.module.is_empty() && plain(&a) == plain(&b) && a.module != b.module,
        _ => false,
    }
}

impl<'a> Builder<'a> {
    fn add(&mut self, n: Node, what: What<'a>) -> usize {
        self.nodes.push(n);
        self.what.push(what);
        self.to.push(BTreeSet::new());
        self.nodes.len() - 1
    }

    fn name(&mut self, m: usize, key: impl Into<String>, i: usize) {
        self.named.entry((m, key.into())).or_default().push(i);
    }

    fn link(&mut self, a: usize, b: usize) {
        if a != b {
            self.to[a].insert(b);
        }
    }

    fn path(&self, m: usize) -> String {
        self.cfg.modules[m].path_str()
    }

    fn module(&self, m: usize) -> Option<Vec<Str>> {
        Some(self.cfg.modules[m].path.clone())
    }

    fn refer(&mut self, i: usize, m: usize, root: &Str, steps: &[Step]) {
        if let Some(found) = keys(root, steps).into_iter().find_map(|k| self.named.get(&(m, k))).cloned() {
            for t in found {
                if !apart(&self.nodes[i], &self.nodes[t]) {
                    self.link(i, t);
                }
            }
        }
    }

    fn expr(&mut self, i: usize, m: usize, e: &Expr, bound: &[Str]) {
        e.refs(&mut |root, steps, _| {
            if !bound.contains(root) {
                self.refer(i, m, root, steps);
            }
        });
    }

    fn conditions(&mut self, i: usize, m: usize, v: &[Validation]) {
        for v in v {
            self.expr(i, m, &v.cond, &[]);
            self.expr(i, m, &v.message, &[]);
        }
    }

    fn body(&mut self, i: usize, m: usize, b: &crate::hcl::Body) {
        exprs(b, &mut Vec::new(), &mut |e, bound| self.expr(i, m, e, bound));
    }

    /// Everything the configuration of a resource mentions.
    fn resource_refs(&mut self, i: usize, m: usize, r: &'a crate::config::Resource) {
        self.body(i, m, &r.body);
        for e in r.count.iter().chain(&r.for_each).chain(&r.enabled).chain(&r.depends_on).chain(&r.triggered_by) {
            self.expr(i, m, e, &[]);
        }
        self.conditions(i, m, &r.pre);
        self.conditions(i, m, &r.post);
        for p in r.provisioners.iter().filter(|p| !p.on_destroy) {
            self.body(i, m, &p.body);
            if let Some((c, _)) = &p.conn {
                self.body(i, m, c);
            }
        }
        for t in &r.triggers {
            for e in t.cond.iter().chain(&t.actions) {
                self.expr(i, m, e, &[]);
            }
        }
    }

    fn provider(&mut self, p: ProvRef) -> String {
        let name = p.state_string(self.cfg);
        if !self.providers.contains_key(&name) {
            let i = self.add(Node { name: name.clone(), look: Some((name.clone(), "diamond")), module: self.module(p.module), refers: true, ..Default::default() }, What::Provider(p));
            self.providers.insert(name.clone(), i);
        }
        name
    }

    fn consume(&mut self, i: usize, p: ProvRef) {
        let name = self.provider(p);
        let at = self.providers[&name];
        self.link(i, at);
        self.nodes[i].provider = Some(name);
    }

    fn find_module(&self, a: &Addr) -> Option<usize> {
        let p = plain(a);
        self.cfg.modules.iter().position(|m| m.path == p)
    }

    /// The nodes that can be reached from each node.
    fn closure(&self) -> Vec<Bits> {
        let n = self.nodes.len();
        let mut out = vec![Bits::new(n); n];
        let mut state = vec![0u8; n];
        for start in 0..n {
            if state[start] != 0 {
                continue;
            }
            let mut stack = vec![(start, false)];
            while let Some((i, done)) = stack.pop() {
                if done {
                    let mut b = std::mem::replace(&mut out[i], Bits::new(0));
                    for &t in &self.to[i] {
                        b.add(t);
                        b.join(&out[t]);
                    }
                    out[i] = b;
                    state[i] = 2;
                } else if state[i] == 0 {
                    state[i] = 1;
                    stack.push((i, true));
                    stack.extend(self.to[i].iter().filter(|t| state[**t] == 0).map(|t| (*t, false)));
                }
            }
        }
        out
    }

    /// Everything that can be reached from one node, by a direct walk.
    fn reach(&self, from: impl IntoIterator<Item = usize>, edges: &[BTreeSet<usize>]) -> Bits {
        let mut seen = Bits::new(self.nodes.len());
        let mut todo: Vec<usize> = from.into_iter().collect();
        while let Some(i) = todo.pop() {
            for &t in &edges[i] {
                if seen.add(t) {
                    todo.push(t);
                }
            }
        }
        seen
    }

    fn users(&self) -> Vec<BTreeSet<usize>> {
        let mut out = vec![BTreeSet::new(); self.nodes.len()];
        for (i, t) in self.to.iter().enumerate() {
            t.iter().for_each(|t| {
                out[*t].insert(i);
            });
        }
        out
    }

    /// Adds the objects that the configuration declares.
    fn declared(&mut self, kind: Kind) {
        let cfg = self.cfg;
        for (m, md) in cfg.modules.iter().enumerate() {
            let path = self.path(m);
            let expand = |key: &str, boxed: bool| {
                let a = within(&path, key);
                Node { name: format!("{a} (expand)"), look: boxed.then_some((a, "box")), module: Some(md.path.clone()), refers: true, ..Default::default() }
            };
            for k in md.resources.keys() {
                let key = k.to_string();
                let i = self.add(expand(&key, true), What::Resource(m, k));
                self.name(m, key, i);
                self.consume(i, resource_provider(cfg, m, k));
            }
            for k in md.ephemerals.keys() {
                let key = format!("ephemeral.{}.{}", k.0, k.1);
                let i = self.add(Node { ephemeral: true, ..expand(&key, true) }, What::Ephemeral(m, k));
                self.name(m, key, i);
                self.consume(i, crate::ephemeral::eph_provider(cfg, m, k));
            }
            for k in md.actions.keys() {
                let key = format!("action.{}.{}", k.0, k.1);
                let i = self.add(Node { name: format!("{} (config)", within(&path, &key)), ..expand(&key, false) }, What::Action(m, k));
                self.name(m, key, i);
                self.consume(i, actions::provider_of(cfg, m, k));
            }
            for (n, v) in &md.vars {
                let key = format!("var.{n}");
                let a = within(&path, &key);
                let i = match md.parent {
                    Some(_) => self.add(expand(&key, false), What::Input(m, n)),
                    None => self.add(Node { name: a.clone(), look: Some((a.clone(), "note")), refers: false, ..expand(&key, false) }, What::Nothing),
                };
                self.name(m, key.clone(), i);
                if !v.validations.is_empty() {
                    let j = self.add(Node { name: format!("{a} (validation)"), ..expand(&key, false) }, What::Conditions(m, &v.validations));
                    self.name(m, key, j);
                    self.link(j, i);
                }
            }
            for (n, x) in &md.locals {
                let key = format!("local.{n}");
                let i = self.add(expand(&key, false), What::Local(m, &x.expr));
                self.name(m, key, i);
            }
            for (n, o) in &md.outputs {
                let i = self.add(Node { lasting: md.parent.is_none(), ..expand(&format!("output.{n}"), false) }, What::Output(m, o));
                if let (Some(p), Some(c)) = (md.parent, md.path.last()) {
                    self.name(p, format!("module.{c}.{n}"), i);
                }
            }
            for c in md.checks.iter().filter(|_| matches!(kind, Kind::Plan | Kind::Apply)) {
                let key = format!("check.{}", c.name);
                let i = self.add(expand(&key, false), What::Check(m, c));
                if kind == Kind::Plan {
                    let r = self.add(Node { name: format!("{} (report)", within(&path, &key)), refers: false, ..expand(&key, false) }, What::Nothing);
                    self.link(i, r);
                    let data = c.data.as_ref().and_then(|d| self.named.get(&(m, d.to_string()))?.first().copied());
                    if let Some(d) = data {
                        self.link(d, r);
                    }
                }
            }
        }
    }

    /// Adds what the configuration of each node refers to.
    fn references(&mut self, kind: Kind) {
        let cfg = self.cfg;
        for i in 0..self.nodes.len() {
            match self.what[i].clone() {
                What::Nothing => {}
                What::Resource(m, k) => {
                    self.resource_refs(i, m, &cfg.modules[m].resources[k]);
                    if matches!(kind, Kind::Plan | Kind::PlanDestroy) {
                        for (from, x) in crate::imports::of(cfg, m, k) {
                            for e in x.id.iter().chain(&x.identity).chain(&x.for_each) {
                                self.expr(i, from, e, &[]);
                            }
                        }
                    }
                }
                What::Ephemeral(m, k) => self.resource_refs(i, m, &cfg.modules[m].ephemerals[k]),
                What::Action(m, k) => actions::visit(&cfg.modules[m].actions[k], &mut |e, bound| self.expr(i, m, e, bound)),
                What::Input(m, n) => {
                    let md = &cfg.modules[m];
                    if let (Some(p), Some(c)) = (md.parent, md.path.last()) {
                        for x in cfg.modules[p].calls[c].args.iter().filter(|x| x.name == *n) {
                            self.expr(i, p, &x.expr, &[]);
                        }
                    }
                }
                What::Conditions(m, v) => self.conditions(i, m, v),
                What::Local(m, e) => self.expr(i, m, e, &[]),
                What::Output(m, o) => {
                    self.expr(i, m, &o.expr, &[]);
                    o.depends_on.iter().for_each(|e| self.expr(i, m, e, &[]));
                    self.conditions(i, m, &o.preconditions);
                }
                What::Check(m, c) => {
                    self.conditions(i, m, &c.asserts);
                    let data = c.data.as_ref().and_then(|d| self.named.get(&(m, d.to_string()))).cloned();
                    data.into_iter().flatten().for_each(|d| self.link(i, d));
                }
                What::Module(m) => {
                    let md = &cfg.modules[m];
                    if let (Some(p), Some(n)) = (md.parent, md.path.last()) {
                        let c = &cfg.modules[p].calls[n];
                        c.count.iter().chain(&c.for_each).chain(&c.depends_on).for_each(|e| self.expr(i, p, e, &[]));
                    }
                }
                What::Provider(p) => {
                    if let Some(c) = cfg.modules[p.module].providers.get(&p.key).filter(|c| !c.test) {
                        self.body(i, p.module, &c.body);
                    }
                }
            }
        }
    }

    /// Opens each module before anything in it and closes it afterwards.
    fn modules(&mut self, state: &State) {
        let cfg = self.cfg;
        let count = self.nodes.len();
        let mut ends: Vec<Option<(usize, usize)>> = vec![None; cfg.modules.len()];
        for (m, md) in cfg.modules.iter().enumerate() {
            let (Some(p), Some(n)) = (md.parent, md.path.last()) else { continue };
            let a = self.path(m);
            let open = self.add(Node { name: format!("{a} (expand)"), refers: true, ..Default::default() }, What::Module(m));
            let close = self.add(Node { name: format!("{a} (close)"), ..Default::default() }, What::Nothing);
            self.link(close, open);
            self.name(p, format!("module.{n}"), close);
            ends[m] = Some((open, close));
            for i in 0..count {
                if self.nodes[i].destroys.is_none() && self.nodes[i].module.as_ref() == Some(&md.path) {
                    self.link(i, open);
                    self.link(close, i);
                }
            }
        }
        for (m, md) in cfg.modules.iter().enumerate() {
            if let (Some((open, close)), Some((above, end))) = (ends[m], md.parent.and_then(|p| ends[p])) {
                self.link(open, above);
                self.link(end, close);
            }
        }
        let known: BTreeSet<&Vec<Str>> = cfg.modules.iter().map(|m| &m.path).collect();
        let gone: BTreeSet<String> = state.resources.keys().filter(|a| !known.contains(&plain(a))).map(|a| plain(a).iter().map(|n| format!("module.{n}")).collect::<Vec<_>>().join(".")).collect();
        for a in gone {
            self.add(Node { name: format!("{a} (close)"), ..Default::default() }, What::Nothing);
        }
    }

    fn object(&mut self, a: &Addr, suffix: &str, provider: &str, n: Node) -> usize {
        let node = Node { name: format!("{a}{suffix}"), look: Some((a.config_str(), "box")), module: Some(plain(a)), destroys: Some(a.clone()), ..n };
        let i = self.add(node, What::Nothing);
        if let Some(p) = ProvRef::from_state(self.cfg, provider) {
            self.consume(i, p);
        }
        i
    }

    /// Adds objects known only from the state.
    fn stored(&mut self, state: &State, kind: Kind) {
        for (a, inst) in &state.resources {
            let known = self.find_module(a).is_some_and(|m| self.cfg.modules[m].resources.contains_key(&a.res));
            if let Some(o) = &inst.current {
                if kind == Kind::PlanDestroy {
                    let i = self.object(a, "", &inst.provider, Node { deps: o.deps.clone(), ..Default::default() });
                    self.nodes[i].name = format!("{} (destroy)", a.config_str());
                } else if !known {
                    self.object(a, " (orphan)", &inst.provider, Node { deps: o.deps.clone(), ..Default::default() });
                }
            }
            for (k, o) in &inst.deposed {
                self.object(a, &format!(" (deposed {k})"), &inst.provider, Node { deps: o.deps.clone(), deposed: Some(true), ..Default::default() });
            }
        }
    }

    /// Adds the objects that a plan changes.
    fn changed(&mut self, state: &State, changes: &Changes) {
        let cfg = self.cfg;
        for ((a, deposed), c) in changes {
            let at = self.find_module(a).and_then(|m| Some((m, cfg.modules[m].resources.get_key_value(&a.res)?)));
            let (update, delete, forget, cbd) = match c.action {
                Action::NoOp => (deposed.is_none() && at.is_some_and(|(_, (_, r))| !r.pre.is_empty() || !r.post.is_empty()), false, false, false),
                Action::Delete => (false, true, false, false),
                Action::Forget => (false, false, true, false),
                Action::DeleteThenCreate => (true, true, false, false),
                Action::CreateThenDelete => (true, true, false, true),
                Action::ForgetThenCreate => (true, false, true, false),
                Action::CreateThenForget => (true, false, true, true),
                Action::Create | Action::Read | Action::Update => (true, false, false, false),
            };
            if update {
                let node = Node { name: a.to_string(), look: Some((a.config_str(), "box")), module: Some(plain(a)), creates: (c.action != Action::NoOp).then(|| a.clone()), refers: true, cbd: cbd || c.cbd, ..Default::default() };
                let i = self.add(node, at.map_or(What::Nothing, |(m, (k, _))| What::Resource(m, k)));
                if let Some((m, (k, _))) = at {
                    let general = self.named.get(&(m, k.to_string())).and_then(|v| v.first().copied());
                    if let Some(g) = general {
                        self.link(i, g);
                    }
                    self.name(m, k.to_string(), i);
                    if a.key != Key::None {
                        self.name(m, format!("{k}{}", a.key), i);
                    }
                    self.consume(i, resource_provider(cfg, m, k));
                }
                self.nodes[i].deps = state.resources.get(a).and_then(|x| x.current.as_ref()).map(|o| o.deps.clone()).unwrap_or_default();
            }
            if delete || forget {
                let inst = state.resources.get(a);
                let old = match deposed {
                    Some(k) => inst.and_then(|x| x.deposed.get(k)),
                    None => inst.and_then(|x| x.current.as_ref()),
                };
                let word = if delete { "destroy" } else { "forget" };
                let suffix = match deposed {
                    Some(k) => format!(" ({word} deposed {k})"),
                    None if cbd => format!(" ({word} deposed {})", self.unused(inst.map(|x| &x.deposed))),
                    None => format!(" ({word})"),
                };
                let n = Node {
                    deps: old.map(|o| o.deps.clone()).unwrap_or_default(),
                    deposed: (cbd || deposed.is_some()).then_some(deposed.is_some()),
                    cbd: if deposed.is_some() { false } else { cbd || old.is_some_and(|o| o.cbd) },
                    ..Default::default()
                };
                self.object(a, &suffix, &c.provider, n);
            }
        }
    }

    /// A key that no object set aside has yet.
    fn unused(&self, taken: Option<&BTreeMap<String, crate::state::Obj>>) -> String {
        let mut n = 0u32;
        loop {
            n = n.wrapping_add(0x9e37_79b9);
            let k = format!("{n:08x}");
            if !taken.is_some_and(|t| t.contains_key(&k)) {
                return k;
            }
        }
    }

    /// Orders creation and destruction by the dependencies in the state.
    fn destruction(&mut self, whole: bool) {
        let mut destroyers: HashMap<Addr, Vec<usize>> = HashMap::new();
        let mut by_config: HashMap<String, Vec<usize>> = HashMap::new();
        let mut creators: HashMap<String, Vec<usize>> = HashMap::new();
        for (i, n) in self.nodes.iter().enumerate() {
            if let Some(a) = &n.destroys {
                destroyers.entry(a.clone()).or_default().push(i);
                by_config.entry(a.config_str()).or_default().push(i);
            } else if let Some(a) = &n.creates {
                creators.entry(a.config_str()).or_default().push(i);
            }
        }
        if destroyers.is_empty() {
            return;
        }
        let mut first = BTreeSet::new();
        for i in 0..self.nodes.len() {
            let Some(a) = self.nodes[i].creates.clone() else { continue };
            for &d in destroyers.get(&a).into_iter().flatten() {
                self.link(i, d);
                if self.nodes[d].deposed.is_none() {
                    first.insert(d);
                }
            }
        }
        for &c in creators.values().flatten() {
            for dep in self.nodes[c].deps.clone() {
                for &d in by_config.get(&dep).into_iter().flatten() {
                    if !apart(&self.nodes[c], &self.nodes[d]) {
                        self.link(c, d);
                    }
                }
            }
        }
        for &d in destroyers.values().flatten() {
            let replaced = self.nodes[d].deposed == Some(false);
            for dep in self.nodes[d].deps.clone() {
                let others = by_config.get(&dep).into_iter().flatten().filter(|o| !(replaced && first.contains(o)));
                for &o in others.chain(creators.get(&dep).into_iter().flatten()) {
                    if apart(&self.nodes[o], &self.nodes[d]) || self.to[o].contains(&d) {
                        continue;
                    }
                    // Between providers such an edge can close a cycle.
                    if !whole && self.nodes[o].provider != self.nodes[d].provider && self.reach([d], &self.to).has(o) {
                        continue;
                    }
                    self.link(o, d);
                }
            }
        }
        let users = self.users();
        for d in (0..self.nodes.len()).filter(|d| self.nodes[*d].deposed == Some(true)) {
            for &u in users[d].iter().filter(|u| self.nodes[**u].creates.is_some()) {
                self.to[u].remove(&d);
            }
        }
    }

    /// Lets replacements exist before the objects they replace are destroyed.
    fn create_first(&mut self) {
        let users = self.users();
        let start: Vec<usize> = (0..self.nodes.len()).filter(|i| self.nodes[*i].destroys.is_some() && self.nodes[*i].cbd).collect();
        let mut set: BTreeSet<usize> = start.iter().copied().collect();
        let after = self.reach(start, &users);
        set.extend((0..self.nodes.len()).filter(|i| after.has(*i) && self.nodes[*i].destroys.is_some() && self.nodes[*i].deposed != Some(true)));
        let mut removed = Vec::new();
        for &d in &set {
            for &u in &users[d] {
                let Some(a) = &self.nodes[u].creates else { continue };
                if Some(a) == self.nodes[d].destroys.as_ref() {
                    if self.nodes[d].deposed.is_some() {
                        self.to[u].remove(&d);
                        self.to[d].insert(u);
                    }
                    continue;
                }
                self.to[u].remove(&d);
                removed.push((u, d));
            }
        }
        let users = self.users();
        let waiting = self.reach(set.iter().copied(), &users);
        let keep: Vec<bool> = removed.iter().map(|(u, d)| waiting.has(*u) && self.reach([*u], &self.to).has(*d)).collect();
        for ((u, d), keep) in removed.into_iter().zip(keep) {
            if keep { self.link(u, d) } else { self.link(d, u) }
        }
    }

    /// Data sources read by checks come after every managed resource.
    fn checks_last(&mut self) {
        let users = self.users();
        let managed = |b: &Self, i: usize| b.nodes[i].creates.as_ref().is_some_and(|a| !a.res.data);
        let nested: Vec<usize> = (0..self.nodes.len()).filter(|i| match (&self.nodes[*i].creates, &self.what[*i]) {
            (Some(a), What::Resource(m, k)) => a.res.data && self.cfg.modules[*m].checks.iter().any(|c| c.data.as_ref() == Some(*k)),
            _ => false,
        }).collect();
        if nested.is_empty() {
            return;
        }
        let leaves: Vec<usize> = (0..self.nodes.len()).filter(|i| managed(self, *i) && !users[*i].iter().any(|u| managed(self, *u))).collect();
        let start = self.add(Node { name: "(execute checks)".into(), ..Default::default() }, What::Nothing);
        nested.into_iter().for_each(|n| self.link(n, start));
        leaves.into_iter().for_each(|l| self.link(start, l));
    }

    /// Drops nodes for which `keep` does not hold.
    fn retain(&mut self, keep: impl Fn(usize) -> bool) {
        let mut at = vec![None; self.nodes.len()];
        let mut n = 0;
        for (i, slot) in at.iter_mut().enumerate() {
            if keep(i) {
                *slot = Some(n);
                n += 1;
            }
        }
        let mut i = 0;
        self.nodes.retain(|_| { i += 1; at[i - 1].is_some() });
        i = 0;
        self.what.retain(|_| { i += 1; at[i - 1].is_some() });
        i = 0;
        self.to.retain(|_| { i += 1; at[i - 1].is_some() });
        for t in &mut self.to {
            *t = t.iter().filter_map(|x| at[*x]).collect();
        }
        self.providers = std::mem::take(&mut self.providers).into_iter().filter_map(|(k, i)| Some((k, at[i]?))).collect();
        self.named.clear();
    }

    /// Closes ephemeral objects and providers after their last use.
    fn closers(&mut self) {
        let users = self.users();
        let ephemeral: Vec<usize> = (0..self.nodes.len()).filter(|i| self.nodes[*i].ephemeral).collect();
        for i in ephemeral {
            let name = self.nodes[i].name.replace(" (expand)", " (close)");
            let c = self.add(Node { name, provider: self.nodes[i].provider.clone(), ..Default::default() }, What::Nothing);
            self.link(c, i);
            let mut seen = BTreeSet::new();
            let mut todo: Vec<usize> = users[i].iter().copied().collect();
            while let Some(u) = todo.pop() {
                if !seen.insert(u) {
                    continue;
                }
                if self.nodes[u].refers && !users[u].iter().any(|x| self.nodes[*x].refers) {
                    self.link(c, u);
                } else {
                    todo.extend(&users[u]);
                }
            }
        }
        for (name, p) in self.providers.clone() {
            let label = format!("{name} (close)");
            let c = self.add(Node { name: label.clone(), look: Some((label, "diamond")), quiet: true, ..Default::default() }, What::Nothing);
            self.link(c, p);
            for i in 0..c {
                if self.nodes[i].provider.as_ref() == Some(&name) {
                    self.link(c, i);
                }
            }
        }
    }

    fn root(&mut self) {
        let users = self.users();
        let r = self.add(Node { name: "root".into(), ..Default::default() }, What::Nothing);
        for (i, u) in users.iter().enumerate() {
            if u.is_empty() {
                self.link(r, i);
            }
        }
    }

    /// Leaves out edges that a longer way already implies.
    fn reduce(&mut self) {
        let all = self.closure();
        for i in 0..self.nodes.len() {
            let t = &self.to[i];
            let next = t.iter().copied().filter(|x| !t.iter().any(|y| y != x && all[*y].has(*x))).collect();
            self.to[i] = next;
        }
    }

    /// Groups of nodes that depend on each other.
    fn cycles(&self) -> Vec<Vec<usize>> {
        let all: Vec<Bits> = (0..self.nodes.len()).map(|i| self.reach([i], &self.to)).collect();
        let mut done: BTreeSet<usize> = BTreeSet::new();
        let mut out = Vec::new();
        for i in (0..self.nodes.len()).filter(|i| all[*i].has(*i)) {
            if !done.contains(&i) {
                let group: Vec<usize> = (0..self.nodes.len()).filter(|j| all[i].has(*j) && all[*j].has(i)).collect();
                done.extend(&group);
                out.push(group);
            }
        }
        out
    }
}

pub struct Detailed<'a> {
    b: Builder<'a>,
    cycles: Vec<Vec<usize>>,
}

/// Builds the graph of an operation.
pub fn build<'a>(cfg: &'a Config, state: &State, kind: Kind, changes: &Changes) -> Detailed<'a> {
    let mut b = Builder { cfg, nodes: Vec::new(), what: Vec::new(), to: Vec::new(), named: HashMap::new(), providers: BTreeMap::new() };
    let applying = matches!(kind, Kind::Apply | Kind::ApplyDestroy);
    b.declared(kind);
    if applying {
        b.changed(state, changes);
    } else {
        b.stored(state, kind);
    }
    for n in state.outputs.keys().filter(|n| !cfg.modules[0].outputs.contains_key(*n)) {
        let name = format!("output.{n} (destroy)");
        b.add(Node { name: name.clone(), look: Some((name, "note")), lasting: true, ..Default::default() }, What::Nothing);
    }
    b.modules(state);
    b.references(kind);
    if kind == Kind::Apply {
        b.checks_last();
    }
    b.destruction(matches!(kind, Kind::PlanDestroy | Kind::ApplyDestroy));
    if applying {
        b.create_first();
    }
    if matches!(kind, Kind::PlanDestroy | Kind::ApplyDestroy) {
        let needed = b.reach((0..b.nodes.len()).filter(|i| b.nodes[*i].destroys.is_some()), &b.to);
        let keep: Vec<bool> = b.nodes.iter().enumerate().map(|(i, n)| n.lasting || n.destroys.is_some() || needed.has(i)).collect();
        b.retain(|i| keep[i]);
    }
    b.closers();
    b.root();
    let cycles = b.cycles();
    if cycles.is_empty() {
        b.reduce();
    }
    Detailed { b, cycles }
}

impl Detailed<'_> {
    pub fn dot(&self, draw_cycles: bool, verbose: bool) -> String {
        let b = &self.b;
        let mut out = String::from("digraph {\n\tcompound = \"true\"\n\tnewrank = \"true\"\n");
        let q = |i: usize| format!("\"[root] {}\"", b.nodes[i].name.replace('"', "\\\""));
        let mut nodes: Vec<(&String, String)> = Vec::new();
        for (i, n) in b.nodes.iter().enumerate().filter(|(_, n)| verbose || !n.quiet) {
            if let Some((label, shape)) = &n.look {
                nodes.push((&n.name, format!("{} [label = {}, shape = \"{shape}\"]", q(i), go_quote(label))));
            }
        }
        nodes.sort();
        let mut edges = BTreeMap::new();
        for (i, t) in b.to.iter().enumerate() {
            for t in t {
                edges.insert((q(i), q(*t)), "");
            }
        }
        for c in self.cycles.iter().filter(|c| draw_cycles && c.len() > 1) {
            for (i, a) in c.iter().enumerate() {
                let z = c[(i + 1) % c.len()];
                if b.nodes[*a].look.is_some() && b.nodes[z].look.is_some() {
                    edges.insert((q(*a), q(z)), " [color = \"red\", penwidth = \"2.0\"]");
                }
            }
        }
        let mut edges: Vec<String> = edges.into_iter().map(|((a, z), s)| format!("{a} -> {z}{s}")).collect();
        edges.sort();
        out += "\tsubgraph \"root\" {\n";
        for l in nodes.iter().map(|n| &n.1).chain(&edges) {
            out += &format!("\t\t{l}\n");
        }
        out += "\t}\n";
        out + "}\n"
    }

    pub fn mermaid(&self, draw_cycles: bool) -> String {
        let b = &self.b;
        let mut order: Vec<usize> = (0..b.nodes.len()).collect();
        order.sort_by(|x, y| b.nodes[*x].name.cmp(&b.nodes[*y].name));
        let mut id = vec![0; order.len()];
        order.iter().enumerate().for_each(|(n, i)| id[*i] = n);
        let mut out = String::from("flowchart LR\n");
        for i in &order {
            out += &format!("n{}[{}]\n", id[*i], label(&b.nodes[*i].name));
        }
        let turning: BTreeSet<(usize, usize)> = self.cycles.iter().filter(|c| draw_cycles && c.len() > 1).flat_map(|c| (0..c.len()).map(|i| (c[i], c[(i + 1) % c.len()]))).collect();
        for i in &order {
            let mut to: Vec<usize> = b.to[*i].iter().copied().collect();
            to.sort_by_key(|t| id[*t]);
            for t in to {
                out += &format!("n{} --> n{}{}\n", id[*i], id[t], if turning.contains(&(*i, t)) { ":::cycle" } else { "" });
            }
        }
        if !turning.is_empty() {
            out += "classDef cycle stroke:#ff0000,stroke-width:2px;\n";
        }
        out
    }
}

/// Text in a form that a Mermaid chart can show.
pub fn label(s: &str) -> String {
    format!("\"{}\"", s.replace('\n', " ").replace('"', "&quot;"))
}

/// The graph that `-type` asks for.
pub fn kind_of(name: &str) -> Result<Kind, Diags> {
    Err(match name {
        "plan" | "plan-refresh-only" => return Ok(Kind::Plan),
        "plan-destroy" => return Ok(Kind::PlanDestroy),
        "apply" => return Ok(Kind::Apply),
        "eval" | "validate" => Diag::error("Graph type no longer available", format!("The graph type {} is no longer available. Use -type=plan instead to get a similar result.", go_quote(name))),
        _ => Diag::error("Unsupported graph type", "The -type=... argument must be either \"plan\", \"plan-refresh-only\", \"plan-destroy\", or \"apply\"."),
    }
    .into())
}
