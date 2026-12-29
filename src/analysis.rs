//! What a run learned about custom conditions, and which resource attributes
//! its changes depend on.

use crate::config::{ResKey, Validation};
use crate::core::{lock, Core};
use crate::graph::resource_provider;
use crate::hcl::{Attr, Body, Expr, Step};
use crate::json::Json;
use crate::plan::OutputChange;
use crate::render::Action;
use crate::state::{mod_str, Addr, Key, ModPath, Target};
use crate::ui::obj;
use crate::value::{Str, Type, Value};
use std::collections::{BTreeMap, BTreeSet};

// ---- Conditions ----

/// One object that carries conditions, within one module instance.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Checked {
    Check(Str),
    Output(Str),
    Resource(ResKey, Key),
    Var(Str),
}

impl Checked {
    fn kind(&self) -> &'static str {
        match self {
            Checked::Check(_) => "check",
            Checked::Output(_) => "output",
            Checked::Resource(..) => "resource",
            Checked::Var(_) => "var",
        }
    }

    pub fn local(&self) -> String {
        match self {
            Checked::Resource(r, k) => format!("{r}{k}"),
            Checked::Check(n) | Checked::Output(n) | Checked::Var(n) => format!("{}.{n}", self.kind()),
        }
    }

    /// The object without its instance key.
    fn config(&self) -> Checked {
        match self {
            Checked::Resource(r, _) => Checked::Resource(r.clone(), Key::None),
            c => c.clone(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Status {
    Pass,
    Unknown,
    Fail,
    Error,
}

impl Status {
    fn name(self) -> &'static str {
        ["pass", "unknown", "fail", "error"][self as usize]
    }

    fn parse(s: &str) -> Status {
        [Status::Pass, Status::Fail, Status::Error].into_iter().find(|x| x.name() == s).unwrap_or(Status::Unknown)
    }
}

/// Results by condition; postconditions are numbered after preconditions.
type Found = BTreeMap<(bool, usize), (Status, String)>;
pub type Results = BTreeMap<(usize, ModPath, Checked), Found>;

/// Every object of the configuration that has conditions, and how many.
fn declared(core: &Core) -> Vec<(usize, Checked, usize)> {
    let mut out = Vec::new();
    for (m, md) in core.cfg.modules.iter().enumerate() {
        let mut add = |c: Checked, v: &[&Vec<Validation>]| {
            let n: usize = v.iter().map(|v| v.len()).sum();
            if n > 0 {
                out.push((m, c, n));
            }
        };
        md.checks.iter().for_each(|c| add(Checked::Check(c.name.clone()), &[&c.asserts]));
        md.outputs.iter().for_each(|(n, o)| add(Checked::Output(n.clone()), &[&o.preconditions]));
        md.resources.iter().for_each(|(k, r)| add(Checked::Resource(k.clone(), Key::None), &[&r.pre, &r.post]));
        md.vars.iter().for_each(|(n, v)| add(Checked::Var(n.clone()), &[&v.validations]));
    }
    out
}

/// The outcome of all conditions, in the form kept in the state. Objects not
/// looked at by this run keep the result recorded there, if any.
pub fn results(core: &Core) -> Option<Json> {
    // What is being destroyed has nothing left to hold true.
    let destroy = core.opts.destroy;
    let found = if destroy { Results::new() } else { lock(&core.checks).clone() };
    let old = lock(&core.state).checks.clone().filter(|_| !destroy);
    let old_of = |config: &str| old.as_ref().map(Json::as_arr).unwrap_or(&[]).iter().find(|c| c.get("config_addr").and_then(Json::as_str) == Some(config)).cloned();
    let mut out: Vec<(String, Json)> = Vec::new();
    for (m, c, n) in declared(core) {
        let path = core.cfg.modules[m].path_str();
        let config = join(&path, &c.local());
        let mut objects: BTreeMap<String, (Status, Vec<String>)> = BTreeMap::new();
        for o in old_of(&config).as_ref().and_then(|o| o.get("objects")).map(Json::as_arr).unwrap_or(&[]) {
            let get = |k: &str| o.get(k).and_then(Json::as_str).unwrap_or("");
            let msgs = o.get("failure_messages").map(Json::as_arr).unwrap_or(&[]).iter().filter_map(|m| m.as_str().map(String::from)).collect();
            objects.insert(get("object_addr").into(), (Status::parse(get("status")), msgs));
        }
        for ((_, at, x), res) in found.iter().filter(|((fm, _, x), _)| *fm == m && x.config() == c) {
            let mut st = res.values().map(|r| r.0).max().unwrap_or(Status::Unknown);
            if res.len() < n && st == Status::Pass {
                st = Status::Unknown;
            }
            let msgs = res.values().filter(|r| r.0 == Status::Fail).map(|r| r.1.clone()).collect();
            objects.insert(join(&mod_str(at), &x.local()), (st, msgs));
        }
        let status = objects.values().map(|o| o.0).max();
        // Nothing to check is fine; nothing checked is not known to be.
        let none = status.is_none() && !destroy && !core.failed() && core.opts.targets.is_empty() && core.opts.excludes.is_empty() && no_instances(core, m, &c);
        let status = status.unwrap_or(if none { Status::Pass } else { Status::Unknown });
        let list = objects.into_iter().map(|(a, (s, msgs))| {
            let mut o = vec![("object_addr", Json::str(a)), ("status", Json::str(s.name()))];
            if !msgs.is_empty() {
                o.push(("failure_messages", Json::Arr(msgs.into_iter().map(Json::str).collect())));
            }
            obj(o)
        }).collect::<Vec<_>>();
        let objects = if list.is_empty() && !none { Json::Null } else { Json::Arr(list) };
        out.push((config.clone(), obj(vec![("object_kind", Json::str(c.kind())), ("config_addr", Json::str(config)), ("status", Json::str(status.name())), ("objects", objects)])));
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    (!out.is_empty()).then(|| Json::Arr(out.into_iter().map(|x| x.1).collect()))
}

fn no_instances(core: &Core, m: usize, c: &Checked) -> bool {
    let Ok(insts) = core.instances(m) else { return false };
    let Checked::Resource(k, _) = c else { return insts.is_empty() };
    let r = &core.cfg.modules[m].resources[k];
    let rep = Default::default();
    insts.iter().all(|(p, _)| core.expand_res(r, &core.scope(m, p, &rep)).is_ok_and(|v| v.is_empty()))
}

fn join(a: &str, b: &str) -> String {
    if a.is_empty() { b.into() } else { format!("{a}.{b}") }
}

/// Rewrites results from the form kept in states to the documented one.
pub fn show_checks(stored: &Json) -> Json {
    Json::Arr(stored.as_arr().iter().map(|c| {
        let get = |j: &Json, k: &str| j.get(k).and_then(Json::as_str).unwrap_or("").to_string();
        let (kind, config) = (get(c, "object_kind"), get(c, "config_addr"));
        let name = config.rsplit('.').next().unwrap_or("").to_string();
        let mut a = vec![("to_display", Json::str(&config))];
        let within = |a: &mut Vec<(&str, Json)>, m: String| {
            if !m.is_empty() {
                a.push(("module", Json::str(m)));
            }
        };
        let local = |addr: &str| addr.strip_suffix(&format!("{kind}.{name}")).unwrap_or("").trim_end_matches('.').to_string();
        a.push(("kind", Json::str(if kind == "output" { "output_value" } else { &kind })));
        if kind == "resource" {
            if let Ok(Target { module, res: Some((r, _)), .. }) = Target::parse(&config) {
                a.push(("mode", Json::str(if r.data { "data" } else { "managed" })));
                a.push(("type", Json::str(&*r.ty)));
                a.push(("name", Json::str(&*r.name)));
                within(&mut a, mod_str(&module));
            }
        } else {
            a.push(("name", Json::str(&name)));
            within(&mut a, local(&config));
        }
        a.sort_by_key(|x| x.0);
        let mut o = vec![("address", obj(a)), ("status", Json::str(get(c, "status")))];
        let list: Vec<Json> = c.get("objects").map(Json::as_arr).unwrap_or(&[]).iter().map(|x| {
            let addr = get(x, "object_addr");
            let mut a = vec![("to_display", Json::str(&addr))];
            if kind == "resource" {
                if let Some(t) = Target::parse(&addr).ok().and_then(|t| t.instance()) {
                    a.extend(t.key.value().map(|k| ("instance_key", k.to_plain_json())));
                    within(&mut a, mod_str(&t.module));
                }
            } else {
                within(&mut a, local(&addr));
            }
            a.sort_by_key(|x| x.0);
            let mut o = vec![("address", obj(a)), ("status", Json::str(get(x, "status")))];
            if let Some(m) = x.get("failure_messages") {
                o.push(("problems", Json::Arr(m.as_arr().iter().map(|m| obj(vec![("message", m.clone())])).collect())));
            }
            obj(o)
        }).collect();
        if !list.is_empty() {
            o.push(("instances", Json::Arr(list)));
        }
        obj(o)
    }).collect())
}

// ---- Relevant attributes ----

/// Follows references from changed objects back to resource attributes.
struct Trace<'a> {
    core: &'a Core,
    seen: BTreeSet<String>,
    found: BTreeMap<String, Json>,
    todo: Vec<(ModPath, Vec<&'a Expr>, Option<ResKey>)>,
}

/// Resource attributes that contributed to the planned changes.
pub fn relevant(core: &Core, outs: &[OutputChange]) -> Vec<Json> {
    let mut t = Trace { core, seen: BTreeSet::new(), found: BTreeMap::new(), todo: Vec::new() };
    for c in lock(&core.changes).values().filter(|c| c.action != Action::NoOp) {
        let Addr { module, res, .. } = &c.addr;
        if let Some(r) = t.module(module).and_then(|m| core.cfg.modules[m].resources.get(res)) {
            let mut e = exprs(&r.body);
            e.extend(r.count.iter().chain(&r.for_each).chain(&r.enabled).chain(&r.triggered_by));
            t.todo.push((module.clone(), e, Some(res.clone())));
        }
    }
    let root = &core.cfg.modules[0];
    for x in outs.iter().filter(|x| crate::render::output(x.before.as_ref(), x.after.as_ref()).action != Action::NoOp) {
        t.todo.extend(root.outputs.get(&x.name).map(|o| (Vec::new(), vec![&o.expr], None)));
    }
    while let Some((path, exprs, owner)) = t.todo.pop() {
        for e in exprs {
            e.refs(&mut |r, steps, _| t.reference(&path, r, steps, owner.as_ref()));
        }
    }
    t.found.into_values().collect()
}

/// All expressions directly or indirectly inside a body.
fn exprs(b: &Body) -> Vec<&Expr> {
    b.attrs.iter().map(|a| &a.expr).chain(b.blocks.iter().flat_map(|b| exprs(&b.body))).collect()
}

fn key(s: Option<&Step>) -> Option<Key> {
    let Step::Index(v, _) = s? else { return None };
    v.as_str().map(|s| Key::Str(s.into())).or_else(|| v.to_plain_json().as_i64().map(Key::Int))
}

impl<'a> Trace<'a> {
    fn module(&self, path: &ModPath) -> Option<usize> {
        path.iter().try_fold(0, |m, (n, _)| Some(self.core.cfg.modules[m].calls.get(n)?.child))
    }

    fn reference(&mut self, path: &ModPath, root: &str, steps: &[Step], owner: Option<&ResKey>) {
        let text: String = steps.iter().map(|s| match s {
            Step::Attr(n, _) => format!(".{n}"),
            Step::Index(v, _) => format!("[{}]", v.to_plain_json().compact()),
        }).collect();
        let whose = if matches!(root, "each" | "count") { owner.map(|o| o.to_string()).unwrap_or_default() } else { String::new() };
        if !self.seen.insert(format!("{}|{root}{text}|{whose}", mod_str(path))) {
            return;
        }
        let Some(m) = self.module(path) else { return };
        let md = &self.core.cfg.modules[m];
        let attr = |i: usize| match steps.get(i) { Some(Step::Attr(n, _)) => Some(n), _ => None };
        match root {
            "var" => {
                let (Some(parent), Some(n), Some((call, _))) = (md.parent, attr(0), path.last()) else { return };
                let args: &'a [Attr] = &self.core.cfg.modules[parent].calls[call].args;
                self.todo.extend(args.iter().find(|a| a.name == *n).map(|a| (path[..path.len() - 1].to_vec(), vec![&a.expr], None)));
            }
            "local" => self.todo.extend(attr(0).and_then(|n| md.locals.get(n)).map(|l| (path.clone(), vec![&l.expr], None))),
            "module" => {
                let Some((n, call)) = attr(0).and_then(|n| md.calls.get_key_value(n)) else { return };
                let k = key(steps.get(1));
                let out = attr(1 + k.is_some() as usize);
                let mut inner = path.clone();
                inner.push((n.clone(), k.unwrap_or(Key::None)));
                let all = self.core.cfg.modules[call.child].outputs.iter().filter(|(n, _)| out.is_none_or(|o| o == *n)).map(|(_, o)| &o.expr).collect();
                self.todo.push((inner, all, None));
            }
            "each" | "count" => {
                if let Some(r) = owner.and_then(|o| md.resources.get(o)) {
                    self.todo.push((path.clone(), r.count.iter().chain(&r.for_each).chain(&r.enabled).collect(), None));
                }
            }
            "path" | "terraform" | "self" | "ephemeral" | "action" | "provider" => {}
            _ => {
                let at = matches!(root, "data" | "resource") as usize;
                let ty: Str = if at == 1 { match attr(0) { Some(t) => t.clone(), None => return } } else { root.into() };
                let Some(name) = attr(at) else { return };
                let k = ResKey { data: root == "data", ty, name: name.clone() };
                let Some(r) = md.resources.get(&k) else { return };
                let inst = key(steps.get(at + 1));
                let rest = &steps[(at + 1 + inst.is_some() as usize).min(steps.len())..];
                let core = self.core;
                let Ok(s) = core.provider(&resource_provider(&core.cfg, m, &k)).and_then(|p| core.schema(&p, &k, None)) else { return };
                let addr = join(&mod_str(path), &format!("{k}{}", inst.unwrap_or(Key::None)));
                let names = follow(&s.ty(), rest);
                let id = format!("{addr} {}", Json::Arr(names.clone()).compact());
                self.found.insert(id, obj(vec![("resource", Json::str(addr)), ("attribute", Json::Arr(names))]));
                let next = match rest.first() {
                    Some(Step::Attr(n, _)) => r.body.attrs.iter().filter(|a| a.name == *n).map(|a| &a.expr)
                        .chain(r.body.blocks.iter().filter(|b| b.ty == *n || (&*b.ty == "dynamic" && b.labels.first().is_some_and(|l| l.0 == *n))).flat_map(|b| exprs(&b.body))).collect(),
                    _ => exprs(&r.body),
                };
                self.todo.push((path.clone(), next, Some(k)));
            }
        }
    }
}

/// The part of a path that a type is known to have.
fn follow(ty: &Type, steps: &[Step]) -> Vec<Json> {
    let mut out = Vec::new();
    let mut ty = ty.clone();
    for s in steps {
        let k: Value = match s {
            Step::Attr(n, _) => Value::str(n),
            Step::Index(v, _) => v.clone(),
        };
        let next = match &ty {
            Type::Object(o) => k.as_str().and_then(|n| o.attrs.get(n)).cloned(),
            Type::Map(t) => Some((**t).clone()),
            Type::List(t) => Some((**t).clone()),
            Type::Tuple(t) => k.to_plain_json().as_i64().and_then(|i| t.get(usize::try_from(i).ok()?).cloned()),
            _ => None,
        };
        let Some(n) = next else { break };
        out.push(k.to_plain_json());
        ty = n;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stored_checks_are_rewritten() {
        let j = Json::parse(r#"[{"object_kind":"output","config_addr":"module.m.output.o","status":"fail","objects":[{"object_addr":"module.m[\"x\"].output.o","status":"fail","failure_messages":["no"]}]},{"object_kind":"resource","config_addr":"a_b.c","status":"unknown","objects":null}]"#).unwrap();
        let s = show_checks(&j).compact();
        assert!(s.contains(r#""kind":"output_value","module":"module.m","name":"o""#), "{s}");
        assert!(s.contains(r#"{"module":"module.m[\"x\"]","to_display":"module.m[\"x\"].output.o"},"status":"fail","problems":[{"message":"no"}]"#), "{s}");
        assert!(s.ends_with(r#""kind":"resource","mode":"managed","name":"c","to_display":"a_b.c","type":"a_b"},"status":"unknown"}]"#), "{s}");
    }
}
