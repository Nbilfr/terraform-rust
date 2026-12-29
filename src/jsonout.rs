//! Machine-readable descriptions of states, plans and configuration.

use crate::core::{lock, Core, Reason};
use crate::diag::Diag;
use crate::config::{Config, Module};
use crate::graph::ProvRef;
use crate::hcl::{self, line_col, Body, Expr, Step};
use crate::json::Json;
use crate::plan::{load, OutputChange};
use crate::planfile::REASONS;
use crate::registry::ProviderAddr;
use crate::render::Action;
use crate::state::{mod_str, path_json, Addr, Key, Obj, State};
use crate::value::{Str, Type, Value, SENSITIVE};
use std::collections::{BTreeMap, BTreeSet};

fn obj(items: Vec<(&str, Json)>) -> Json {
    Json::Obj(items.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}

/// Position of a problem and the code around it.
pub fn diag(d: &Diag) -> Json {
    let mut o = vec![("severity", Json::str(if d.error { "error" } else { "warning" })), ("summary", Json::str(&d.summary)), ("detail", Json::str(&d.detail))];
    if let Some(a) = &d.addr {
        o.push(("address", Json::str(a)));
    }
    if let Some((r, s)) = d.range.and_then(|r| Some((r, hcl::source(r.file)?))) {
        let pos = |off: u32| {
            let (l, c) = line_col(&s.text, off);
            obj(vec![("line", Json::int(l as i64)), ("column", Json::int(c as i64)), ("byte", Json::int(off as i64))])
        };
        o.push(("range", obj(vec![("filename", Json::str(&*s.name)), ("start", pos(r.start)), ("end", pos(r.end))])));
        let (a, b) = (r.start as usize, r.end as usize);
        if let (Some(before), Some(after)) = (s.text.get(..a), s.text.get(b..)) {
            let from = before.rfind('\n').map_or(0, |i| i + 1);
            let to = after.find('\n').map_or(s.text.len(), |i| b + i);
            let mut code = vec![
                ("context", crate::diag::context(r).map_or(Json::Null, Json::str)),
                ("code", Json::str(s.text[from..to].trim_end_matches('\r'))),
                ("start_line", Json::int(line_col(&s.text, r.start).0 as i64)),
                ("highlight_start_offset", Json::int((a - from) as i64)),
                ("highlight_end_offset", Json::int((b - from) as i64)),
                ("values", Json::Arr(d.values.iter().map(|(k, v)| obj(vec![("traversal", Json::str(k)), ("statement", Json::str(v))])).collect())),
            ];
            if let Some(c) = &d.call {
                let mut f = vec![("called_as", Json::str(c))];
                if let Some(s) = crate::diag::signature(c) {
                    let mut sig = vec![("name", Json::str(c))];
                    sig.extend(["description", "return_type", "parameters", "variadic_parameter"].into_iter().filter_map(|k| Some((if k == "parameters" { "params" } else if k == "variadic_parameter" { "variadic_param" } else { k }, s.get(k)?.clone()))));
                    f.push(("signature", obj(sig)));
                }
                code.push(("function_call", obj(f)));
            }
            if let Some((c, (a, b))) = d.compared.as_ref().and_then(|c| Some((c, c.sides.as_ref()?))) {
                let warning = if c.warning { "LHS and RHS values are of different types" } else { "" };
                code.push(("test_assertion_expr", obj(vec![("lhs", Json::str(a)), ("rhs", Json::str(b)), ("warning", Json::str(warning)), ("show_verbose", Json::Bool(c.verbose))])));
            }
            o.push(("snippet", obj(code)));
        }
    }
    if let Some(a) = &d.origin {
        o.push(("deprecation_origin_description", Json::str(a)));
    }
    obj(o)
}

pub fn outputs(outs: &BTreeMap<Str, Value>, with_type: bool) -> Json {
    Json::Obj(outs.iter().map(|(k, v)| {
        let ty = ("type", v.ty.to_json());
        let (s, val) = (("sensitive", Json::Bool(v.marks & SENSITIVE != 0)), ("value", v.to_plain_json()));
        // `terraform output` and `terraform show` order these differently.
        (k.to_string(), obj(if with_type { vec![s, ty, val] } else { vec![s, val, ty] }))
    }).collect())
}

/// Mirrors a value's structure with `true` wherever `hit` says so. Object
/// attributes without any hit are left out.
fn shape(v: &Value, hit: &dyn Fn(&Value) -> bool) -> Json {
    if hit(v) {
        return Json::Bool(true);
    }
    if v.is_null() {
        return Json::Bool(false);
    }
    if !v.is_known() {
        return match v.ty {
            Type::Object(_) | Type::Map(_) => Json::Obj(Vec::new()),
            Type::List(_) | Type::Set(_) | Type::Tuple(_) => Json::Arr(Vec::new()),
            _ => Json::Bool(false),
        };
    }
    if let Some(m) = v.entries() {
        return Json::Obj(m.iter().map(|(k, x)| (k.to_string(), shape(x, hit))).filter(|(_, j)| !matches!(j, Json::Bool(false))).collect());
    }
    if v.ty.is_primitive() {
        return Json::Bool(false);
    }
    Json::Arr(v.seq().iter().map(|x| shape(x, hit)).collect())
}

fn sensitive(v: &Value) -> Json {
    shape(v, &|v| v.marks & SENSITIVE != 0)
}

/// Known parts only: unknown attributes disappear, unknown elements are null.
fn known(v: &Value) -> Json {
    if !v.is_known() || v.is_null() {
        return Json::Null;
    }
    if let Some(m) = v.entries() {
        return Json::Obj(m.iter().filter(|(_, x)| x.is_known()).map(|(k, x)| (k.to_string(), known(x))).collect());
    }
    if v.ty.is_primitive() {
        return v.to_plain_json();
    }
    Json::Arr(v.seq().iter().map(known).collect())
}

fn index(k: &Key) -> Option<(&'static str, Json)> {
    match k {
        Key::None => None,
        Key::Int(i) => Some(("index", Json::int(*i))),
        Key::Str(s) => Some(("index", Json::str(&**s))),
    }
}

fn head(a: &Addr, provider: &str) -> Vec<(&'static str, Json)> {
    let mut o = vec![("address", Json::str(a.to_string()))];
    o.push(("mode", Json::str(if a.res.data { "data" } else { "managed" })));
    o.push(("type", Json::str(&*a.res.ty)));
    o.push(("name", Json::str(&*a.res.name)));
    o.extend(index(&a.key));
    o.push(("provider_name", Json::str(provider_name(provider))));
    o
}

fn provider_name(p: &str) -> &str {
    p.split_once("provider[\"").and_then(|(_, r)| r.split_once("\"]")).map_or(p, |(n, _)| n)
}

/// Arranges resources into the nested modules they belong to.
fn modules(items: Vec<(Addr, Json)>) -> Json {
    fn build(path: &crate::state::ModPath, items: &[(Addr, Json)]) -> Json {
        let mut o = Vec::new();
        let own: Vec<Json> = items.iter().filter(|(a, _)| a.module == *path).map(|(_, j)| j.clone()).collect();
        if !own.is_empty() {
            o.push(("resources", Json::Arr(own)));
        }
        if !path.is_empty() {
            o.push(("address", Json::str(mod_str(path))));
        }
        let n = path.len();
        let kids: BTreeSet<_> = items.iter().filter(|(a, _)| a.module.len() > n && a.module.starts_with(path)).map(|(a, _)| a.module[..=n].to_vec()).collect();
        if !kids.is_empty() {
            o.push(("child_modules", Json::Arr(kids.iter().map(|k| build(k, items)).collect())));
        }
        obj(o)
    }
    let mut items = items;
    items.sort_by_key(|(a, _)| (!a.res.data, a.clone()));
    build(&Vec::new(), &items)
}

fn decoded(core: &Core, a: &Addr, provider: &str, o: &Obj) -> Result<(Value, i64), ()> {
    let p = core.provider(&ProvRef::from_state(&core.cfg, provider).ok_or(())?)?;
    let s = core.schema(&p, &a.res, None)?;
    Ok((load(core, &p, &s, &a.to_string(), a, o)?, s.version))
}

/// Why the stored objects cannot be shown as they are. They are read the way
/// they were written: showing a state never upgrades it.
pub fn unshowable(core: &Core) -> Option<String> {
    let st = lock(&core.state).clone();
    for (a, i) in &st.resources {
        let Some(p) = ProvRef::from_state(&core.cfg, &i.provider).and_then(|r| core.provider(&r).ok()) else { continue };
        for o in i.current.iter().chain(i.deposed.values()) {
            let Some(s) = p.schema(&(a.res.data, a.res.ty.clone())) else {
                let source = i.provider.split('"').nth(1).unwrap_or(&i.provider);
                return Some(format!("no schema found for {a} (in provider {source})"));
            };
            if s.version != o.schema_version {
                return Some(format!("schema version {} for {a} in state does not match version {} from the provider", o.schema_version, s.version));
            }
            match &o.attrs {
                None if s.ty().has_dyn() => return Some("cannot decode dynamic from flatmap".into()),
                Some(j) => {
                    if let Err(e) = Value::from_json(j, &s.ty()) {
                        return Some(e);
                    }
                }
                None => {}
            }
        }
    }
    None
}

/// Each object of a state as machine-readable output describes it.
fn objects(core: &Core, st: &State) -> Result<Vec<(Addr, Json)>, ()> {
    let mut items = Vec::new();
    for (a, i) in &st.resources {
        for (k, ob) in i.current.iter().map(|c| (None, c)).chain(i.deposed.iter().map(|(k, c)| (Some(k), c))) {
            let (v, version) = decoded(core, a, &i.provider, ob)?;
            let mut o = head(a, &i.provider);
            o.push(("schema_version", Json::int(version)));
            o.push(("values", v.to_plain_json()));
            o.push(("sensitive_values", sensitive(&v)));
            if let Some((n, id)) = &ob.identity {
                o.extend([("identity_schema_version", Json::int(*n)), ("identity", id.clone())]);
            }
            if !ob.deps.is_empty() {
                o.push(("depends_on", Json::Arr(ob.deps.iter().map(Json::str).collect())));
            }
            if ob.tainted {
                o.push(("tainted", Json::Bool(true)));
            }
            if let Some(k) = k {
                o.push(("deposed_key", Json::str(k)));
            }
            items.push((a.clone(), obj(o)));
        }
    }
    Ok(items)
}

/// The one resource instance a state was narrowed down to.
pub fn resource(core: &Core) -> Result<Json, ()> {
    let st = lock(&core.state).clone();
    objects(core, &st)?.into_iter().next().map(|(_, j)| j).ok_or(())
}

fn state_values(core: &Core, st: &State) -> Result<Json, ()> {
    let items = objects(core, st)?;
    let mut o = Vec::new();
    if !st.outputs.is_empty() {
        o.push(("outputs", outputs(&st.outputs, false)));
    }
    o.push(("root_module", modules(items)));
    Ok(obj(o))
}

fn state_doc(core: &Core, st: &State) -> Result<Json, ()> {
    let mut o = vec![("format_version", Json::str("1.0"))];
    // Nothing more is said about a state that holds nothing.
    if st.is_empty() {
        return Ok(obj(o));
    }
    o.push(("terraform_version", Json::str(if st.version.is_empty() { crate::config::VERSION } else { &st.version })));
    o.push(("values", state_values(core, st)?));
    if let Some(c) = st.checks.as_ref().filter(|c| !c.as_arr().is_empty()) {
        o.push(("checks", crate::analysis::show_checks(c)));
    }
    Ok(obj(o))
}

pub fn state(core: &Core) -> Result<Json, ()> {
    let st = lock(&core.state).clone();
    state_doc(core, &st)
}

fn actions(a: Action) -> Json {
    let v: &[&str] = match a {
        Action::NoOp => &["no-op"],
        Action::Create => &["create"],
        Action::Read => &["read"],
        Action::Update => &["update"],
        Action::DeleteThenCreate => &["delete", "create"],
        Action::CreateThenDelete => &["create", "delete"],
        Action::Delete => &["delete"],
        Action::ForgetThenCreate => &["forget", "create"],
        Action::CreateThenForget => &["create", "forget"],
        Action::Forget => &["forget"],
    };
    Json::Arr(v.iter().map(|s| Json::str(*s)).collect())
}

/// An identity together with the version of its schema.
fn kept(core: &Core, provider: &str, ty: &str, id: Option<&Value>) -> Option<(i64, Json)> {
    let id = id?;
    core.provider(&crate::graph::ProvRef::from_state(&core.cfg, provider)?).ok()?.keep_id(ty, Some(id))
}

/// The identities on both sides of a change, as far as they are known.
fn identities(ch: &mut Vec<(&'static str, Json)>, ids: &(Option<Value>, Option<Value>)) {
    for (n, v) in [("before_identity", &ids.0), ("after_identity", &ids.1)] {
        if let Some(v) = v.as_ref().filter(|v| v.wholly_known()) {
            ch.push((n, v.to_plain_json()));
        }
    }
}

fn change(a: Action, before: &Value, after: &Value) -> Vec<(&'static str, Json)> {
    vec![
        ("actions", actions(a)), ("before", known(before)), ("after", known(after)),
        ("after_unknown", if after.wholly_known() { Json::Obj(Vec::new()) } else { shape(after, &|v| !v.is_known()) }),
        ("before_sensitive", sensitive(before)), ("after_sensitive", sensitive(after)),
    ]
}

pub fn plan(core: &Core, outs: &[OutputChange]) -> Result<Json, ()> {
    // Takes the lock on the changes itself, so it has to come first.
    let rel = crate::analysis::relevant(core, outs);
    let st = lock(&core.state).clone();
    let changes = lock(&core.changes);
    let mut list: Vec<(Addr, Json)> = Vec::new();
    let mut planned: Vec<(Addr, Json)> = Vec::new();
    let value = |a: &Addr, provider: &str, version: i64, v: &Value, id: Option<(i64, Json)>| {
        let mut o = head(a, provider);
        o.push(("schema_version", Json::int(version)));
        o.push(("values", known(v)));
        o.push(("sensitive_values", sensitive(v)));
        if let Some((n, id)) = id {
            o.extend([("identity_schema_version", Json::int(n)), ("identity", id)]);
        }
        obj(o)
    };
    let res = |a: &Addr, provider: &str| {
        let mut o = head(a, provider);
        if !a.module.is_empty() {
            o.insert(1, ("module_address", Json::str(mod_str(&a.module))));
        }
        o
    };
    for c in changes.values() {
        let mut o = res(&c.addr, &c.provider);
        if let Some(p) = &c.prev {
            o.insert(1, ("previous_address", Json::str(p.to_string())));
        }
        if let Some(d) = &c.deposed {
            o.push(("deposed", Json::str(d)));
        }
        let mut ch = change(c.action, &c.before, &c.after);
        if !c.replace.is_empty() {
            ch.push(("replace_paths", Json::Arr(c.replace.iter().map(|p| {
                Json::Arr(path_json(p).as_arr().iter().map(|s| s.get("value").map_or(Json::Null, |v| v.get("value").unwrap_or(v).clone())).collect())
            }).collect())));
        }
        if let Some(i) = &c.import {
            ch.push(("importing", obj(vec![match i {
                crate::imports::By::Id(i) => ("id", Json::str(i)),
                crate::imports::By::Identity(v) => ("identity", v.to_plain_json()),
            }])));
        }
        if let Some(g) = &c.generated {
            ch.push(("generated_config", Json::str(g)));
        }
        identities(&mut ch, &c.ids);
        o.push(("change", obj(ch)));
        if let Some((n, _)) = REASONS.iter().find(|(n, r)| *r == c.reason && !n.is_empty()) {
            o.push(("action_reason", Json::str(*n)));
        }
        if c.reason == Reason::None && c.action.is_replace() && !c.replace.is_empty() {
            o.push(("action_reason", Json::str("replace_because_cannot_update")));
        }
        list.push((c.addr.clone(), obj(o)));
        if !c.after.is_null() {
            // A replacement is planned a second time, after which Terraform
            // records only the sensitivity the configuration brought along.
            let after = if c.action.is_replace() { c.schema.unmark_sensitive(&c.after) } else { c.after.clone() };
            planned.push((c.addr.clone(), value(&c.addr, &c.provider, c.schema.version, &after, kept(core, &c.provider, &c.addr.res.ty, c.ids.1.as_ref()))));
        }
    }
    // A plan that only refreshes proposes nothing for any object.
    for (a, i) in st.resources.iter().filter(|(a, _)| !core.opts.refresh_only && !changes.contains_key(&((*a).clone(), None))) {
        let Some(ob) = &i.current else { continue };
        let (v, version) = decoded(core, a, &i.provider, ob)?;
        if !a.res.data {
            let mut o = res(a, &i.provider);
            let mut ch = change(Action::NoOp, &v, &v);
            let id = ob.identity.as_ref().and_then(|_| {
                let p = core.provider(&crate::graph::ProvRef::from_state(&core.cfg, &i.provider)?).ok()?;
                p.stored_id(&a.res.ty, ob.identity.as_ref()).ok()?
            });
            identities(&mut ch, &(id.clone(), id));
            o.push(("change", obj(ch)));
            list.push((a.clone(), obj(o)));
        }
        planned.push((a.clone(), value(a, &i.provider, version, &v, ob.identity.clone())));
    }
    list.sort_by_key(|(a, _)| (a.module.clone(), !a.res.data, a.clone()));
    let drift: Vec<Json> = lock(&core.drift).iter().map(|d| {
        let p = core.prior.resources.get(&d.addr).map_or("", |i| &i.provider);
        let mut o = res(&d.addr, p);
        let mut ch = change(if d.after.is_null() { Action::Delete } else { Action::Update }, &d.before, &d.after);
        identities(&mut ch, &d.ids);
        o.push(("change", obj(ch)));
        obj(o)
    }).collect();
    let mut o = vec![("format_version", Json::str("1.2")), ("terraform_version", Json::str(crate::config::VERSION_FULL))];
    let vars: Vec<(String, Json)> = core.cfg.modules[0].vars.iter().filter_map(|(k, v)| {
        let x = core.opts.vars.get(k).cloned().or(v.default.clone())?;
        Some((k.to_string(), obj(vec![("value", x.to_plain_json())])))
    }).collect();
    if !vars.is_empty() {
        o.push(("variables", Json::Obj(vars)));
    }
    let after: Vec<(String, Json)> = outs.iter().filter_map(|x| {
        let v = x.after.as_ref()?;
        let mut o = vec![("sensitive", Json::Bool(v.marks & SENSITIVE != 0))];
        if v.wholly_known() {
            o.extend([("type", v.ty.to_json()), ("value", v.to_plain_json())]);
        }
        Some((x.name.to_string(), obj(o)))
    }).collect();
    let mut pv = Vec::new();
    if !after.is_empty() {
        pv.push(("outputs", Json::Obj(after)));
    }
    pv.push(("root_module", modules(planned)));
    o.push(("planned_values", obj(pv)));
    if !drift.is_empty() {
        o.push(("resource_drift", Json::Arr(drift)));
    }
    let acts = crate::actions::plan_json(core, &known, &sensitive, &|v| shape(v, &|v| !v.is_known()));
    let applyable = !acts.is_empty() || changes.values().any(crate::cli::visible) || outs.iter().any(|x| crate::render::output(x.before.as_ref(), x.after.as_ref()).action != Action::NoOp);
    if !list.is_empty() {
        o.push(("resource_changes", Json::Arr(list.into_iter().map(|(_, j)| j).collect())));
    }
    if !outs.is_empty() {
        o.push(("output_changes", Json::Obj(outs.iter().map(|x| {
            let a = crate::render::output(x.before.as_ref(), x.after.as_ref()).action;
            let null = Value::null(crate::value::Type::Dyn);
            let (b, v) = (x.before.as_ref().unwrap_or(&null), x.after.as_ref().unwrap_or(&null));
            let secret = Json::Bool([b, v].iter().any(|v| v.deep_marks() & SENSITIVE != 0));
            let mut o = vec![("actions", actions(a)), ("before", known(b))];
            if v.is_known() {
                o.push(("after", known(v)));
            }
            o.extend([("after_unknown", if v.wholly_known() { Json::Bool(false) } else { shape(v, &|v| !v.is_known()) }), ("before_sensitive", secret.clone()), ("after_sensitive", secret)]);
            (x.name.to_string(), obj(o))
        }).collect())));
    }
    if !acts.is_empty() {
        o.push(("action_invocations", Json::Arr(acts)));
    }
    // Outputs that are already certain count as part of the prior state.
    let mut certain = st.outputs.clone();
    certain.extend(outs.iter().filter_map(|x| Some((x.name.clone(), x.after.clone().filter(|v| v.wholly_known())?))));
    let checks = st.checks.clone();
    let prior = State { outputs: certain, checks: None, ..st };
    if !prior.is_empty() {
        o.push(("prior_state", state_doc(core, &prior)?));
    }
    o.push(("configuration", configuration(core)?));
    if !rel.is_empty() {
        o.push(("relevant_attributes", Json::Arr(rel)));
    }
    if let Some(c) = checks.as_ref().filter(|c| !c.as_arr().is_empty()) {
        o.push(("checks", crate::analysis::show_checks(c)));
    }
    o.extend([("timestamp", Json::str(crate::funcs::rfc3339(core.opts.plan_time))), ("applyable", Json::Bool(applyable)), ("complete", Json::Bool(core.opts.targets.is_empty() && core.opts.excludes.is_empty())), ("errored", Json::Bool(false))]);
    Ok(obj(o))
}

// ---- Configuration ----

/// A constant or the list of things an expression mentions.
fn expression(e: &Expr) -> Json {
    let mut refs: Vec<String> = Vec::new();
    e.refs(&mut |root, steps, _| {
        let keep = match &**root {
            "data" | "resource" => 2,
            "module" => 1,
            "var" | "local" | "path" | "terraform" | "each" | "count" | "self" => 1,
            _ => 1,
        };
        let mut names = vec![root.to_string()];
        for s in steps {
            let last = names[names.len() - 1].clone();
            match s {
                Step::Attr(n, _) => names.push(format!("{last}.{n}")),
                Step::Index(v, _) => names.push(format!("{last}[{}]", v.to_plain_json().compact())),
            }
        }
        for n in names.into_iter().skip(keep).rev() {
            if !refs.contains(&n) {
                refs.push(n);
            }
        }
    });
    if refs.is_empty() {
        return match crate::eval::eval(e, &crate::config::Static) {
            Ok(v) => obj(vec![("constant_value", v.to_plain_json())]),
            Err(_) => Json::Obj(Vec::new()),
        };
    }
    obj(vec![("references", Json::Arr(refs.into_iter().map(Json::str).collect()))])
}

fn expressions(b: &Body) -> Json {
    let mut o: Vec<(String, Json)> = b.attrs.iter().map(|a| (a.name.to_string(), expression(&a.expr))).collect();
    for x in b.blocks.iter().filter(|x| &*x.ty != "dynamic") {
        let j = expressions(&x.body);
        match o.iter_mut().find(|(k, _)| *k == *x.ty) {
            Some((_, Json::Arr(v))) => v.push(j),
            _ => o.push((x.ty.to_string(), Json::Arr(vec![j]))),
        }
    }
    o.sort_by(|a, b| a.0.cmp(&b.0));
    Json::Obj(o)
}

/// A provider configuration as exported, and the key of the one further up
/// that it stands for.
struct Exporting {
    addr: ProviderAddr,
    source: Option<String>,
    json: Json,
}

type Exported = BTreeMap<String, Exporting>;

fn provider_key(md: &Module, name: &str) -> String {
    if md.parent.is_none() { name.into() } else { format!("{}:{name}", md.path_str()) }
}

fn with_alias(local: &str, alias: &Option<Str>) -> String {
    alias.as_ref().map_or_else(|| local.into(), |a| format!("{local}.{a}"))
}

/// Follows a configuration up to the one it was originally written as.
fn source_key(all: &Exported, start: String, addr: &ProviderAddr) -> Option<String> {
    let (mut found, mut next) = (None, Some(start));
    while let Some(k) = next {
        let Some(p) = all.get(&k).filter(|p| p.addr == *addr) else { break };
        next = p.source.clone();
        found = Some(k);
    }
    found
}

fn export_providers(cfg: &Config, m: usize, all: &mut Exported) {
    let md = &cfg.modules[m];
    let needs = md.requirements();
    let entry = |name: &str, addr: &ProviderAddr, alias: Option<&Str>, constrained: bool, body: Option<&Body>| {
        let mut o = vec![("name", Json::str(name)), ("full_name", Json::str(addr.to_string()))];
        o.extend(alias.map(|a| ("alias", Json::str(&**a))));
        o.extend(needs.get(addr).filter(|_| constrained).map(|c| c.to_string()).filter(|c| !c.is_empty()).map(|c| ("version_constraint", Json::str(c))));
        if m > 0 {
            o.push(("module_address", Json::str(md.path_str())));
        }
        o.extend(body.filter(|b| !b.attrs.is_empty() || !b.blocks.is_empty()).map(|b| ("expressions", expressions(b))));
        obj(o)
    };
    let above = |all: &Exported, name: &str, addr: &ProviderAddr| source_key(all, provider_key(&cfg.modules[md.parent?], name), addr);
    for ((local, alias), c) in &md.providers {
        let addr = md.provider_addr(local);
        let json = entry(local, &addr, alias.as_ref(), true, Some(&c.body));
        all.insert(provider_key(md, &with_alias(local, alias)), Exporting { addr, source: None, json });
    }
    for (local, (addr, _)) in &md.required {
        for (_, alias, _) in md.expects.iter().filter(|(l, a, _)| l == local && a.is_some()) {
            let json = entry(local, addr, None, true, None);
            all.entry(provider_key(md, &with_alias(local, alias))).or_insert(Exporting { addr: addr.clone(), source: None, json });
        }
        let key = provider_key(md, local);
        if !all.contains_key(&key) {
            let source = above(all, local, addr);
            all.insert(key, Exporting { addr: addr.clone(), source, json: entry(local, addr, None, true, None) });
        }
    }
    for addr in needs.keys() {
        let key = provider_key(md, &addr.name);
        if !all.contains_key(&key) {
            let source = above(all, &addr.name, addr);
            all.insert(key, Exporting { addr: addr.clone(), source, json: entry(&addr.name, addr, None, false, None) });
        }
    }
    for call in md.calls.values() {
        let child = &cfg.modules[call.child];
        for ((local, alias), given) in &call.providers {
            let (name, addr) = (with_alias(local, alias), child.provider_addr(local));
            let source = source_key(all, provider_key(md, &with_alias(&given.0, &given.1)), &addr);
            let json = obj(vec![("name", Json::str(&name)), ("full_name", Json::str(addr.to_string())), ("module_address", Json::str(child.path_str()))]);
            all.insert(provider_key(child, &name), Exporting { addr, source, json });
        }
        export_providers(cfg, call.child, all);
    }
}

fn configuration(core: &Core) -> Result<Json, ()> {
    let cfg = &core.cfg;
    let mut provs = Exported::new();
    export_providers(cfg, 0, &mut provs);
    let mut key_of = |m: usize, (local, alias): &crate::graph::ProvKey| {
        let key = provider_key(&cfg.modules[m], &with_alias(local, alias));
        // Known by the configuration it was handed down from.
        provs.get(&key).and_then(|p| p.source.clone()).filter(|s| provs.contains_key(s)).unwrap_or(key)
    };
    fn module(core: &Core, m: usize, key_of: &mut dyn FnMut(usize, &crate::graph::ProvKey) -> String) -> Result<Json, ()> {
        let md = &core.cfg.modules[m];
        let mut o = Vec::new();
        let outs: Vec<(String, Json)> = md.outputs.iter().map(|(n, x)| {
            let mut o = Vec::new();
            if x.sensitive {
                o.push(("sensitive", Json::Bool(true)));
            }
            o.push(("expression", expression(&x.expr)));
            if !x.description.is_empty() {
                o.push(("description", Json::str(&x.description)));
            }
            (n.to_string(), obj(o))
        }).collect();
        if !outs.is_empty() {
            o.push(("outputs", Json::Obj(outs)));
        }
        let mut res = Vec::new();
        let mut order: Vec<_> = md.resources.iter().collect();
        order.sort_by_key(|(k, _)| k.to_string());
        for (k, r) in order {
            let pr = crate::graph::resource_provider(&core.cfg, m, k);
            let p = core.provider(&pr)?;
            let mut x = vec![
                ("address", Json::str(k.to_string())), ("mode", Json::str(if k.data { "data" } else { "managed" })), ("type", Json::str(&*k.ty)), ("name", Json::str(&*k.name)),
                ("provider_config_key", Json::str(key_of(m, &(crate::config::local_provider(k, r), r.provider.as_ref().and_then(|p| p.1.clone()))))),
            ];
            if !r.provisioners.is_empty() {
                x.push(("provisioners", Json::Arr(r.provisioners.iter().map(|p| obj(vec![("type", Json::str(&*p.ty)), ("expressions", expressions(&p.body))])).collect())));
            }
            x.extend(Some(expressions(&r.body)).filter(|j| !j.as_obj().is_empty()).map(|j| ("expressions", j)));
            x.push(("schema_version", Json::int(core.schema(&p, k, None)?.version)));
            x.extend(r.count.as_ref().map(|e| ("count_expression", expression(e))).filter(|(_, j)| !j.as_obj().is_empty()));
            x.extend(r.for_each.as_ref().map(|e| ("for_each_expression", expression(e))).filter(|(_, j)| !j.as_obj().is_empty()));
            let deps: Vec<Json> = r.depends_on.iter().filter_map(|e| crate::config::address(e).map(Json::str)).collect();
            if !deps.is_empty() {
                x.push(("depends_on", Json::Arr(deps)));
            }
            res.push(obj(x));
        }
        if !res.is_empty() {
            o.push(("resources", Json::Arr(res)));
        }
        let acts: Vec<Json> = md.actions.iter().map(|(k, a)| {
            let mut x = vec![("address", Json::str(format!("action.{}.{}", k.0, k.1))), ("type", Json::str(&*k.0)), ("name", Json::str(&*k.1)), ("provider_config_key", Json::str(key_of(m, &a.provider.clone().unwrap_or_else(|| (k.0.split('_').next().unwrap_or("").into(), None)))))];
            x.extend(a.count.as_ref().map(|e| ("count_expression", expression(e))).filter(|(_, j)| !j.as_obj().is_empty()));
            x.extend(a.for_each.as_ref().map(|e| ("for_each_expression", expression(e))).filter(|(_, j)| !j.as_obj().is_empty()));
            obj(x)
        }).collect();
        if !acts.is_empty() {
            o.push(("actions", Json::Arr(acts)));
        }
        let mut calls = Vec::new();
        for (n, c) in &md.calls {
            let mut x = vec![("source", Json::str(&c.source))];
            if !c.args.is_empty() {
                let mut a: Vec<(String, Json)> = c.args.iter().map(|a| (a.name.to_string(), expression(&a.expr))).collect();
                a.sort_by(|a, b| a.0.cmp(&b.0));
                x.push(("expressions", Json::Obj(a)));
            }
            x.extend(c.count.as_ref().map(|e| ("count_expression", expression(e))).filter(|(_, j)| !j.as_obj().is_empty()));
            x.extend(c.for_each.as_ref().map(|e| ("for_each_expression", expression(e))).filter(|(_, j)| !j.as_obj().is_empty()));
            x.push(("module", module(core, c.child, key_of)?));
            x.extend(c.version.as_ref().map(|v| ("version_constraint", Json::str(v))));
            calls.push((n.to_string(), obj(x)));
        }
        if !calls.is_empty() {
            o.push(("module_calls", Json::Obj(calls)));
        }
        let vars: Vec<(String, Json)> = md.vars.iter().map(|(n, v)| {
            let mut o = Vec::new();
            o.extend(v.default.as_ref().map(|d| ("default", d.to_plain_json())));
            if !v.description.is_empty() {
                o.push(("description", Json::str(&v.description)));
            }
            if v.sensitive {
                o.push(("sensitive", Json::Bool(true)));
            }
            (n.to_string(), obj(o))
        }).collect();
        if !vars.is_empty() {
            o.push(("variables", Json::Obj(vars)));
        }
        Ok(obj(o))
    }
    let root = module(core, 0, &mut key_of)?;
    let mut o = Vec::new();
    let provs: Vec<(String, Json)> = provs.into_iter().filter(|(_, p)| p.source.is_none()).map(|(k, p)| (k, p.json)).collect();
    if !provs.is_empty() {
        o.push(("provider_config", Json::Obj(provs)));
    }
    o.push(("root_module", root));
    Ok(obj(o))
}
