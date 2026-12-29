//! Renders the plan the server made, which arrives as JSON with the schemas
//! needed to read it.

use crate::render::PStep;
use crate::config::{Config, Module};
use crate::core::{lock, Change, Core, Drift, Reason};
use crate::json::Json;
use crate::plan::OutputChange;
use crate::render::Action;
use crate::schema::{Attr, Block, NestedAttrs, NestedBlock, Nesting};
use crate::session::Session;
use crate::state::{Addr, State, Target};
use crate::value::{Str, Type, Value, SENSITIVE};
use std::collections::BTreeMap;
use std::sync::Arc;

fn nesting(j: Option<&Json>) -> Nesting {
    match j.and_then(Json::as_str) {
        Some("list") => Nesting::List,
        Some("set") => Nesting::Set,
        Some("map") => Nesting::Map,
        Some("group") => Nesting::Group,
        _ => Nesting::Single,
    }
}

fn flag(j: &Json, k: &str) -> bool {
    j.get(k).and_then(Json::as_bool).unwrap_or(false)
}

fn attributes(j: Option<&Json>) -> Result<BTreeMap<Str, Attr>, String> {
    j.map(Json::as_obj).unwrap_or(&[]).iter().map(|(k, a)| {
        let mut out = Attr { ty: Type::Dyn, nested: None, required: flag(a, "required"), optional: flag(a, "optional"), computed: flag(a, "computed"), sensitive: flag(a, "sensitive"), write_only: flag(a, "write_only"), deprecated: None };
        if let Some(n) = a.get("nested_type") {
            let mode = nesting(n.get("nesting_mode"));
            let attrs = attributes(n.get("attributes"))?;
            let obj = Type::object(attrs.iter().map(|(k, a)| (k.clone(), a.ty.clone())).collect());
            out.ty = match mode {
                Nesting::List if !obj.has_dyn() => Type::list(obj),
                Nesting::Set => Type::set(obj),
                Nesting::Map if !obj.has_dyn() => Type::map(obj),
                Nesting::Single | Nesting::Group => obj,
                _ => Type::Dyn,
            };
            out.nested = Some(Arc::new(NestedAttrs { nesting: mode, attrs }));
        } else if let Some(t) = a.get("type") {
            out.ty = Type::from_json(t)?;
        }
        Ok((Str::from(k.as_str()), out))
    }).collect()
}

fn block(j: Option<&Json>) -> Result<Block, String> {
    let Some(j) = j else { return Ok(Block::default()) };
    let blocks = j.get("block_types").map(Json::as_obj).unwrap_or(&[]).iter().map(|(k, b)| {
        let n = |k: &str| b.get(k).and_then(Json::as_i64).unwrap_or(0);
        Ok((Str::from(k.as_str()), NestedBlock { nesting: nesting(b.get("nesting_mode")), block: block(b.get("block"))?, min: n("min_items"), max: n("max_items") }))
    }).collect::<Result<_, String>>()?;
    Ok(Block { version: 0, attrs: attributes(j.get("attributes"))?, blocks, deprecated: None, computed: false })
}

/// Makes unknown, or marks, the parts of a value that the mask selects.
fn masked(v: Value, mask: &Json, unknown: bool) -> Value {
    match mask {
        Json::Bool(true) if unknown => Value::unknown(v.ty.clone()),
        Json::Bool(true) => v.marked(SENSITIVE),
        Json::Obj(m) => v.map_members(&mut |k, x| m.iter().find(|(n, _)| n == k).map(|(_, mask)| masked(x.clone(), mask, unknown)).unwrap_or_else(|| x.clone())),
        Json::Arr(a) => v.map_members(&mut |k, x| k.parse::<usize>().ok().and_then(|i| a.get(i)).map(|mask| masked(x.clone(), mask, unknown)).unwrap_or_else(|| x.clone())),
        _ => v,
    }
}

fn value(c: &Json, side: &str, ty: &Type) -> Result<Value, String> {
    let j = c.get(side).unwrap_or(&Json::Null);
    let unknown = (side == "after").then(|| c.get("after_unknown")).flatten();
    // Unknown parts are missing from the JSON, so they are filled in first.
    let filled = match unknown {
        Some(u) => fill(j, u),
        None => j.clone(),
    };
    let mut v = Value::from_json(&filled, ty).unwrap_or_else(|_| Value::from_plain_json(&filled));
    if let Some(u) = unknown {
        v = masked(v, u, true);
    }
    if let Some(s) = c.get(&format!("{side}_sensitive")) {
        v = masked(v, s, false);
    }
    Ok(v)
}

/// Puts placeholders where the mask says something is not known yet.
fn fill(j: &Json, unknown: &Json) -> Json {
    match (j, unknown) {
        (_, Json::Bool(true)) => Json::Null,
        (Json::Obj(have), Json::Obj(m)) => {
            let mut out: Vec<(String, Json)> = have.iter().map(|(k, v)| (k.clone(), m.iter().find(|(n, _)| n == k).map_or_else(|| v.clone(), |(_, u)| fill(v, u)))).collect();
            out.extend(m.iter().filter(|(k, _)| !have.iter().any(|(n, _)| n == k)).map(|(k, u)| (k.clone(), fill(&Json::Null, u))));
            Json::Obj(out)
        }
        (Json::Arr(a), Json::Arr(m)) => Json::Arr(a.iter().enumerate().map(|(i, v)| m.get(i).map_or_else(|| v.clone(), |u| fill(v, u))).collect()),
        _ => j.clone(),
    }
}

fn address(s: &str) -> Option<Addr> {
    let t = Target::parse(s).ok()?;
    let (res, key) = t.res?;
    Some(Addr { module: t.module, res, key: key.unwrap_or(crate::state::Key::None) })
}

fn action(c: &Json) -> (Action, bool) {
    let list: Vec<&str> = match c.get("actions") {
        Some(Json::Arr(a)) => a.iter().filter_map(Json::as_str).collect(),
        _ => Vec::new(),
    };
    match list[..] {
        ["create"] => (Action::Create, false),
        ["read"] => (Action::Read, false),
        ["update"] => (Action::Update, false),
        ["delete"] => (Action::Delete, false),
        ["forget"] => (Action::Forget, false),
        ["delete", "create"] => (Action::DeleteThenCreate, false),
        ["create", "delete"] => (Action::CreateThenDelete, true),
        ["forget", "create"] => (Action::ForgetThenCreate, false),
        ["create", "forget"] => (Action::CreateThenForget, true),
        _ => (Action::NoOp, false),
    }
}

fn reason(s: &str) -> Reason {
    match s {
        "replace_because_tainted" => Reason::Tainted,
        "replace_by_request" => Reason::Requested,
        "replace_by_triggers" => Reason::Triggers,
        "delete_because_no_resource_config" => Reason::NoConfig,
        "delete_because_no_module" => Reason::NoModule,
        "delete_because_wrong_repetition" => Reason::WrongRepetition,
        "delete_because_count_index" => Reason::CountIndex,
        "delete_because_each_key" => Reason::EachKey,
        "read_because_config_unknown" => Reason::ConfigUnknown,
        "read_because_dependency_pending" => Reason::DepPending,
        _ => Reason::None,
    }
}

fn list<'a>(j: &'a Json, k: &str) -> &'a [Json] {
    match j.get(k) {
        Some(Json::Arr(a)) => a,
        _ => &[],
    }
}

fn schema_of(plan: &Json, r: &Json) -> Result<Block, String> {
    let get = |k: &str| r.get(k).and_then(Json::as_str).unwrap_or("");
    let kind = if get("mode") == "data" { "data_source_schemas" } else { "resource_schemas" };
    let s = plan.get("provider_schemas").and_then(|p| p.get(get("provider_name"))).and_then(|p| p.get(kind)).and_then(|p| p.get(get("type")));
    block(s.and_then(|s| s.get("block")))
}

/// The human form of a plan given as JSON.
/// Renders a state the server sent as JSON.
pub fn render_state(s: &Session, state: &Json) -> Result<String, String> {
    use std::fmt::Write;
    let opts = crate::render::Opts { color: s.color, show_unchanged: true, hide_symbols: true, ..Default::default() };
    let mut out = String::new();
    let mut todo = vec![state.get("root_module").unwrap_or(&Json::Null)];
    while let Some(m) = todo.pop() {
        for r in list(m, "resources") {
            let text = |k: &str| r.get(k).and_then(Json::as_str).unwrap_or("");
            let schema = schema_of(state, r)?;
            let ty = schema.ty();
            let raw = r.get("values").unwrap_or(&Json::Null);
            let mut v = Value::from_json(raw, &ty).unwrap_or_else(|_| Value::from_plain_json(raw));
            if let Some(mask) = r.get("sensitive_values") {
                v = masked(v, mask, false);
            }
            let kind = if text("mode") == "data" { "data" } else { "resource" };
            let deposed = text("deposed_key");
            let tail = match deposed {
                "" if flag(r, "tainted") => " (tainted)".to_string(),
                "" => String::new(),
                k => format!(" (deposed object {k})"),
            };
            if !out.is_empty() {
                out.push('\n');
            }
            let _ = write!(out, "# {}:{tail}\n{kind} {} {} {}\n", text("address"), crate::value::go_quote(text("type")), crate::value::go_quote(text("name")), crate::render::resource(&schema, &v, &v, &[]).render(0, opts));
        }
        todo.extend(list(m, "child_modules").iter().rev());
    }
    let outputs = state.get("outputs").map(Json::as_obj).unwrap_or(&[]);
    if !outputs.is_empty() {
        out += "\n\nOutputs:\n\n";
        for (k, o) in outputs {
            let mut v = Value::from_plain_json(o.get("value").unwrap_or(&Json::Null));
            if flag(o, "sensitive") {
                v = v.marked(SENSITIVE);
            }
            let _ = writeln!(out, "{k} = {}", crate::render::typed(&v).render(0, opts));
        }
    }
    Ok(if out.is_empty() { "The state file is empty. No resources are represented.\n".into() } else { out })
}

pub fn render(s: &Session, plan: &Json, refresh_only: bool, errored: bool) -> Result<String, String> {
    // Schemas may sit a level down, as `terraform providers schema` has them.
    let mut plan = plan.clone();
    if let Some(inner) = plan.get("provider_schemas").and_then(|p| p.get("provider_schemas")).cloned() {
        if let Json::Obj(m) = &mut plan {
            m.retain(|(k, _)| k != "provider_schemas");
            m.push(("provider_schemas".into(), inner));
        }
    }
    let empty = Config { modules: vec![Module { dir: ".".into(), ..Default::default() }], warnings: Vec::new() };
    let mut opts = s.opts(BTreeMap::new());
    opts.refresh_only = refresh_only;
    let core = Core::new(empty, opts, BTreeMap::new(), State::default()).map_err(|d| d.into_iter().map(|d| d.summary).collect::<Vec<_>>().join(", "))?;
    let replace_paths = |c: &Json| list(c, "replace_paths").iter().filter_map(|p| {
        p.as_arr().iter().map(|k| match k.as_str() {
            Some(name) => Some(PStep::Attr(name.into())),
            None => Value::from_json(k, &Type::Dyn).ok().map(PStep::Index),
        }).collect::<Option<Vec<_>>>()
    }).collect();
    for r in list(&plan, "resource_changes") {
        let Some(c) = r.get("change") else { continue };
        let text = |k: &str| r.get(k).and_then(Json::as_str);
        let addr = text("address").and_then(address).ok_or("the plan names a resource in a way not understood")?;
        let schema = Arc::new(schema_of(&plan, r)?);
        let ty = schema.ty();
        let (action, cbd) = action(c);
        let import = c.get("importing").and_then(|i| i.get("id")).and_then(Json::as_str).map(|i| crate::imports::By::Id(i.into()));
        let change = Change {
            prev: text("previous_address").and_then(address), deposed: text("deposed").map(String::from), action, reason: reason(text("action_reason").unwrap_or("")),
            before: value(c, "before", &ty)?, after: value(c, "after", &ty)?, replace: replace_paths(c), private: Vec::new(),
            provider: text("provider_name").unwrap_or("").into(), import, generated: c.get("generated_config").and_then(Json::as_str).map(String::from), ids: (None, None), schema, cbd, addr,
        };
        lock(&core.changes).insert((change.addr.clone(), change.deposed.clone()), change);
    }
    // Drift is only shown when accepting it is what the plan is for, as what
    // depends on it cannot be worked out here.
    if refresh_only {
        for r in list(&plan, "resource_drift") {
            let Some(c) = r.get("change") else { continue };
            let Some(addr) = r.get("address").and_then(Json::as_str).and_then(address) else { continue };
            let schema = Arc::new(schema_of(&plan, r)?);
            let ty = schema.ty();
            lock(&core.drift).push(Drift { addr, before: value(c, "before", &ty)?, after: value(c, "after", &ty)?, ids: (None, None), schema });
        }
    }
    let outputs: Vec<OutputChange> = plan.get("output_changes").map(Json::as_obj).unwrap_or(&[]).iter().map(|(name, c)| {
        let (a, _) = action(c);
        let side = |k: &str| value(c, k, &Type::Dyn).unwrap_or_else(|_| Value::null(Type::Dyn));
        OutputChange { name: name.as_str().into(), before: (a != Action::Create).then(|| side("before")), after: (a != Action::Delete).then(|| side("after")) }
    }).filter(|o| !matches!((&o.before, &o.after), (Some(b), Some(a)) if b.raw_eq(a))).collect();
    Ok(crate::view::View { core: &core, color: s.color, width: s.width, errored, automation: s.automation }.plan(&outputs))
}
