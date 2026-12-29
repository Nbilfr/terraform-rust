//! Saved plans: everything needed to carry out exactly what was shown.

use crate::core::{lock, Change, Core, Drift, Opts, Reason};
use crate::graph::ProvRef;
use crate::json::Json;
use crate::plan::OutputChange;
use crate::render::{Action, Path as VPath};
use crate::state::{self, marked_paths, parse_path, path_json, update_path, Addr, Key, State, Target};
use crate::value::{Str, Type, Value, SENSITIVE};
use crate::wire::{pack, unpack};
use base64::engine::general_purpose::STANDARD;
use base64::Engine;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::Path;

const FORMAT: &str = "terraform-rs-plan-1";

const ACTIONS: [(&str, Action); 10] = [
    ("no-op", Action::NoOp), ("create", Action::Create), ("read", Action::Read), ("update", Action::Update),
    ("delete-create", Action::DeleteThenCreate), ("create-delete", Action::CreateThenDelete), ("forget-create", Action::ForgetThenCreate), ("create-forget", Action::CreateThenForget), ("delete", Action::Delete), ("forget", Action::Forget),
];

pub const REASONS: [(&str, Reason); 11] = [
    ("", Reason::None), ("replace_because_tainted", Reason::Tainted), ("replace_by_request", Reason::Requested), ("replace_by_triggers", Reason::Triggers),
    ("delete_because_no_resource_config", Reason::NoConfig), ("delete_because_no_module", Reason::NoModule), ("delete_because_wrong_repetition", Reason::WrongRepetition),
    ("delete_because_count_index", Reason::CountIndex), ("delete_because_each_key", Reason::EachKey), ("read_because_config_unknown", Reason::ConfigUnknown),
    ("read_because_dependency_pending", Reason::DepPending),
];

pub struct Saved {
    /// Planning did not get to its end.
    pub errored: bool,
    /// Ephemeral variables that had a value.
    pub apply_time: Vec<Str>,
    pub opts: Opts,
    pub config: String,
    pub prior: State,
    pub state: State,
    doc: Json,
}

fn o(items: Vec<(&str, Json)>) -> Json {
    Json::Obj(items.into_iter().map(|(k, v)| (k.into(), v)).collect())
}

fn value(v: &Value) -> Json {
    o(vec![
        ("t", v.ty.to_json()),
        ("v", Json::str(STANDARD.encode(pack(&v.unmark_deep(), &v.ty)))),
        ("s", Json::Arr(marked_paths(v).iter().map(path_json).collect())),
    ])
}

fn parse_value(j: &Json) -> Option<Value> {
    let ty = Type::from_json(j.get("t")?).ok()?;
    let v = unpack(&STANDARD.decode(j.get("v")?.as_str()?).ok()?, &ty).ok()?;
    let paths = j.get("s")?.as_arr().iter().filter_map(parse_path);
    Some(paths.fold(v, |v, p| update_path(&v, &p, &|x| x.clone().marked(SENSITIVE))))
}

/// Identifies the configuration a plan was made from.
pub fn digest(core: &Core) -> String {
    let mut h = Sha256::new();
    for m in &core.cfg.modules {
        let mut files: Vec<_> = std::fs::read_dir(&m.dir).into_iter().flatten().flatten().map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|e| e == "tf") || p.to_string_lossy().ends_with(".tf.json")).collect();
        files.sort();
        for f in files {
            let data = std::fs::read(&f).unwrap_or_default();
            h.update(f.file_name().unwrap_or_default().to_string_lossy().as_bytes());
            h.update((data.len() as u64).to_le_bytes());
            h.update(data);
        }
    }
    h.update(std::fs::read(crate::registry::LOCK_FILE).unwrap_or_default());
    h.finalize().iter().map(|b| format!("{b:02x}")).collect()
}

pub fn target_str(t: &Target) -> String {
    let m = state::mod_str(&t.module);
    let text = match &t.res {
        Some((r, k)) => format!("{m}{}{r}{}", if m.is_empty() { "" } else { "." }, k.clone().unwrap_or(Key::None)),
        None => m,
    };
    text.replace(state::WILD, "*")
}

pub fn save(path: &Path, core: &Core, outputs: &[OutputChange]) -> Result<(), String> {
    let c = &core.opts;
    let strs = |v: Vec<String>| Json::Arr(v.into_iter().map(Json::str).collect());
    let opt = |v: &Option<Value>| v.as_ref().map_or(Json::Null, value);
    // Ephemeral values must never reach the disk.
    let passing = |k: &Str| core.cfg.modules[0].vars.get(k).is_some_and(|v| v.ephemeral);
    let changes = lock(&core.changes).values().map(|c| {
        o(vec![
            ("addr", Json::str(c.addr.to_string())),
            ("prev", c.prev.as_ref().map_or(Json::Null, |p| Json::str(p.to_string()))),
            ("deposed", c.deposed.as_ref().map_or(Json::Null, Json::str)),
            ("action", Json::str(ACTIONS.iter().find(|(_, a)| *a == c.action).map_or("", |a| a.0))),
            ("reason", Json::str(REASONS.iter().find(|(_, r)| *r == c.reason).map_or("", |a| a.0))),
            ("before", value(&c.before)),
            ("after", value(&c.after)),
            ("replace", Json::Arr(c.replace.iter().map(path_json).collect())),
            ("private", Json::str(STANDARD.encode(&c.private))),
            ("provider", Json::str(&c.provider)),
            ("import", match &c.import { Some(crate::imports::By::Id(i)) => Json::str(i), _ => Json::Null }),
            ("import_identity", match &c.import { Some(crate::imports::By::Identity(v)) => value(v), _ => Json::Null }),
            ("generated", c.generated.as_ref().map_or(Json::Null, Json::str)),
            ("ids", Json::Arr(vec![opt(&c.ids.0), opt(&c.ids.1)])),
            ("cbd", Json::Bool(c.cbd)),
        ])
    }).collect();
    let drift = lock(&core.drift).iter().map(|d| {
        let p = core.prior.resources.get(&d.addr).map_or("", |i| &i.provider);
        o(vec![("addr", Json::str(d.addr.to_string())), ("before", value(&d.before)), ("after", value(&d.after)), ("ids", Json::Arr(vec![opt(&d.ids.0), opt(&d.ids.1)])), ("provider", Json::str(p))])
    }).collect();
    let invocations = lock(&core.invocations).iter().map(|i| {
        use crate::actions::By;
        let place = Addr { module: i.act.module.clone(), res: crate::config::ResKey { data: false, ty: i.act.ty.clone(), name: i.act.name.clone() }, key: i.act.key.clone() };
        let mut j = vec![("action", Json::str(place.to_string())), ("provider", Json::str(&i.provider)), ("config", value(&i.config))];
        match &i.by {
            By::Trigger { res, block, index, event, on_failure } => j.extend([
                ("resource", Json::str(res.to_string())), ("block", Json::int(*block as i64)), ("index", Json::int(*index as i64)), ("event", Json::str(event.name())),
                ("on_failure", Json::str(crate::actions::FAILURES.iter().find(|f| f.0 == *on_failure).map_or("", |f| f.1))),
            ]),
            By::Cli(c) => j.extend(c.iter().map(|c| ("caller", Json::str(c.to_string())))),
        }
        o(j)
    }).collect();
    let values = lock(&core.values).iter().map(|((m, r), vals)| {
        let items = vals.iter().map(|(k, v)| o(vec![("k", k.value().map_or(Json::Null, |k| k.to_plain_json())), ("v", value(v))])).collect();
        let m = state::mod_str(m);
        o(vec![("res", Json::str(format!("{m}{}{r}", if m.is_empty() { "" } else { "." }))), ("items", Json::Arr(items))])
    }).collect();
    let doc = o(vec![
        ("format", Json::str(FORMAT)),
        ("terraform_version", Json::str(crate::config::VERSION_FULL)),
        ("config", Json::str(digest(core))),
        ("workspace", Json::str(&c.workspace)),
        ("errored", Json::Bool(core.failed())),
        ("apply_time", strs(c.vars.iter().filter(|(k, v)| passing(k) && !v.is_null()).map(|(k, _)| k.to_string()).collect())),
        ("destroy", Json::Bool(c.destroy)),
        ("refresh_only", Json::Bool(c.refresh_only)),
        ("plan_time", Json::int(c.plan_time)),
        ("targets", strs(c.targets.iter().map(target_str).collect())),
        ("excludes", strs(c.excludes.iter().map(target_str).collect())),
        ("replace", strs(c.replace.iter().map(|a| a.to_string()).collect())),
        ("vars", Json::Obj(c.vars.iter().filter(|(k, _)| !passing(k)).map(|(k, v)| (k.to_string(), value(v))).collect())),
        ("prior", core.prior.to_json()),
        ("state", lock(&core.state).to_json()),
        ("changes", Json::Arr(changes)),
        ("drift", Json::Arr(drift)),
        ("invocations", Json::Arr(invocations)),
        ("invoke", c.invoke.as_ref().map_or(Json::Null, |t| Json::str(crate::actions::target_text(t)))),
        ("values", Json::Arr(values)),
        ("outputs", Json::Arr(outputs.iter().map(|x| o(vec![("name", Json::str(&*x.name)), ("before", opt(&x.before)), ("after", opt(&x.after))])).collect())),
    ]);
    let mut text = doc.compact();
    if let Some(p) = state::passphrase() {
        text = state::encrypt(&text, &p)?;
    }
    crate::registry::write_atomic(path, text.as_bytes()).map_err(|e| format!("open {}: {}", path.display(), crate::registry::plain(&e)))
}

/// Why something is not a plan.
pub fn refusal(path: &Path) -> String {
    if std::fs::read(path).is_ok_and(|d| d.starts_with(b"tfplan")) {
        return "the given plan file was created by an earlier version of Terraform; plan files cannot be shared between different Terraform versions".into();
    }
    let cloud = if path.is_dir() {
        format!("read {}: {}", path.display(), if cfg!(windows) { "Incorrect function." } else { "is a directory" })
    } else {
        match std::fs::read(path).map(|d| Json::parse(&String::from_utf8_lossy(&d)).err()) {
            Ok(Some(e)) => e,
            Ok(None) => "invalid remote plan format, must be 1".into(),
            Err(e) => format!("open {}: {}", path.display(), crate::registry::plain(&e)),
        }
    };
    format!("couldn't load the provided path as either a local plan file (zip: not a valid zip file) or a saved cloud plan ({cloud})")
}

/// Reads a saved plan, or `None` if the file is something else.
pub fn open(path: &Path) -> Result<Option<Saved>, String> {
    let data = std::fs::read(path).map_err(|e| format!("open {}: {e}", path.display()))?;
    if data.starts_with(b"tfplan") {
        return Err(refusal(path));
    }
    if data.starts_with(b"PK") {
        return Err("This plan file was written by the original Terraform. Create a new plan with this program and apply that instead.".into());
    }
    let Ok(text) = String::from_utf8(data) else { return Ok(None) };
    let text = state::decrypt(&text)?;
    let Ok(doc) = Json::parse(&text) else { return Ok(None) };
    if doc.get("format").and_then(Json::as_str) != Some(FORMAT) {
        return Ok(None);
    }
    let bad = || "the plan file is damaged".to_string();
    let flag = |k: &str| doc.get(k).and_then(Json::as_bool).unwrap_or(false);
    let list = |k: &str| doc.get(k).map(Json::as_arr).unwrap_or(&[]).iter().filter_map(|j| j.as_str().map(String::from)).collect::<Vec<_>>();
    let targets = |k: &str| list(k).iter().map(|t| Target::parse(&state::mark_wild(t))).collect::<Result<Vec<_>, _>>();
    let vars = doc.get("vars").map(Json::as_obj).unwrap_or(&[]).iter().map(|(k, v)| Some((Str::from(k.as_str()), parse_value(v)?))).collect::<Option<BTreeMap<_, _>>>().ok_or_else(bad)?;
    let opts = Opts {
        parallelism: 10, minimal: false, refresh: true, destroy: flag("destroy"), refresh_only: flag("refresh_only"), targets: targets("targets")?, excludes: targets("excludes")?,
        replace: targets("replace")?.iter().filter_map(|t| t.instance()).collect(), generate: None, invoke: doc.get("invoke").and_then(Json::as_str).map(crate::actions::parse_target).transpose()?, workspace: doc.get("workspace").and_then(Json::as_str).ok_or_else(bad)?.into(),
        color: true, vars, plan_time: doc.get("plan_time").and_then(Json::as_i64).ok_or_else(bad)?,
    };
    let st = |k: &str| State::parse(&doc.get(k).ok_or_else(bad)?.compact());
    let config = doc.get("config").and_then(Json::as_str).ok_or_else(bad)?.into();
    Ok(Some(Saved { opts, errored: flag("errored"), apply_time: list("apply_time").iter().map(|n| n.as_str().into()).collect(), config, prior: st("prior")?, state: st("state")?, doc }))
}

impl Saved {
    /// Loads the planned changes into a core made from the same configuration.
    pub fn restore(&self, core: &mut Core) -> Result<Vec<OutputChange>, String> {
        let bad = || "the plan file is damaged".to_string();
        core.prior = self.prior.clone();
        *lock(&core.state) = self.state.clone();
        let s = |j: &Json, k: &str| j.get(k).and_then(Json::as_str).map(String::from);
        let addr = |t: &str| Target::parse(t).ok().and_then(|t| t.instance());
        let ids = |j: &Json| {
            let v = j.get("ids").map(Json::as_arr).unwrap_or(&[]);
            (v.first().and_then(parse_value), v.get(1).and_then(parse_value))
        };
        let schema = |core: &Core, provider: &str, a: &Addr| {
            let failed = || format!("cannot load the provider for {a}");
            let p = core.provider(&ProvRef::from_state(&core.cfg, provider).ok_or_else(failed)?).map_err(|()| failed())?;
            core.schema(&p, &a.res, None).map_err(|()| failed())
        };
        // Schemas do not need a configured provider, and configuring one can
        // depend on values that this plan is about to create.
        core.enter(crate::core::Phase::Validate);
        for c in self.doc.get("changes").map(Json::as_arr).unwrap_or(&[]) {
            let a = s(c, "addr").and_then(|a| addr(&a)).ok_or_else(bad)?;
            let provider = s(c, "provider").ok_or_else(bad)?;
            let deposed = s(c, "deposed");
            let paths: Vec<VPath> = c.get("replace").map(Json::as_arr).unwrap_or(&[]).iter().filter_map(parse_path).collect();
            let ch = Change {
                addr: a.clone(),
                prev: s(c, "prev").and_then(|a| addr(&a)),
                deposed: deposed.clone(),
                action: s(c, "action").and_then(|n| ACTIONS.iter().find(|(k, _)| *k == n)).ok_or_else(bad)?.1,
                reason: s(c, "reason").and_then(|n| REASONS.iter().find(|(k, _)| *k == n)).ok_or_else(bad)?.1.clone(),
                before: c.get("before").and_then(parse_value).ok_or_else(bad)?,
                after: c.get("after").and_then(parse_value).ok_or_else(bad)?,
                replace: paths,
                private: STANDARD.decode(s(c, "private").unwrap_or_default()).map_err(|_| bad())?,
                schema: schema(core, &provider, &a)?,
                provider,
                import: s(c, "import").map(crate::imports::By::Id).or_else(|| c.get("import_identity").and_then(parse_value).map(crate::imports::By::Identity)),
                generated: s(c, "generated"),
                ids: ids(c),
                cbd: c.get("cbd").and_then(Json::as_bool).unwrap_or(false),
            };
            lock(&core.changes).insert((a, deposed), ch);
        }
        for d in self.doc.get("drift").map(Json::as_arr).unwrap_or(&[]) {
            let a = s(d, "addr").and_then(|a| addr(&a)).ok_or_else(bad)?;
            let schema = schema(core, &s(d, "provider").ok_or_else(bad)?, &a)?;
            let (before, after) = (d.get("before").and_then(parse_value).ok_or_else(bad)?, d.get("after").and_then(parse_value).ok_or_else(bad)?);
            lock(&core.drift).push(Drift { addr: a, before, after, ids: ids(d), schema });
        }
        for i in self.doc.get("invocations").map(Json::as_arr).unwrap_or(&[]) {
            use crate::actions::{By, EVENTS, FAILURES};
            let a = s(i, "action").and_then(|a| addr(&a)).ok_or_else(bad)?;
            let provider = s(i, "provider").ok_or_else(bad)?;
            let failed = || format!("cannot load the provider for action.{a}");
            let p = core.provider(&ProvRef::from_state(&core.cfg, &provider).ok_or_else(failed)?).map_err(|()| failed())?;
            let schema = p.section(11, &a.res.ty).ok_or_else(failed)?;
            let by = match s(i, "resource") {
                None => By::Cli(s(i, "caller").and_then(|a| addr(&a))),
                Some(r) => By::Trigger {
                    res: addr(&r).ok_or_else(bad)?,
                    block: i.get("block").and_then(Json::as_i64).ok_or_else(bad)? as usize,
                    index: i.get("index").and_then(Json::as_i64).ok_or_else(bad)? as usize,
                    event: s(i, "event").and_then(|n| EVENTS.iter().find(|e| e.2 == n)).ok_or_else(bad)?.0,
                    on_failure: s(i, "on_failure").and_then(|n| FAILURES.iter().find(|f| f.1 == n)).ok_or_else(bad)?.0,
                },
            };
            let act = crate::actions::Act { module: a.module, ty: a.res.ty, name: a.res.name, key: a.key };
            lock(&core.invocations).push(crate::actions::Invocation { act, provider, schema, config: i.get("config").and_then(parse_value).ok_or_else(bad)?, by });
        }
        for r in self.doc.get("values").map(Json::as_arr).unwrap_or(&[]) {
            let a = s(r, "res").and_then(|a| addr(&a)).ok_or_else(bad)?;
            let mut m = BTreeMap::new();
            for i in r.get("items").map(Json::as_arr).unwrap_or(&[]) {
                let k = match i.get("k") {
                    Some(Json::Str(s)) => Key::Str(s.as_str().into()),
                    Some(Json::Null) | None => Key::None,
                    Some(n) => Key::Int(n.as_i64().ok_or_else(bad)?),
                };
                m.insert(k, i.get("v").and_then(parse_value).ok_or_else(bad)?);
            }
            lock(&core.values).insert((a.module, a.res), m);
        }
        core.enter(crate::core::Phase::Plan);
        self.doc.get("outputs").map(Json::as_arr).unwrap_or(&[]).iter().map(|x| {
            let v = |k: &str| x.get(k).and_then(parse_value);
            Ok(OutputChange { name: s(x, "name").ok_or_else(bad)?.as_str().into(), before: v("before"), after: v("after") })
        }).collect()
    }
}
