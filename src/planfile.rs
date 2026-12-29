//! Saved plans, in the archive format of the original: the planned changes as
//! a protocol buffer message, the states they belong to, the configuration
//! and the dependency locks.

use crate::core::{lock, Change, Core, Drift, Opts, Reason};
use crate::graph::ProvRef;
use crate::json::Json;
use crate::modules::Manifest;
use crate::plan::OutputChange;
use crate::render::{Action, PStep, Path as VPath};
use crate::snapshot::{self, Snapshot};
use crate::state::{self, marked_paths, update_path, Addr, Key, State, Target};
use crate::value::{Str, Type, Value, SENSITIVE};
use crate::wire::{field, pack, unpack, unpack_implied, Field, Fields, Msg};
use base64::engine::general_purpose::STANDARD;
use base64::Engine;
use std::collections::BTreeMap;
use std::io::{Cursor, Read, Write};
use std::path::Path;

const VERSION: i64 = 3;

/// Actions by their number in the message.
const ACTIONS: [(i64, Action); 10] = [
    (0, Action::NoOp), (1, Action::Create), (2, Action::Read), (3, Action::Update), (5, Action::Delete),
    (6, Action::DeleteThenCreate), (7, Action::CreateThenDelete), (8, Action::Forget), (9, Action::CreateThenForget), (10, Action::ForgetThenCreate),
];

/// The reasons as machine-readable output spells them.
pub const REASONS: [(&str, Reason); 11] = [
    ("", Reason::None), ("replace_because_tainted", Reason::Tainted), ("replace_by_request", Reason::Requested), ("replace_by_triggers", Reason::Triggers),
    ("delete_because_no_resource_config", Reason::NoConfig), ("delete_because_no_module", Reason::NoModule), ("delete_because_wrong_repetition", Reason::WrongRepetition),
    ("delete_because_count_index", Reason::CountIndex), ("delete_because_each_key", Reason::EachKey), ("read_because_config_unknown", Reason::ConfigUnknown),
    ("read_because_dependency_pending", Reason::DepPending),
];

/// A change being replaced without a more particular reason.
const CANNOT_UPDATE: i64 = 3;

fn reason_number(r: &Reason) -> i64 {
    match r {
        Reason::None => 0,
        Reason::Tainted => 1,
        Reason::Requested => 2,
        Reason::NoConfig => 4,
        Reason::WrongRepetition => 5,
        Reason::CountIndex => 6,
        Reason::EachKey => 7,
        Reason::NoModule => 8,
        Reason::Triggers => 9,
        Reason::ConfigUnknown => 10,
        Reason::DepPending => 11,
    }
}

fn reason_of(n: i64) -> Result<Reason, String> {
    Ok(match n {
        0 | CANNOT_UPDATE => Reason::None,
        1 => Reason::Tainted,
        2 => Reason::Requested,
        4 | 12 => Reason::NoConfig,
        5 => Reason::WrongRepetition,
        6 => Reason::CountIndex,
        7 => Reason::EachKey,
        8 => Reason::NoModule,
        9 => Reason::Triggers,
        10 | 13 => Reason::ConfigUnknown,
        11 => Reason::DepPending,
        n => return Err(format!("resource has invalid action reason {n}")),
    })
}

const CHECK_KINDS: [(i64, &str); 4] = [(1, "resource"), (2, "output"), (3, "check"), (4, "var")];
const STATUSES: [(i64, &str); 4] = [(0, "unknown"), (1, "pass"), (2, "fail"), (3, "error")];

pub struct Saved {
    /// Planning did not get to its end.
    pub errored: bool,
    /// Ephemeral variables that had a value.
    pub apply_time: Vec<Str>,
    pub opts: Opts,
    /// The dependency locks the plan was made with.
    pub locks: Vec<u8>,
    pub prior: State,
    pub state: State,
    plan: Vec<u8>,
}

/// What a plan has to record about where the state is kept.
pub struct Backend {
    pub kind: String,
    pub config: BTreeMap<Str, Value>,
}

impl Backend {
    /// What the last `init` recorded, or the local backend with no settings.
    pub fn recorded(data: &Path) -> Backend {
        let saved = std::fs::read_to_string(data.join("terraform.tfstate")).ok().and_then(|t| Json::parse(&t).ok());
        let found = saved.as_ref().and_then(|j| j.get("backend")).and_then(|b| {
            let config = b.get("config").map(Json::as_obj).unwrap_or(&[]).iter().map(|(k, v)| (Str::from(k.as_str()), Value::from_plain_json(v))).collect();
            Some(Backend { kind: b.get("type")?.as_str()?.into(), config })
        });
        found.unwrap_or_else(|| Backend { kind: "local".into(), config: [("path".into(), Value::null(Type::Str)), ("workspace_dir".into(), Value::null(Type::Str))].into() })
    }
}

fn dynamic(v: &Value, ty: &Type) -> Vec<u8> {
    Msg::new().bytes(1, &pack(&v.unmark_deep(), ty)).0
}

fn msgpack(msg: &[u8]) -> Result<&[u8], String> {
    match field(msg, 1) {
        Some(f) if !f.bytes().is_empty() => Ok(f.bytes()),
        _ => Err("dynamic value does not have msgpack serialization".into()),
    }
}

fn path_msg(p: &VPath) -> Vec<u8> {
    p.iter().fold(Msg::new(), |m, s| {
        let step = match s {
            PStep::Attr(n) => Msg::new().str(1, n),
            PStep::Index(v) => Msg::new().msg(2, &dynamic(v, &v.ty)),
        };
        m.msg(1, &step.0)
    }).0
}

fn path_of(msg: &[u8]) -> Result<VPath, String> {
    Fields(msg).filter(|(n, _)| *n == 1).map(|(_, step)| {
        Ok(match Fields(step.bytes()).next() {
            Some((1, name)) => PStep::Attr(name.str().into()),
            Some((2, key)) => PStep::Index(unpack_implied(msgpack(key.bytes())?)?),
            _ => return Err("path step has no selector".into()),
        })
    }).collect()
}

fn all(msg: &[u8], num: u32) -> impl Iterator<Item = &[u8]> {
    Fields(msg).filter(move |(n, _)| *n == num).map(|(_, f)| f.bytes())
}

fn text(msg: &[u8], num: u32) -> &str {
    field(msg, num).map_or("", Field::str)
}

fn number(msg: &[u8], num: u32) -> i64 {
    field(msg, num).map_or(0, Field::int)
}

/// The parts of a change that both resources and outputs have.
struct Delta<'a> {
    action: Action,
    before: &'a Value,
    after: &'a Value,
    ty: &'a Type,
}

fn change_msg(d: Delta) -> Msg {
    let code = ACTIONS.iter().find(|a| a.1 == d.action).map_or(0, |a| a.0);
    let mut m = Msg::new().int(1, code);
    let (before, after) = match d.action {
        Action::Create => (false, true),
        Action::NoOp | Action::Delete | Action::Forget => (true, false),
        _ => (true, true),
    };
    if before {
        m = m.msg(2, &dynamic(d.before, d.ty));
    }
    if after {
        m = m.msg(2, &dynamic(d.after, d.ty));
    }
    for (field, v) in [(3, d.before), (4, d.after)] {
        for p in marked_paths(v) {
            m = m.msg(field, &path_msg(&p));
        }
    }
    m
}

/// Both sides of a change message, with their marks put back.
fn sides(msg: &[u8], ty: &Type) -> Result<(Action, Value, Value), String> {
    let action = ACTIONS.iter().find(|a| a.0 == number(msg, 1)).ok_or("invalid change action")?.1;
    let values: Vec<&[u8]> = all(msg, 2).collect();
    let value = |i: usize, paths: u32| -> Result<Value, String> {
        let v = values.get(i).ok_or_else(|| format!("incorrect number of values ({}) for change", values.len()))?;
        let v = unpack(msgpack(v)?, ty)?;
        all(msg, paths).try_fold(v, |v, p| Ok(update_path(&v, &path_of(p)?, &|x| x.clone().marked(SENSITIVE))))
    };
    let null = || Value::null(ty.clone());
    Ok(match action {
        Action::Create => (action, null(), value(0, 4)?),
        Action::Delete | Action::Forget => (action, value(0, 3)?, null()),
        Action::NoOp => (action, value(0, 3)?, value(0, 4)?),
        _ => (action, value(0, 3)?, value(1, 4)?),
    })
}

struct ResourceMsg<'a> {
    addr: &'a Addr,
    prev: Option<&'a Addr>,
    deposed: Option<&'a str>,
    provider: &'a str,
    change: Msg,
    private: &'a [u8],
    replace: &'a [VPath],
    reason: i64,
}

fn resource_msg(r: ResourceMsg) -> Vec<u8> {
    let mut m = Msg::new().str(13, &r.addr.to_string());
    if let Some(p) = r.prev.filter(|p| *p != r.addr) {
        m = m.str(14, &p.to_string());
    }
    m = m.str(7, r.deposed.unwrap_or("")).str(8, r.provider).msg(9, &r.change.0).bytes(10, r.private);
    for p in r.replace {
        m = m.msg(11, &path_msg(p));
    }
    m.int(12, r.reason).0
}

fn checks_msgs(checks: &Json) -> Vec<Vec<u8>> {
    let s = |j: &Json, k: &str| j.get(k).and_then(Json::as_str).unwrap_or("").to_string();
    let status = |j: &Json| STATUSES.iter().find(|x| x.1 == s(j, "status")).map_or(0, |x| x.0);
    checks.as_arr().iter().map(|c| {
        let kind = CHECK_KINDS.iter().find(|x| x.1 == s(c, "object_kind")).map_or(0, |x| x.0);
        let mut m = Msg::new().int(1, kind).str(2, &s(c, "config_addr")).int(3, status(c));
        for o in c.get("objects").map(Json::as_arr).unwrap_or(&[]) {
            let mut one = Msg::new().str(1, &s(o, "object_addr")).int(2, status(o));
            for f in o.get("failure_messages").map(Json::as_arr).unwrap_or(&[]) {
                one = one.str(3, f.as_str().unwrap_or(""));
            }
            m = m.msg(4, &one.0);
        }
        m.0
    }).collect()
}

fn checks_of(plan: &[u8]) -> Option<Json> {
    let o = |items: Vec<(&str, Json)>| Json::Obj(items.into_iter().map(|(k, v)| (k.into(), v)).collect());
    let status = |m: &[u8], n: u32| Json::str(STATUSES.iter().find(|x| x.0 == number(m, n)).map_or("unknown", |x| x.1));
    let found: Vec<Json> = all(plan, 19).map(|c| {
        let mut items = vec![
            ("object_kind", Json::str(CHECK_KINDS.iter().find(|x| x.0 == number(c, 1)).map_or("", |x| x.1))),
            ("config_addr", Json::str(text(c, 2))),
            ("status", status(c, 3)),
        ];
        let objects: Vec<Json> = all(c, 4).map(|x| {
            let mut one = vec![("object_addr", Json::str(text(x, 1))), ("status", status(x, 2))];
            let said: Vec<Json> = all(x, 3).map(|f| Json::str(String::from_utf8_lossy(f))).collect();
            if !said.is_empty() {
                one.push(("failure_messages", Json::Arr(said)));
            }
            o(one)
        }).collect();
        items.push(("objects", if objects.is_empty() { Json::Null } else { Json::Arr(objects) }));
        o(items)
    }).collect();
    (!found.is_empty()).then(|| Json::Arr(found))
}

pub fn target_str(t: &Target) -> String {
    let m = state::mod_str(&t.module);
    let text = match &t.res {
        Some((r, k)) => format!("{m}{}{r}{}", if m.is_empty() { "" } else { "." }, k.clone().unwrap_or(Key::None)),
        None => m,
    };
    text.replace(state::WILD, "*")
}

fn message(core: &Core, outputs: &[OutputChange], backend: &Backend) -> Vec<u8> {
    let c = &core.opts;
    let mode = if c.destroy { 1 } else if c.refresh_only { 2 } else { 0 };
    // Not kept locked: working out what the changes rest on reads them again.
    let changes = lock(&core.changes).clone();
    let errored = core.failed();
    let applyable = !errored && (changes.values().any(|c| c.action != Action::NoOp || c.prev.is_some() || c.import.is_some()) || !lock(&core.invocations).is_empty() || outputs.iter().any(|o| !matches!((&o.before, &o.after), (Some(a), Some(b)) if a.raw_eq(b))) || (c.refresh_only && !lock(&core.drift).is_empty()));
    let mut m = Msg::new().int(1, VERSION).int(17, mode).int(25, applyable.into()).int(26, (!errored && c.targets.is_empty() && c.excludes.is_empty()).into()).int(20, errored.into());
    // Ephemeral values must never reach the disk.
    let passing = |k: &Str| core.cfg.modules[0].vars.get(k).is_some_and(|v| v.ephemeral);
    for (k, v) in c.vars.iter().filter(|(k, _)| !passing(k)) {
        m = m.msg(2, &Msg::new().str(1, k).msg(2, &dynamic(v, &Type::Dyn)).0);
    }
    for (k, _) in c.vars.iter().filter(|(k, v)| passing(k) && !v.is_null()) {
        m = m.str(28, k);
    }
    for ch in changes.values() {
        let ty = ch.schema.ty();
        let mut change = change_msg(Delta { action: ch.action, before: &ch.before, after: &ch.after, ty: &ty });
        match &ch.import {
            Some(crate::imports::By::Id(i)) => change = change.msg(5, &Msg::new().str(1, i).0),
            Some(crate::imports::By::Identity(v)) => change = change.msg(5, &Msg::new().msg(3, &dynamic(v, &v.ty)).0),
            None => {}
        }
        change = change.str(6, ch.generated.as_deref().unwrap_or(""));
        for (field, id) in [(7, &ch.ids.0), (8, &ch.ids.1)] {
            if let Some(v) = id.as_ref().filter(|v| !v.is_null()) {
                change = change.msg(field, &dynamic(v, &v.ty));
            }
        }
        let reason = if ch.action.is_replace() && ch.reason == Reason::None { CANNOT_UPDATE } else { reason_number(&ch.reason) };
        m = m.msg(3, &resource_msg(ResourceMsg { addr: &ch.addr, prev: ch.prev.as_ref(), deposed: ch.deposed.as_deref(), provider: &ch.provider, change, private: &ch.private, replace: &ch.replace, reason }));
    }
    for d in lock(&core.drift).iter() {
        let ty = d.schema.ty();
        let action = if d.after.is_null() { Action::Delete } else { Action::Update };
        let provider = core.prior.resources.get(&d.addr).map_or("", |i| &i.provider);
        let change = change_msg(Delta { action, before: &d.before, after: &d.after, ty: &ty });
        m = m.msg(18, &resource_msg(ResourceMsg { addr: &d.addr, prev: None, deposed: None, provider, change, private: &[], replace: &[], reason: 0 }));
    }
    for o in outputs {
        let none = Value::null(Type::Dyn);
        let (action, before, after) = match (&o.before, &o.after) {
            (None, Some(a)) => (Action::Create, &none, a),
            (Some(b), None) => (Action::Delete, b, &none),
            (Some(b), Some(a)) => (if a.raw_eq(b) { Action::NoOp } else { Action::Update }, b, a),
            (None, None) => (Action::NoOp, &none, &none),
        };
        let sensitive = before.deep_marks() & SENSITIVE != 0 || after.deep_marks() & SENSITIVE != 0 || core.cfg.modules[0].outputs.get(&o.name).is_some_and(|x| x.sensitive);
        let change = change_msg(Delta { action, before, after, ty: &Type::Dyn });
        m = m.msg(4, &Msg::new().str(1, &o.name).msg(2, &change.0).int(3, sensitive.into()).0);
    }
    let checks = lock(&core.state).checks.clone();
    for c in checks.iter().flat_map(checks_msgs) {
        m = m.msg(19, &c);
    }
    for i in lock(&core.invocations).iter() {
        use crate::actions::By;
        let place = Addr { module: i.act.module.clone(), res: crate::config::ResKey { data: false, ty: i.act.ty.clone(), name: i.act.name.clone() }, key: i.act.key.clone() };
        let ty = i.schema.ty();
        let module = state::mod_str(&place.module);
        let addr = format!("{module}{}action.{}.{}{}", if module.is_empty() { "" } else { "." }, i.act.ty, i.act.name, i.act.key);
        let mut x = Msg::new().str(1, &addr).str(2, &i.provider).msg(4, &dynamic(&i.config, &ty));
        for p in marked_paths(&i.config) {
            x = x.msg(5, &path_msg(&p));
        }
        x = match &i.by {
            By::Trigger { res, block, index, event, on_failure } => {
                let event = crate::actions::EVENTS.iter().position(|e| e.0 == *event).map_or(0, |n| n as i64 + 1);
                let failure = crate::actions::FAILURES.iter().position(|f| f.0 == *on_failure).unwrap_or(0) as i64;
                x.msg(6, &Msg::new().str(1, &res.to_string()).int(2, event).int(3, *block as i64).int(4, *index as i64).int(5, failure).0)
            }
            By::Cli(caller) => x.msg(7, &Msg::new().str(1, &caller.as_ref().map_or(String::new(), Addr::to_string)).0),
        };
        m = m.msg(30, &x.0);
    }
    for t in &c.targets {
        m = m.str(5, &target_str(t));
    }
    if let Some(t) = &c.invoke {
        m = m.str(32, &crate::actions::target_text(t));
    }
    for a in &c.replace {
        m = m.str(16, &a.to_string());
    }
    m = m.str(14, crate::config::VERSION_FULL);
    let ty = Type::object(backend.config.iter().map(|(k, v)| (k.clone(), v.ty.clone())).collect());
    let config = Value::object(backend.config.clone());
    m = m.msg(13, &Msg::new().str(1, &backend.kind).msg(2, &dynamic(&config, &ty)).str(3, &c.workspace).0);
    for r in crate::analysis::relevant(core, outputs) {
        let Some(resource) = r.get("resource").and_then(Json::as_str) else { continue };
        let steps: VPath = r.get("attribute").map(Json::as_arr).unwrap_or(&[]).iter().map(|s| match s {
            Json::Str(n) => PStep::Attr(n.as_str().into()),
            n => PStep::Index(Value::int(n.as_i64().unwrap_or(0))),
        }).collect();
        m = m.msg(15, &Msg::new().str(1, resource).msg(2, &path_msg(&steps)).0);
    }
    m.str(21, &crate::funcs::rfc3339(c.plan_time)).0
}

/// The configuration as it is now, module by module.
fn snapshot_of(core: &Core, manifest: &Manifest) -> Result<Snapshot, String> {
    let mut out = Snapshot::new();
    for module in &core.cfg.modules {
        let key = module.path.iter().map(|p| &**p).collect::<Vec<_>>().join(".");
        let installed = manifest.entry(&key);
        let mut m = snapshot::Module {
            dir: if key.is_empty() { ".".into() } else { module.dir.display().to_string().replace('\\', "/") },
            source: installed.map_or(String::new(), |e| e.0.to_string()),
            version: installed.and_then(|e| e.1.map(String::from)),
            files: BTreeMap::new(),
        };
        for path in crate::config::module_files(&module.dir) {
            let name = path.file_name().unwrap_or_default().to_string_lossy().into_owned();
            let data = snapshot::read(&path).unwrap_or_else(|| std::fs::read(&path)).map_err(|e| format!("reading {}: {e}", path.display()))?;
            m.files.insert(name, data);
        }
        out.insert(key, m);
    }
    Ok(out)
}

fn archive(entries: Vec<(String, Vec<u8>)>) -> Result<Vec<u8>, String> {
    let mut z = zip::ZipWriter::new(Cursor::new(Vec::new()));
    let options = zip::write::SimpleFileOptions::default().compression_method(zip::CompressionMethod::Deflated);
    let fail = |e: &dyn std::fmt::Display| format!("failed to write plan: {e}");
    for (name, data) in entries {
        z.start_file(name, options).map_err(|e| fail(&e))?;
        z.write_all(&data).map_err(|e| fail(&e))?;
    }
    Ok(z.finish().map_err(|e| fail(&e))?.into_inner())
}

pub fn save(path: &Path, core: &Core, outputs: &[OutputChange], manifest: &Manifest, backend: &Backend) -> Result<(), String> {
    let mut entries = vec![
        ("tfplan".to_string(), message(core, outputs, backend)),
        ("tfstate".to_string(), lock(&core.state).to_json().pretty(2).into_bytes()),
        ("tfstate-prev".to_string(), core.prior.to_json().pretty(2).into_bytes()),
    ];
    let snap = snapshot_of(core, manifest)?;
    let mut records = Vec::new();
    for (key, m) in &snap {
        for (name, data) in &m.files {
            entries.push((format!("tfconfig/m-{key}/{name}"), data.clone()));
        }
        let mut r = vec![("Key".to_string(), Json::str(key))];
        if !m.source.is_empty() {
            r.push(("Source".into(), Json::str(&m.source)));
        }
        if let Some(v) = &m.version {
            r.push(("Version".into(), Json::str(v)));
        }
        r.push(("Dir".into(), Json::str(&m.dir)));
        records.push(Json::Obj(r));
    }
    entries.push(("tfconfig/modules.json".into(), Json::Arr(records).pretty(0).into_bytes()));
    entries.push((crate::registry::LOCK_FILE.to_string(), std::fs::read(crate::registry::LOCK_FILE).unwrap_or_default()));
    let mut data = archive(entries)?;
    if let Some(p) = state::passphrase() {
        data = state::encrypt(&STANDARD.encode(&data), &p)?.into_bytes();
    }
    crate::registry::write_atomic(path, &data).map_err(|e| format!("open {}: {}", path.display(), crate::registry::plain(&e)))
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

/// The archive itself, taking off the encryption if it has any.
fn contents(path: &Path) -> Result<Option<Vec<u8>>, String> {
    let data = std::fs::read(path).map_err(|e| format!("open {}: {e}", path.display()))?;
    if data.starts_with(b"tfplan") {
        return Err(refusal(path));
    }
    if data.starts_with(b"PK") {
        return Ok(Some(data));
    }
    let Ok(t) = std::str::from_utf8(&data) else { return Ok(None) };
    if !t.contains("\"encrypted_state\"") {
        return Ok(None);
    }
    Ok(STANDARD.decode(state::decrypt(t)?).ok())
}

fn read_snapshot(files: &BTreeMap<String, Vec<u8>>) -> Result<Snapshot, String> {
    let manifest = files.get("tfconfig/modules.json").ok_or("config snapshot does not have manifest file")?;
    let manifest = Json::parse(&String::from_utf8_lossy(manifest)).map_err(|e| format!("invalid module manifest: {e}"))?;
    let mut out = Snapshot::new();
    for r in manifest.as_arr() {
        let s = |k: &str| r.get(k).and_then(Json::as_str).unwrap_or("").to_string();
        out.insert(s("Key"), snapshot::Module { dir: s("Dir"), source: s("Source"), version: Some(s("Version")).filter(|v| !v.is_empty()), files: BTreeMap::new() });
    }
    for (name, data) in files {
        let Some((key, file)) = name.strip_prefix("tfconfig/m-").and_then(|r| r.split_once('/')) else { continue };
        let m = out.get_mut(key).ok_or_else(|| format!("found files for module {key:?} that isn't recorded in the manifest"))?;
        m.files.insert(file.to_string(), data.clone());
    }
    Ok(out)
}

/// For a command that reads configuration before it looks at its argument:
/// takes the configuration from it, if it is a plan. Problems with the file
/// are left to whoever reads it for good.
pub fn preload(path: &Path) {
    if path.is_file() {
        let _ = open(path);
    }
}

/// Reads a saved plan, or `None` if the file is something else. From then on
/// configuration is read from the copy inside it.
pub fn open(path: &Path) -> Result<Option<Saved>, String> {
    let Some(data) = contents(path)? else { return Ok(None) };
    let Ok(mut z) = zip::ZipArchive::new(Cursor::new(data)) else { return Ok(None) };
    let mut files = BTreeMap::new();
    for i in 0..z.len() {
        let mut f = z.by_index(i).map_err(|e| format!("failed to read the plan file: {e}"))?;
        let name = f.name().to_string();
        let mut data = Vec::new();
        f.read_to_end(&mut data).map_err(|e| format!("failed to read {name} from the plan file: {e}"))?;
        files.insert(name, data);
    }
    let plan = files.remove("tfplan").ok_or("the given file is not a valid plan file")?;
    if number(&plan, 1) != VERSION {
        return Err(format!("unsupported plan file format version {}; only version {VERSION} is supported", number(&plan, 1)));
    }
    if text(&plan, 14) != crate::config::VERSION_FULL {
        return Err(format!("plan file was created by Terraform {}, but this is {}; plan files cannot be transferred between different Terraform versions", text(&plan, 14), crate::config::VERSION_FULL));
    }
    let state = |name: &str, what: &str| -> Result<State, String> {
        let data = files.get(name).ok_or_else(|| format!("failed to read {what} from plan file: no state"))?;
        State::parse(&String::from_utf8_lossy(data)).map_err(|e| format!("failed to read {what} from plan file: {e}"))
    };
    let prior = state("tfstate-prev", "previous run state")?;
    let after = state("tfstate", "prior state")?;
    let backend = field(&plan, 13).map(Field::bytes).ok_or("plan file has neither backend nor state_store settings; one of these settings is required. This is a bug in Terraform and should be reported.")?;
    let targets = |n: u32| all(&plan, n).map(|t| Target::parse(&state::mark_wild(&String::from_utf8_lossy(t)))).collect::<Result<Vec<_>, _>>();
    let mut vars = BTreeMap::new();
    for v in all(&plan, 2) {
        let value = field(v, 2).map(Field::bytes).unwrap_or_default();
        vars.insert(Str::from(text(v, 1)), unpack(msgpack(value)?, &Type::Dyn).map_err(|e| format!("invalid value for input variable {:?}: {e}", text(v, 1)))?);
    }
    let timestamp = text(&plan, 21);
    let opts = Opts {
        parallelism: 10, minimal: false, refresh: true, destroy: number(&plan, 17) == 1, refresh_only: number(&plan, 17) == 2,
        targets: targets(5)?, excludes: Vec::new(), replace: targets(16)?.iter().filter_map(Target::instance).collect(), generate: None,
        invoke: all(&plan, 32).next().map(|t| crate::actions::parse_target(&String::from_utf8_lossy(t))).transpose()?,
        workspace: text(backend, 3).into(), color: true, vars,
        plan_time: crate::funcs::parse_time(timestamp).map_err(|e| format!("invalid value for timestamp {timestamp}: {e}"))?.unix,
    };
    snapshot::activate(read_snapshot(&files)?);
    Ok(Some(Saved {
        errored: number(&plan, 20) != 0,
        apply_time: all(&plan, 28).map(|n| String::from_utf8_lossy(n).as_ref().into()).collect(),
        opts,
        locks: files.remove(crate::registry::LOCK_FILE).unwrap_or_default(),
        prior,
        state: after,
        plan,
    }))
}

impl Saved {
    /// Loads the planned changes into a core made from the same configuration.
    pub fn restore(&self, core: &mut Core) -> Result<Vec<OutputChange>, String> {
        let plan = &self.plan[..];
        core.prior = self.prior.clone();
        let mut state = self.state.clone();
        state.checks = checks_of(plan);
        *lock(&core.state) = state;
        let addr = |t: &str| Target::parse(t).ok().and_then(|t| t.instance()).ok_or_else(|| format!("invalid resource instance address {t:?}"));
        let provider_of = |core: &Core, provider: &str, a: &Addr| {
            let failed = || format!("cannot load the provider for {a}");
            core.provider(&ProvRef::from_state(&core.cfg, provider).ok_or_else(failed)?).map_err(|()| failed())
        };
        let schema_of = |core: &Core, p: &std::sync::Arc<crate::provider::Provider>, a: &Addr| core.schema(p, &a.res, None).map_err(|()| format!("cannot load the schema for {a}"));
        // Schemas do not need a configured provider, and configuring one can
        // depend on values that this plan is about to create.
        core.enter(crate::core::Phase::Validate);
        for r in all(plan, 3) {
            let a = addr(text(r, 13))?;
            let provider = text(r, 8).to_string();
            let schema = schema_of(core, &provider_of(core, &provider, &a)?, &a)?;
            let change = field(r, 9).map(Field::bytes).ok_or("change object is absent")?;
            let (action, before, after) = sides(change, &schema.ty()).map_err(|e| format!("invalid plan for resource {a}: {e}"))?;
            let (before, after) = (schema.mark_sensitive(&before), schema.mark_sensitive(&after));
            let identity = |n: u32| field(change, n).map(|f| unpack_implied(msgpack(f.bytes())?)).transpose();
            let import = match field(change, 5).map(Field::bytes) {
                Some(i) => Some(match field(i, 3) {
                    Some(v) => crate::imports::By::Identity(unpack_implied(msgpack(v.bytes())?)?),
                    None => crate::imports::By::Id(text(i, 1).into()),
                }),
                None => None,
            };
            let deposed = Some(text(r, 7).to_string()).filter(|d| !d.is_empty());
            let cbd = action.creates_first() || self.state.resources.get(&a).and_then(|i| i.current.as_ref()).is_some_and(|o| o.cbd);
            let ch = Change {
                addr: a.clone(),
                prev: Some(text(r, 14)).filter(|p| !p.is_empty()).map(addr).transpose()?,
                deposed: deposed.clone(),
                action,
                reason: reason_of(number(r, 12))?,
                before,
                after: after.clone(),
                replace: all(r, 11).map(path_of).collect::<Result<_, _>>()?,
                private: field(r, 10).map(Field::bytes).unwrap_or_default().to_vec(),
                schema,
                provider,
                import,
                generated: Some(text(change, 6).to_string()).filter(|g| !g.is_empty()),
                ids: (identity(7)?, identity(8)?),
                cbd,
            };
            if action == Action::NoOp && deposed.is_none() {
                core.set_value(&a, after);
            }
            lock(&core.changes).insert((a, deposed), ch);
        }
        // Objects with nothing planned for them read as they are stored.
        let stored: Vec<_> = self.state.resources.iter().filter_map(|(a, i)| Some((a.clone(), i.provider.clone(), i.current.clone()?))).collect();
        for (a, provider, obj) in stored {
            if lock(&core.changes).contains_key(&(a.clone(), None)) {
                continue;
            }
            // Objects of providers no longer configured cannot be looked at.
            let Ok(p) = provider_of(core, &provider, &a) else { continue };
            let Ok(schema) = schema_of(core, &p, &a) else { continue };
            if let Ok(v) = crate::plan::load(core, &p, &schema, &a.to_string(), &a, &obj) {
                core.set_value(&a, v);
            }
        }
        for d in all(plan, 18) {
            let a = addr(text(d, 13))?;
            let schema = schema_of(core, &provider_of(core, text(d, 8), &a)?, &a)?;
            let (_, before, after) = sides(field(d, 9).map(Field::bytes).unwrap_or_default(), &schema.ty())?;
            let (before, after) = (schema.mark_sensitive(&before), schema.mark_sensitive(&after));
            lock(&core.drift).push(Drift { addr: a, before, after, ids: (None, None), schema });
        }
        for i in all(plan, 30) {
            use crate::actions::{By, EVENTS, FAILURES};
            let full = text(i, 1);
            let (module, rest) = match full.rfind("action.") {
                Some(at) => (&full[..at], &full[at + 7..]),
                None => return Err(format!("invalid action address {full:?}")),
            };
            let a = addr(&format!("{module}{rest}"))?;
            let provider = text(i, 2).to_string();
            let failed = || format!("cannot load the provider for {full}");
            let p = core.provider(&ProvRef::from_state(&core.cfg, &provider).ok_or_else(failed)?).map_err(|()| failed())?;
            let schema = p.section(11, &a.res.ty).ok_or_else(failed)?;
            let value = field(i, 4).map(Field::bytes).ok_or("action has no configuration")?;
            let config = all(i, 5).try_fold(unpack(msgpack(value)?, &schema.ty())?, |v, p| Ok::<_, String>(update_path(&v, &path_of(p)?, &|x| x.clone().marked(SENSITIVE))))?;
            let by = match field(i, 6).map(Field::bytes) {
                Some(t) => By::Trigger {
                    res: addr(text(t, 1))?,
                    block: number(t, 3) as usize,
                    index: number(t, 4) as usize,
                    event: EVENTS.get((number(t, 2) - 1).max(0) as usize).ok_or("invalid action trigger event")?.0,
                    on_failure: FAILURES.get(number(t, 5) as usize).ok_or("invalid action failure behavior")?.0,
                },
                None => {
                    let caller = field(i, 7).map(Field::bytes).map_or("", |c| text(c, 1));
                    By::Cli(Some(caller).filter(|c| !c.is_empty()).map(addr).transpose()?)
                }
            };
            let act = crate::actions::Act { module: a.module, ty: a.res.ty, name: a.res.name, key: a.key };
            lock(&core.invocations).push(crate::actions::Invocation { act, provider, schema, config, by });
        }
        core.from_plan = true;
        core.enter(crate::core::Phase::Plan);
        all(plan, 4).map(|o| {
            let change = field(o, 2).map(Field::bytes).ok_or("change object is absent")?;
            let (action, mut before, mut after) = sides(change, &Type::Dyn)?;
            if number(o, 3) != 0 {
                before = before.marked(SENSITIVE);
                after = after.marked(SENSITIVE);
            }
            Ok(OutputChange { name: text(o, 1).into(), before: (action != Action::Create).then_some(before), after: (action != Action::Delete).then_some(after) })
        }).collect()
    }
}
