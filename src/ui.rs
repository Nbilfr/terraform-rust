//! The `-json` output of long-running commands: one message per line.

use crate::core::{Change, Core, Drift};
use crate::diag::Diag;
use crate::json::Json;
use crate::plan::OutputChange;
use crate::planfile::REASONS;
use crate::render::Action;
use crate::state::{mod_str, Addr, Key};
use crate::value::{Str, Value, SENSITIVE};
use std::collections::BTreeMap;
use std::io::Write;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

static ON: AtomicBool = AtomicBool::new(false);
static MUTED: AtomicBool = AtomicBool::new(false);

/// Keeps events of single resources out of the output from here on.
pub fn mute() {
    MUTED.store(true, Ordering::Relaxed);
}

/// Whether output must be machine-readable.
pub fn json() -> bool {
    ON.load(Ordering::Relaxed)
}

/// Switches to machine-readable output and announces the versions in use.
pub fn start() {
    ON.store(true, Ordering::Relaxed);
    emit("info", &format!("Terraform {}", crate::config::VERSION_FULL), "version", vec![("terraform", Json::str(crate::config::VERSION_FULL)), ("ui", Json::str("1.3"))]);
}

pub fn obj(items: Vec<(&str, Json)>) -> Json {
    Json::Obj(items.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}

fn now() -> String {
    let d = SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default();
    let t = crate::funcs::show_time(d.as_secs() as i64, crate::term::utc_offset());
    format!("{}.{:06}{}", &t[..19], d.subsec_micros(), &t[19..])
}

/// Writes one message. Whole lines are written at once so that messages from
/// several threads never mix.
pub fn emit(level: &str, message: &str, ty: &str, mut payload: Vec<(&str, Json)>) {
    payload.extend([("type", Json::str(ty)), ("@level", Json::str(level)), ("@message", Json::str(message)), ("@module", Json::str("terraform.ui")), ("@timestamp", Json::str(now()))]);
    payload.sort_by_key(|p| p.0);
    let line = obj(payload).compact() + "\n";
    let mut out = std::io::stdout().lock();
    let _ = out.write_all(line.as_bytes()).and_then(|()| out.flush());
}

pub fn log(message: &str) {
    emit("info", message, "log", Vec::new());
}

/// A step of `terraform init`.
pub fn init(message: &str, code: &str) {
    emit("info", message, "init_output", vec![("message_code", Json::str(code))]);
}

pub fn diag(d: &Diag) {
    let (level, word) = if d.error { ("error", "Error") } else { ("warn", "Warning") };
    emit(level, &format!("{word}: {}", d.summary), "diagnostic", vec![("diagnostic", crate::jsonout::diag(d))]);
}

pub fn resource(a: &Addr) -> Json {
    let own = Addr { module: Vec::new(), ..a.clone() };
    let provider = a.res.ty.split('_').next().unwrap_or("");
    let key = match &a.key {
        Key::None => Json::Null,
        Key::Int(i) => Json::int(*i),
        Key::Str(s) => Json::str(&**s),
    };
    obj(vec![
        ("addr", Json::str(a.to_string())), ("module", Json::str(mod_str(&a.module))), ("resource", Json::str(own.to_string())),
        ("implied_provider", Json::str(provider)), ("resource_type", Json::str(&*a.res.ty)), ("resource_name", Json::str(&*a.res.name)), ("resource_key", key),
    ])
}

fn action(a: Action) -> &'static str {
    match a {
        Action::NoOp => "noop",
        Action::Create => "create",
        Action::Read => "read",
        Action::Update => "update",
        Action::DeleteThenCreate | Action::CreateThenDelete | Action::ForgetThenCreate | Action::CreateThenForget => "replace",
        Action::Delete => "delete",
        Action::Forget => "remove",
    }
}

type Id = Option<(String, String)>;

fn hook(a: &Addr, ty: &str, message: &str, rest: Vec<(&str, Json)>) {
    let mut o = vec![("resource", resource(a))];
    o.extend(rest);
    emit("info", &format!("{a}: {message}"), ty, vec![("hook", obj(o))]);
}

fn with_id<'a>(mut o: Vec<(&'a str, Json)>, id: &Id) -> Vec<(&'a str, Json)> {
    if let Some((k, v)) = id {
        o.extend([("id_key", Json::str(k)), ("id_value", Json::str(v))]);
    }
    o
}

fn shown(id: &Id) -> String {
    id.as_ref().map_or(String::new(), |(k, v)| format!(" [{k}={v}]"))
}

fn seconds(d: Duration) -> Json {
    Json::int(d.as_secs_f64().round() as i64)
}

/// The operation as an instruction, in progress, and as a noun.
fn words(a: Action) -> (&'static str, &'static str, &'static str) {
    match a {
        Action::Create => ("Creating", "creating", "Creation"),
        Action::Read => ("Refreshing", "refreshing", "Refresh"),
        Action::Update => ("Modifying", "modifying", "Modifications"),
        Action::Delete => ("Destroying", "destroying", "Destruction"),
        Action::DeleteThenCreate | Action::CreateThenDelete | Action::ForgetThenCreate | Action::CreateThenForget => ("Replacing", "replacing", "Replacement"),
        Action::Forget => ("Removing", "applying", "Removal"),
        Action::NoOp => ("Applying", "applying", "Apply"),
    }
}

/// Something that happened to one resource instance.
pub enum Hook<'a> {
    RefreshStart(&'a Id),
    RefreshDone(&'a Id),
    Start(Action, &'a Id),
    Progress(Action, Duration),
    Done(Action, &'a Id, Duration),
    Failed(Action, Duration),
    ProvisionStart(&'a str),
    ProvisionOutput(&'a str, &'a str),
    ProvisionDone(&'a str, bool),
}

/// Reports an event; does nothing in the normal, human-readable mode.
pub fn event(a: &Addr, h: Hook) {
    if !json() || MUTED.load(Ordering::Relaxed) {
        return;
    }
    let act = |x: Action| vec![("action", Json::str(action(x)))];
    match h {
        Hook::RefreshStart(id) => hook(a, "refresh_start", &format!("Refreshing state...{}", shown(id)), with_id(Vec::new(), id)),
        Hook::RefreshDone(id) => hook(a, "refresh_complete", &format!("Refresh complete{}", shown(id)), with_id(Vec::new(), id)),
        Hook::Start(x, id) => hook(a, "apply_start", &format!("{}...{}", words(x).0, shown(id)), with_id(act(x), id)),
        Hook::Progress(x, d) => {
            let mut o = act(x);
            o.push(("elapsed_seconds", seconds(d)));
            hook(a, "apply_progress", &format!("Still {}... [{} elapsed]", words(x).1, crate::core::go_duration(d)), o)
        }
        Hook::Done(x, id, d) => {
            let mut o = with_id(act(x), id);
            o.push(("elapsed_seconds", seconds(d)));
            hook(a, "apply_complete", &format!("{} complete after {}{}", words(x).2, crate::core::go_duration(d), shown(id)), o)
        }
        Hook::Failed(x, d) => {
            let mut o = act(x);
            o.push(("elapsed_seconds", seconds(d)));
            hook(a, "apply_errored", &format!("{} errored after {}", words(x).2, crate::core::go_duration(d)), o)
        }
        Hook::ProvisionStart(p) => hook(a, "provision_start", &format!("Provisioning with '{p}'..."), vec![("provisioner", Json::str(p))]),
        Hook::ProvisionOutput(p, l) => {
            let l = l.trim_end();
            if !l.is_empty() {
                hook(a, "provision_progress", &format!("({p}): {l}"), vec![("provisioner", Json::str(p)), ("output", Json::str(l))]);
            }
        }
        Hook::ProvisionDone(p, ok) => {
            let (ty, word) = if ok { ("provision_complete", "complete") } else { ("provision_errored", "errored") };
            hook(a, ty, &format!("({p}) Provisioning {word}"), vec![("provisioner", Json::str(p))]);
        }
    }
}

fn drift(d: &Drift) {
    let a = if d.after.is_null() { "delete" } else { "update" };
    emit("info", &format!("{}: Drift detected ({a})", d.addr), "resource_drift", vec![("change", obj(vec![("resource", resource(&d.addr)), ("action", Json::str(a))]))]);
}

fn planned(c: &Change) {
    let mut a = action(c.action);
    if c.action == Action::NoOp {
        a = if c.prev.is_some() { "move" } else { "import" };
    }
    let mut o = vec![("resource", resource(&c.addr))];
    if let Some(p) = &c.prev {
        o.push(("previous_resource", resource(p)));
    }
    o.push(("action", Json::str(a)));
    let reason = match REASONS.iter().find(|(_, r)| *r == c.reason).map_or("", |r| r.0) {
        "replace_because_tainted" => "tainted",
        "replace_by_request" => "requested",
        "replace_by_triggers" => "replace_triggered_by",
        "" if c.action.is_replace() && !c.replace.is_empty() => "cannot_update",
        r => r,
    };
    if !reason.is_empty() {
        o.push(("reason", Json::str(reason)));
    }
    if let Some(i) = &c.import {
        o.push(("importing", obj(match i {
            crate::imports::By::Id(i) => vec![("id", Json::str(i))],
            crate::imports::By::Identity(_) => Vec::new(),
        })));
    }
    if let Some(g) = &c.generated {
        o.push(("generated_config", Json::str(g)));
    }
    emit("info", &format!("{}: Plan to {a}", c.addr), "planned_change", vec![("change", obj(o))]);
}

/// Totals of a plan or of what was done.
pub fn summary(op: &str, [add, change, import, remove]: [usize; 4], [ran, failed]: [usize; 2]) {
    let n = |n: usize| Json::int(n as i64);
    let imported = if import > 0 { format!("{import} imported, ") } else { String::new() };
    let text = match op {
        "plan" => format!("Plan: {}{add} to add, {change} to change, {remove} to destroy.", if import > 0 { format!("{import} to import, ") } else { String::new() }),
        "destroy" => format!("Destroy complete! Resources: {remove} destroyed."),
        _ => format!("Apply complete! Resources: {imported}{add} added, {change} changed, {remove} destroyed."),
    };
    let text = match (op, ran, failed) {
        (_, 0, _) => text,
        ("plan", ..) => format!("{text} Actions: {ran} to invoke."),
        ("destroy", ..) | (_, _, 0) => format!("{text} Actions: {ran} invoked."),
        _ => format!("{text} Actions: {ran} invoked, {failed} failed."),
    };
    let o = vec![("add", n(add)), ("change", n(change)), ("import", n(import)), ("remove", n(remove)), ("action_invocation", n(ran)), ("action_fail", n(failed)), ("operation", Json::str(op))];
    emit("info", &text, "change_summary", vec![("changes", obj(o))]);
}

/// Everything a finished plan has to say.
pub fn plan(core: &Core, outs: &[OutputChange]) {
    crate::core::lock(&core.drift).iter().for_each(drift);
    let mut t = [0; 4];
    for c in crate::core::lock(&core.changes).values().filter(|c| !(c.addr.res.data && c.action == Action::Delete)) {
        t[2] += c.import.is_some() as usize;
        match c.action {
            Action::Create => t[0] += 1,
            Action::Update => t[1] += 1,
            Action::Delete => t[3] += 1,
            a if a.is_replace() => {
                t[0] += 1;
                t[3] += !a.leaves() as usize;
            }
            _ => {}
        }
        if crate::cli::visible(c) {
            planned(c);
        }
    }
    let ran = crate::actions::announce_plan(core);
    summary("plan", t, [ran, 0]);
    if !outs.is_empty() {
        let o = outs.iter().map(|x| {
            let flag = [&x.before, &x.after].into_iter().flatten().any(|v| v.marks & SENSITIVE != 0);
            let a = action(crate::render::output(x.before.as_ref(), x.after.as_ref()).action);
            (x.name.to_string(), obj(vec![("sensitive", Json::Bool(flag)), ("action", Json::str(a))]))
        }).collect();
        emit("info", &format!("Outputs: {}", outs.len()), "outputs", vec![("outputs", Json::Obj(o))]);
    }
}

/// Output values after an apply; sensitive ones only by type.
pub fn outputs(outs: &BTreeMap<Str, Value>) {
    let o = outs.iter().map(|(k, v)| {
        let secret = v.deep_marks() & SENSITIVE != 0;
        let mut o = vec![("sensitive", Json::Bool(secret)), ("type", v.ty.to_json())];
        if !secret {
            o.push(("value", v.to_plain_json()));
        }
        (k.to_string(), obj(o))
    }).collect();
    emit("info", &format!("Outputs: {}", outs.len()), "outputs", vec![("outputs", Json::Obj(o))]);
}
