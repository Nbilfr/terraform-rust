//! Setting up a backend during `init`, and moving states between backends.

use crate::backend::{unknown, Backend};
use crate::cli::{step, wait};
use crate::config::Config;
use crate::diag::{Diag, Diags};
use crate::session::{normal, Access, Args, Locking, Session};
use crate::state::State;
use crate::value::{go_quote, Str, Value};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

type Settings = (String, BTreeMap<String, Value>);

/// An error whose whole text is one message.
fn plain(m: impl Into<String>) -> Diags {
    Diag::error(m, "").into()
}

/// The text of problems that become part of another message.
fn text(d: &Diags) -> String {
    d.iter().map(|d| if d.detail.is_empty() { d.summary.clone() } else { format!("{}: {}", d.summary, d.detail) }).collect::<Vec<_>>().join("\n")
}

fn kind_of(b: Option<&Settings>) -> &str {
    b.map_or("local", |b| &b.0)
}

/// Settings kept in a file of their own.
fn from_file(kind: &str, p: &Path) -> Result<Vec<(String, Value)>, Diags> {
    let name = p.display().to_string();
    if name.ends_with(".json") {
        return Ok(crate::session::var_file(p)?.into_iter().map(|(k, v, _)| (k.to_string(), v)).collect());
    }
    let t = std::fs::read_to_string(p).map_err(|_| Diag::error("Failed to read file", format!("The file {} could not be read.", go_quote(&name))))?;
    let body = crate::hcl::parse_body(crate::hcl::add_source(&name, &t))?;
    let mut bad = Diags::new();
    let mut out = Vec::new();
    for a in &body.attrs {
        if unknown(kind, &a.name).is_some() {
            bad.push(Diag::error("Unsupported argument", format!("An argument named {} is not expected here.", go_quote(&a.name))).at(a.name_r));
        } else {
            out.push((a.name.to_string(), crate::eval::eval(&a.expr, &crate::config::Static)?));
        }
    }
    for b in &body.blocks {
        if unknown(kind, &b.ty).is_some() {
            bad.push(Diag::error("Unsupported block type", format!("Blocks of type {} are not expected here.", go_quote(&b.ty))).at(b.ty_r));
            continue;
        }
        let all: Result<BTreeMap<Str, Value>, _> = b.body.attrs.iter().map(|a| crate::eval::eval(&a.expr, &crate::config::Static).map(|v| (a.name.clone(), v))).collect();
        out.push((b.ty.to_string(), Value::object(all?)));
    }
    if bad.is_empty() { Ok(out) } else { Err(bad) }
}

/// Adds the settings given with `-backend-config`.
/// Said by `init` along with its other warnings, once it is done.
pub fn unused_overrides(a: &Args, m: &crate::config::Module) -> Option<Diag> {
    let items: Vec<&str> = a.all("backend-config").collect();
    let used = m.backend.is_some() || m.cloud.is_some();
    (a.on("backend", true) && !used && !items.is_empty() && items != [""]).then(|| Diag::warning("Missing backend configuration", "-backend-config was used without a \"backend\" block in the configuration.\n\nIf you intended to override the default local backend configuration,\nno action is required, but you may add an explicit backend block to your\nconfiguration to clear this warning:\n\nterraform {\n  backend \"local\" {}\n}\n\nHowever, if you intended to override a defined backend, please verify that\nthe backend configuration is present and valid.\n"))
}

fn overrides(a: &Args, want: &mut Option<Settings>) -> Result<(), Diags> {
    let items: Vec<&str> = a.all("backend-config").collect();
    if items.is_empty() || items == [""] {
        return Ok(());
    }
    let Some((kind, conf)) = want else {
        return Ok(());
    };
    let mut bad = Diags::new();
    for x in items {
        let Some((k, v)) = x.split_once('=') else {
            match from_file(kind, Path::new(x)) {
                Ok(more) => conf.extend(more),
                Err(d) => bad.extend(d),
            }
            continue;
        };
        if unknown(kind, k).is_some() {
            bad.push(Diag::error("Invalid backend configuration argument", format!("The backend configuration argument {} given on the command line is not expected for the selected backend type.", go_quote(k))));
            continue;
        }
        // Collections are written the way they are in the configuration.
        let given = if v.trim_start().starts_with(['{', '[']) {
            let e = crate::hcl::parse_expr(crate::hcl::add_source(&format!("<value for {k}>"), v))?;
            crate::eval::eval(&e, &crate::config::Static)?
        } else {
            Value::str(v)
        };
        conf.insert(k.into(), given);
    }
    if bad.is_empty() { Ok(()) } else { Err(bad) }
}

/// Settles which backend this directory uses.
pub fn init(s: &Session, a: &Args, root: &Config, vars: &BTreeMap<Str, Value>) -> Result<(), Diags> {
    if !a.on("backend", true) {
        return Ok(());
    }
    let mut want = s.backend_block(root, vars)?;
    let written = want.clone();
    let saved = s.saved_backend();
    let old = if a.on("reconfigure", false) { None } else { saved.clone() };
    if a.get("backend-config").is_none() {
        // Settings given on an earlier command line remain in effect for as
        // long as the block itself stays the same.
        if let (Some(w), Some(o)) = (&want, &old) {
            if s.unchanged(w, o) {
                s.save_backend(Some(o), written.as_ref()).map_err(saving)?;
                return select(s, &Session::open_backend(Some(o))?);
            }
        }
    }
    overrides(a, &mut want)?;
    if want.is_none() && old.is_none() {
        // As in Terraform, `-reconfigure` only disregards what was saved for
        // this run, so a removed backend is still on record afterwards.
        if saved.is_some() && !a.on("reconfigure", false) {
            s.save_backend(None, None).map_err(saving)?;
        }
        return Ok(());
    }
    if old.as_ref().map(normal) == want.as_ref().map(normal) {
        s.save_backend(old.as_ref(), written.as_ref()).map_err(saving)?;
        return select(s, &Session::open_backend(want.as_ref())?);
    }
    let was_cloud = saved.as_ref().is_some_and(|b| b.0 == "cloud");
    let to_cloud = want.as_ref().is_some_and(|b| b.0 == "cloud");
    if was_cloud || to_cloud {
        return cloud(s, a, saved.as_ref(), want.as_ref(), written.as_ref());
    }
    if old.is_some() && !a.on("migrate-state", false) && !a.on("force-copy", false) {
        return Err(Diag::error("Backend configuration changed", "A change in the backend configuration has been detected, which may require migrating existing state.\n\nIf you wish to attempt automatic migration of the state, run \"terraform init -migrate-state\".\nIf you wish to store the current configuration with no changes to the state, run \"terraform init -reconfigure\".").into());
    }
    match (&old, &want) {
        (Some((from, _)), None) => step(s, &format!("Terraform has detected you're unconfiguring your previously set {} backend.", go_quote(from)), "migrate_backend"),
        (Some((from, _)), Some((to, _))) if from != to => step(s, &format!("[reset]Terraform detected that the backend type changed from {} to {}.", go_quote(from), go_quote(to)), "migrate_backend"),
        (Some(_), Some(_)) => step(s, "[reset][bold]Backend configuration changed![reset]\n\nTerraform has detected that the configuration specified for the backend\nhas changed. Terraform will now check for existing state in the backends.", "migrate_backend"),
        _ => {}
    }
    let from = Session::open_backend(old.as_ref())?;
    let to = Session::open_backend(want.as_ref())?;
    let held = if old.is_none() { local_states(&from)? } else { Vec::new() };
    if old.is_some() || !held.is_empty() {
        Move { s, a, from: &from, to: &to, old: old.as_ref(), new: want.as_ref(), src: kind_of(old.as_ref()), dst: kind_of(want.as_ref()), force: a.on("force-copy", false), again: [None, None] }.run()?;
        if old.is_none() && !overlap(&from, &to, &held) {
            held.iter().try_for_each(|w| clear(&from, w)).map_err(|e| plain(format!("Error deleting local state after migration: {e}\n\nYour local state is deleted after successfully migrating it to the newly\nconfigured backend. As part of the deletion process, a backup is made at\nthe standard backup path unless explicitly asked not to. To cleanly operate\nwith a backend, we must delete the local state file. Please resolve the\nissue above and retry the command.")))?;
        }
    }
    // The `remote` backend is remembered even when it has no workspace to
    // select yet, so that one can be created.
    let remote = want.as_ref().is_some_and(|(k, _)| k == "remote");
    if want.is_some() && !remote {
        select(s, &to)?;
    }
    s.save_backend(want.as_ref(), written.as_ref()).map_err(saving)?;
    match &want {
        Some((k, _)) if k == "cloud" => {}
        Some((k, _)) => step(s, &format!("[reset][green]\nSuccessfully configured the backend {}! Terraform will automatically\nuse this backend unless the backend configuration changes.", go_quote(k)), "backend_configured_success"),
        None => step(s, &format!("[reset][green]\n\nSuccessfully unset the backend {}. Terraform will now operate locally.", go_quote(kind_of(old.as_ref()))), "backend_configured_unset"),
    }
    if remote {
        select(s, &to)?;
    }
    Ok(())
}

const TO_CLOUD: &str = "As part of migrating to HCP Terraform, Terraform can optionally copy\nyour current workspace state to the configured HCP Terraform workspace.\n\nAnswer \"yes\" to copy the latest state snapshot to the configured\nHCP Terraform workspace.\n\nAnswer \"no\" to ignore the existing state and just activate the configured\nHCP Terraform workspace with its existing state, if any.\n\nShould Terraform migrate your existing state?";

/// Initialization into, out of, or within HCP Terraform, which has its own
/// rules: nothing is chosen by option, and state only ever moves towards it.
fn cloud(s: &Session, a: &Args, old: Option<&Settings>, want: Option<&Settings>, written: Option<&Settings>) -> Result<(), Diags> {
    let was_cloud = old.is_some_and(|b| b.0 == "cloud");
    let to_cloud = want.is_some_and(|b| b.0 == "cloud");
    let held = match old {
        None => local_states(&Session::open_backend(None)?)?,
        Some(_) => Vec::new(),
    };
    let moving = was_cloud != to_cloud && (old.is_some() || !held.is_empty());
    let mut bad = Diags::new();
    let mut refuse = |detail: String| bad.push(Diag::error("Invalid command-line option", detail));
    if a.on("reconfigure", false) {
        refuse(if moving { "The -reconfigure option is unsupported when migrating to HCP Terraform, because activating HCP Terraform involves some additional steps." } else { "The -reconfigure option is for in-place reconfiguration of state backends only, and is not needed when changing HCP Terraform settings.\n\nWhen using HCP Terraform, initialization automatically activates any new Cloud configuration settings." }.to_string());
    }
    let force = a.on("force-copy", false);
    if a.on("migrate-state", false) || force {
        let name = if force { "-force-copy" } else { "-migrate-state" };
        let why = if moving { "HCP Terraform migrations have additional steps, configured by interactive prompts." } else { "State storage is handled automatically by HCP Terraform and so the state storage location is not configurable." };
        refuse(format!("The {name} option is for migration between state backends only, and is not applicable when using HCP Terraform.\n\n{why}"));
    }
    if !bad.is_empty() {
        return Err(bad);
    }
    if was_cloud {
        match want {
            _ if to_cloud => step(s, "HCP Terraform configuration has changed.", "backend_cloud_change_in_place"),
            None => step(s, "Migrating from HCP Terraform or Terraform Enterprise to local state.", "migrate_cloud_to_local"),
            Some((to, _)) => step(s, &format!("Migrating from HCP Terraform to backend {}.", go_quote(to)), "migrate_cloud_to_backend"),
        }
    } else if let Some((from, _)) = old {
        step(s, &format!("Migrating from backend {} to HCP Terraform.", go_quote(from)), "migrate_backend_to_cloud");
    }
    if moving && was_cloud {
        return Err(Diag::error("Migrating state from HCP Terraform or Terraform Enterprise to another backend is not \nyet implemented.\n\nPlease use the API to do this: https://developer.hashicorp.com/terraform/cloud-docs/api-docs/state-versions", "").into());
    }
    let to = Session::open_backend(want)?;
    if moving {
        let from = Session::open_backend(old)?;
        into_cloud(s, &from, &to, old, want)?;
        if old.is_none() && !overlap(&from, &to, &held) {
            held.iter().try_for_each(|w| clear(&from, w)).map_err(|e| plain(format!("Error deleting local state after migration: {e}")))?;
        }
    }
    select(s, &to)?;
    s.save_backend(want, written).map_err(saving)
}

/// Copies what the previous backend holds into workspaces over there.
fn into_cloud(s: &Session, from: &Backend, to: &Backend, old: Option<&Settings>, new: Option<&Settings>) -> Result<(), Diags> {
    let Backend::Remote(r) = to else { return Ok(()) };
    let Some(there) = r.cloud() else { return Ok(()) };
    let failed = |e: String| plain(format!("Error inspecting states: {e}"));
    let holds = |w: &str| from.read(w).map(|st| st.is_some_and(|st| !st.is_empty())).map_err(failed);
    let ask = |query: &str, detail: &str| -> Result<String, Diags> {
        if !s.input {
            return Err(plain("Can't ask approval for state migration when interactive input is disabled.\n\nPlease remove the \"-input=false\" option and try again."));
        }
        Ok(s.ask(query, detail).unwrap_or_default().trim().to_string())
    };
    let copy = Move { s, a: &Args::default(), from, to, old, new, src: kind_of(old), dst: kind_of(new), force: true, again: [None, None] };
    let named = match &there.set.mapping {
        crate::cloud::Mapping::Name(n) => Some(n.clone()),
        _ => None,
    };
    let new_name = || ask("HCP Terraform and Terraform Enterprise require all workspaces to be given an explicit name.", "Please provide a new workspace name (e.g. dev, test) that will be used\nto migrate the existing default workspace.");
    let all = from.workspaces().map_err(failed)?.unwrap_or_else(|| vec!["default".into()]);
    let now = s.workspace();
    if all.len() <= 1 {
        if !holds(&now)? {
            return Ok(());
        }
        let target = match named {
            Some(n) => n,
            None if now == "default" => new_name()?,
            None => now.clone(),
        };
        if ask("Do you wish to proceed?", TO_CLOUD)? != "yes" {
            return Ok(());
        }
        copy.one(&now, &target, true)?;
        return s.select(&target).map_err(plain);
    }
    if let Some(n) = named {
        let detail = format!("The previous backend {} has multiple workspaces, but HCP Terraform has\nbeen configured to use a single workspace ({}). By continuing, you will\nonly migrate your current workspace. If you wish to migrate all workspaces\nfrom the previous backend, you may cancel this operation and use the 'tags'\nstrategy in your workspace configuration block instead.\n\nEnter \"yes\" to proceed or \"no\" to cancel.", go_quote(kind_of(old)), go_quote(&n));
        if ask("Do you want to copy only your current workspace?", &detail)? != "yes" {
            return Err(plain("Migration aborted by user."));
        }
        copy.one(&now, &n, true)?;
        return s.select(&n).map_err(plain);
    }
    let renamed = match all.iter().any(|w| w == "default") && holds("default")? {
        true => Some(new_name()?),
        false => None,
    };
    // Workspaces the `remote` backend reached through a prefix keep their names.
    let kept = match from {
        Backend::Remote(o) => o.cloud().and_then(|c| match &c.set.mapping {
            crate::cloud::Mapping::Prefix(p) => Some(format!("{p}*")),
            _ => None,
        }),
        _ => None,
    };
    let pattern = match kept {
        Some(p) => {
            if ask("Do you wish to proceed?", "When migrating from the 'remote' backend to Terraform's native integration\nwith HCP Terraform, Terraform will automatically \ncreate or use existing workspaces based on the previous backend configuration's \n'prefix' value.\n\nWhen the migration is complete, workspace names in Terraform will match the\nfully qualified HCP Terraform workspace name. If necessary, the workspace \ntags configured in the 'cloud' option block will be added to the associated \nHCP Terraform workspaces.\n\nEnter \"yes\" to proceed or \"no\" to cancel.")? != "yes" {
                return Err(plain("Migration aborted by user."));
            }
            p
        }
        None => {
            let detail = format!("Unlike typical Terraform workspaces representing an environment associated with a particular\nconfiguration (e.g. production, staging, development), HCP Terraform and Terraform Enterprise \nworkspaces are named uniquely across all configurations used within an organization. A typical \nstrategy to start with is <COMPONENT>-<ENVIRONMENT>-<REGION> (e.g. networking-prod-us-east, \nnetworking-staging-us-east).\n\nFor more information on workspace naming, see https://developer.hashicorp.com/terraform/cloud-docs/workspaces/create\n\nWhen migrating existing workspaces from the backend {} to HCP Terraform, \nwould you like to rename your workspaces? Enter 1 or 2.\n\n1. Yes, I'd like to rename all workspaces according to a pattern I will provide.\n2. No, I would not like to rename my workspaces. Migrate them as currently named.", go_quote(kind_of(old)));
            match &*ask("Would you like to rename your workspaces?", &detail)? {
                "2" => "*".to_string(),
                "1" => {
                    let p = ask("How would you like to rename your workspaces?", "Enter a pattern with an asterisk (*) to rename all workspaces based on their\nprevious names. The asterisk represents the current workspace name.\n\nFor example, if a workspace is currently named 'prod', the pattern 'app-*' would yield\n'app-prod' for a new workspace name; 'app-*-region1' would  yield 'app-prod-region1'.")?;
                    match p.matches('*').count() {
                        1 => p,
                        0 => return Err(plain("The pattern must have an '*'")),
                        _ => return Err(plain("The pattern '*' cannot be used more than once.")),
                    }
                }
                _ => return Err(plain("Please select 1 or 2 as part of this option.")),
            }
        }
    };
    let mut selected = None;
    for w in &all {
        let name = renamed.as_ref().filter(|_| w == "default").unwrap_or(w);
        let target = pattern.replace('*', name);
        copy.one(w, &target, true)?;
        if *w == now {
            selected = Some(target);
        }
    }
    let list = to.workspaces().map_err(failed)?.unwrap_or_default();
    let Some(selected) = selected.filter(|w| list.contains(w)) else { return Ok(()) };
    s.select(&selected).map_err(plain)?;
    let shown: String = list.iter().map(|w| format!("{} {w}\n", if *w == selected { "*" } else { " " })).collect();
    step(s, "[reset][bold]Migration complete! Your workspaces are as follows:[reset]", "migration_complete");
    println!("{shown}");
    Ok(())
}

fn saving(e: String) -> Diags {
    Diag::error("Error saving backend configuration", e).into()
}

/// The workspaces kept in this directory that hold anything.
pub(crate) fn local_states(b: &Backend) -> Result<Vec<String>, Diags> {
    let read = || -> Result<Vec<String>, String> {
        let mut out = Vec::new();
        for w in b.workspaces()?.unwrap_or_default() {
            if b.read(&w)?.is_some_and(|s| !s.is_empty()) {
                out.push(w);
            }
        }
        Ok(out)
    };
    read().map_err(|e| plain(format!("Error reading local state: {e}\n\nTerraform is trying to read your local state to determine if there is\nstate to migrate to your newly configured backend. Terraform can't continue\nwithout this check because that would risk losing state. Please resolve the\nerror above and try again.")))
}

/// Whether two backends keep any of these workspaces in the same file.
fn overlap(a: &Backend, b: &Backend, all: &[String]) -> bool {
    let place = |b: &Backend, w: &str| b.file(w).map(|p| std::path::absolute(&p).unwrap_or(p));
    let ours: Vec<_> = all.iter().filter_map(|w| place(a, w)).collect();
    all.iter().filter_map(|w| place(b, w)).any(|p| ours.contains(&p))
}

/// Empties the file of a workspace, leaving a backup next to it.
fn clear(b: &Backend, w: &str) -> Result<(), String> {
    let Some(p) = b.file(w) else { return Ok(()) };
    let mut backup = p.clone().into_os_string();
    backup.push(".backup");
    std::fs::copy(&p, backup).and_then(|_| std::fs::write(&p, "")).map_err(|e| e.to_string())
}

/// Makes sure that the selected workspace exists in a backend.
fn select(s: &Session, b: &Backend) -> Result<(), Diags> {
    let cloud = match b {
        Backend::Remote(r) => r.cloud(),
        _ => None,
    };
    let found = b.workspaces().map_err(|e| match cloud {
        Some(_) => crate::cloud::diags(e),
        None => plain(format!("Failed to get existing workspaces: {e}")),
    })?;
    let Some(mut all) = found else { return Ok(()) };
    // The server has no workspace called "default".
    if let Some(c) = cloud.filter(|_| !b.workspaces().is_ok_and(|w| w.is_some_and(|w| !w.is_empty()))) {
        if let crate::cloud::Mapping::Tags(tags) | crate::cloud::Mapping::Keyed(tags) = &c.set.mapping {
            let list: Vec<String> = tags.iter().map(|(k, v)| if v.is_empty() { k.clone() } else { format!("{k}={v}") }).collect();
            println!("No workspaces found.");
            let name = s.ask(&format!("\nThere are no workspaces with the configured tags ({})\nin your HCP Terraform organization. To finish initializing, Terraform needs at\nleast one workspace available.\n\nTerraform can create a properly tagged workspace for you now. Please enter a\nname to create a new HCP Terraform workspace.", list.join(", ")), "");
            let name = name.map(|n| n.trim().to_string()).filter(|n| !n.is_empty()).ok_or_else(|| plain("Couldn't create initial workspace: EOF"))?;
            c.ensure(&name).map_err(crate::cloud::diags)?;
            all = vec![name];
        }
    }
    if all.is_empty() && cloud.is_some() {
        return Err(Diag::error("No existing workspaces.", "Use the \"terraform workspace\" command to create and select a new workspace.\nIf the backend already contains existing workspaces, you may need to update\nthe backend configuration.\n").into());
    }
    let now = s.workspace();
    if all.contains(&now) {
        return Ok(());
    }
    let set = |w: &str| s.select(w).map_err(plain);
    if let [one] = &all[..] {
        return set(one);
    }
    if !s.input {
        return Err(plain(format!("Currently selected workspace {} does not exist", go_quote(&now))));
    }
    let list: String = all.iter().enumerate().map(|(i, w)| format!("{}. {w}\n", i + 1)).collect();
    let v = s.ask(&format!("\n[reset][bold][yellow]The currently selected workspace ({now}) does not exist.[reset]"), &format!("This is expected behavior when the selected workspace did not have an\nexisting non-empty state. Please enter a number to select a workspace:\n\n{list}"));
    let i = v.and_then(|v| v.trim().parse::<usize>().ok()).and_then(|i| all.get(i.checked_sub(1)?));
    set(i.ok_or_else(|| plain("Failed to select workspace: input not a valid number"))?)
}

/// A directory for copies that are only there to be looked at.
struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Result<Scratch, String> {
        let d = std::env::temp_dir().join(format!("terraform{}", crate::funcs::uuid4()?));
        std::fs::create_dir(&d).map(|()| Scratch(d)).map_err(|e| e.to_string())
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        // States may hold secrets, but there is nobody left to tell.
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A migration from one backend to another.
/// Copies state from one place to another, as `state migrate` asks.
#[cfg(feature = "experiments")]
pub(crate) fn between(s: &Session, a: &Args, from: &Backend, to: &Backend, src: &str, dst: &str, again: [Option<Reopen>; 2], settings: [Option<&Settings>; 2]) -> Result<(), Diags> {
    let [old, new] = settings;
    Move { s, a, from, to, old, new, src, dst, force: a.on("force-copy", false), again }.run()
}

/// Moves what is kept locally into a state store being set up.
#[cfg(feature = "experiments")]
pub(crate) fn into_store(s: &Session, a: &Args, from: &Backend, to: &Backend, kind: &str, held: &[String], again: Reopen) -> Result<(), Diags> {
    let new = (kind.to_string(), BTreeMap::new());
    Move { s, a, from, to, old: None, new: Some(&new), src: "local", dst: kind, force: a.on("force-copy", false), again: [None, Some(again)] }.run()?;
    if !overlap(from, to, held) {
        held.iter().try_for_each(|w| clear(from, w)).map_err(|e| plain(format!("Error deleting local state after migration: {e}")))?;
    }
    Ok(())
}

/// Opens one side of a migration once more.
pub(crate) type Reopen<'a> = &'a dyn Fn() -> Backend;

struct Move<'a> {
    s: &'a Session,
    a: &'a Args,
    from: &'a Backend,
    to: &'a Backend,
    old: Option<&'a Settings>,
    new: Option<&'a Settings>,
    src: &'a str,
    dst: &'a str,
    /// Copy without asking.
    force: bool,
    /// Another handle on either side, where settings are not enough to make one.
    again: [Option<Reopen<'a>>; 2],
}

impl Move<'_> {
    fn run(&self) -> Result<(), Diags> {
        let list = |b: &Backend| b.workspaces().map_err(|e| plain(format!("Error inspecting states in the {} backend:\n    {e}\n\nPrior to migration, Terraform inspects the source and destination\nstates to determine what kind of migration steps need to be taken, if any.\nTerraform failed to load the states. The data in both the source and the\ndestination remain unmodified. Please resolve the above error and try again.", go_quote(self.src))));
        let (ours, theirs) = (list(self.from)?, list(self.to)?);
        let many = ours.filter(|w| w != &["default"]);
        match (many, theirs) {
            (None, _) => self.one("default", "default", self.force),
            (Some(_), None) => self.current(),
            (Some(all), Some(_)) => self.all(all),
        }
    }

    /// Asks a question that has to be answered with yes or no.
    fn confirm(&self, query: &str, detail: &str) -> Result<bool, Diags> {
        if !self.s.input {
            return Err(plain("input is disabled"));
        }
        for _ in 0..2 {
            match self.s.ask(query, detail) {
                None => return Err(plain("Error asking for confirmation: EOF")),
                Some(v) if v.eq_ignore_ascii_case("yes") => return Ok(true),
                Some(v) if v.eq_ignore_ascii_case("no") => return Ok(false),
                Some(_) => {}
            }
        }
        Ok(false)
    }

    fn agree(&self, query: &str, detail: &str) -> Result<(), Diags> {
        if self.force || self.confirm(query, detail).map_err(|d| plain(format!("Error asking for state migration action: {}", text(&d))))? {
            return Ok(());
        }
        Err(plain("Migration aborted by user."))
    }

    fn all(&self, mut all: Vec<String>) -> Result<(), Diags> {
        let (src, dst) = (go_quote(self.src), go_quote(self.dst));
        self.agree(&format!("Do you want to migrate all workspaces to backend {dst}?"), &format!("Both the existing {src} backend and the newly configured {dst} backend\nsupport workspaces. During the migration, Terraform will copy\nall workspaces (with the same names). THIS WILL OVERWRITE any conflicting\nstates in the destination.\n\nTerraform initialization doesn't currently migrate only select workspaces.\nIf you want to migrate a select number of workspaces, you must manually\npull and push those states.\n\nIf you answer \"yes\", Terraform will migrate all states. If you answer\n\"no\", Terraform will abort."))?;
        all.sort();
        for w in &all {
            self.one(w, w, true).map_err(|d| plain(format!("Error migrating the workspace {} from the previous {src} backend\nto the newly configured {dst} backend:\n    {}\n\nTerraform copies workspaces in alphabetical order. Any workspaces\nalphabetically earlier than this one have been copied. Any workspaces\nlater than this haven't been modified in the destination. No workspaces\nin the source state have been modified.\n\nPlease resolve the error above and run the initialization command again.\nThis will attempt to copy (with permission) all workspaces again.", go_quote(w), text(&d))))?;
        }
        Ok(())
    }

    /// Copies the selected workspace to a backend that has room for one.
    fn current(&self) -> Result<(), Diags> {
        let now = self.s.workspace();
        let (src, dst) = (go_quote(self.src), go_quote(self.dst));
        self.agree(&format!("Destination backend {dst} doesn't support workspaces.\nDo you want to copy only your current workspace?"), &format!("The existing {src} backend supports workspaces and you currently are\nusing more than one. The newly configured {dst} backend doesn't support\nworkspaces. If you continue, Terraform will copy your current workspace {}\nto the default workspace in the new backend. Your existing workspaces in the\nsource backend won't be modified. If you want to switch workspaces, back them\nup, or cancel altogether, answer \"no\" and Terraform will abort.", go_quote(&now)))?;
        self.s.select("default").map_err(plain)?;
        self.one(&now, "default", self.force)
    }

    fn load(&self, b: &Backend, kind: &str, w: &str) -> Result<State, Diags> {
        b.read(w).map(Option::unwrap_or_default).map_err(|e| plain(format!("Error loading state:\n    {e}\n\nTerraform failed to load the default state from the {} backend.\nState migration cannot occur unless the state can be loaded.\nState migration has been aborted. The state in both the\nsource and the destination remain unmodified. Please resolve the\nabove error and try again.", go_quote(kind))))
    }

    fn one(&self, from: &str, to: &str, force: bool) -> Result<(), Diags> {
        if self.load(self.from, self.src, from)?.is_empty() {
            return Ok(());
        }
        let same = |a: &State, b: &State| a.same_content(b) && a.lineage == b.lineage;
        if same(&self.load(self.from, self.src, from)?, &self.load(self.to, self.dst, to)?) {
            return Ok(());
        }
        let l = |op| -> Result<_, Diags> { Ok(Locking { on: self.a.on("lock", true), wait: wait(self.a)?, op }) };
        // Both sides stay locked until the copy is complete.
        let held = Access::open(self.again[0].map_or_else(|| Session::open_backend(self.old), |f| Ok(f()))?, from, None, Some("-"), l("migration source state")?)?;
        let target = Access::open(self.again[1].map_or_else(|| Session::open_backend(self.new), |f| Ok(f()))?, to, None, None, l("migration destination state")?)?;
        let old = held.state();
        let new = target.state();
        if old.is_empty() {
            return Ok(());
        }
        if !force {
            if !self.s.input {
                return Err(plain("Can't ask approval for state migration when interactive input is disabled.\n\nPlease remove the \"-input=false\" option and try again."));
            }
            if !self.approve(&old, &new)? {
                return Ok(());
            }
        }
        let (src, dst) = (go_quote(self.src), go_quote(self.dst));
        target.adopt(&old).map_err(|e| plain(format!("Error copying state from the previous {src} backend to the newly configured\n{dst} backend:\n    {e}\n\nThe state in the previous backend remains intact and unmodified. Please resolve\nthe error above and try again.")))?;
        drop(held);
        Ok(())
    }

    fn approve(&self, old: &State, new: &State) -> Result<bool, Diags> {
        let (src, dst) = (go_quote(self.src), go_quote(self.dst));
        let query = "Do you want to copy existing state to the new backend?";
        if new.is_empty() {
            return self.confirm(query, &format!("Pre-existing state was found while migrating the previous {src} backend to the\nnewly configured {dst} backend. No existing state was found in the newly\nconfigured {dst} backend. Do you want to copy this state to the new {dst}\nbackend? Enter \"yes\" to copy and \"no\" to start with an empty state."));
        }
        let dir = Scratch::new().map_err(|e| plain(format!("Error creating temporary directory: {e}")))?;
        let save = |n: String, s: &State| {
            let p = dir.0.join(n);
            std::fs::write(&p, s.to_json().pretty(2) + "\n").map(|()| p).map_err(|e| plain(format!("Error saving temporary state: {e}")))
        };
        let one = save(format!("1-{}.tfstate", self.src), old)?;
        let two = save(format!("2-{}.tfstate", self.dst), new)?;
        self.confirm(query, &format!("Pre-existing state was found while migrating the previous {src} backend to the\nnewly configured {dst} backend. An existing non-empty state already exists in\nthe new backend. The two states have been saved to temporary files that will be\nremoved after responding to this query.\n\nPrevious (backend {src}): {}\nNew      (backend {dst}): {}\n\nDo you want to overwrite the state in the new backend with the previous state?\nEnter \"yes\" to copy and \"no\" to start with the existing state in the newly\nconfigured {dst} backend.", one.display(), two.display()))
    }
}
