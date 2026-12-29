//! Commands around the main workflow.

use crate::cli::{drain, reading_core, wait};
use crate::config::{self, Config, ResKey};
use crate::core::{lock, Core, Opts, Phase, Rep};
use crate::decode::decode;
use crate::diag::{Diag, Diags};
use crate::json::Json;
use crate::plan::{load, store};
use crate::render::console;
use crate::session::{usage, Access, Args, Locking, Session};
use crate::state::{Addr, Inst, Key, State, Target};
use crate::value::{go_quote, Type, Value, SENSITIVE};
use crate::view::{output_values, View};
use std::collections::BTreeMap;
use std::io::IsTerminal;
use std::path::Path;
use std::sync::atomic::Ordering;

pub fn run(cmd: &str, s: &Session, a: &Args) -> Result<i32, Diags> {
    match cmd {
        "output" => output(s, a),
        "show" => show(s, a),
        "state" => state_cmd(s, a),
        "taint" => taint(s, a, true),
        "untaint" => taint(s, a, false),
        "workspace" => workspace(s, a, false),
        "env" => workspace(s, a, true),
        "console" => console_cmd(s, a),
        "graph" => graph(s, a),
        "providers" => providers(s, a),
        "import" => import(s, a),
        "force-unlock" => unlock(s, a),
        "login" => crate::login::login(s, a),
        "logout" => crate::login::logout(s, a),
        "metadata" => crate::introspect::metadata(s, a),
        "modules" => crate::introspect::modules(s, a),
        "fmt" => crate::fmt::command(s, a),
        c => Err(Diag::error("Unknown command", format!("There is no command named {}.", go_quote(c))).into()),
    }
}

fn args<const N: usize>(a: &Args, what: &str) -> Result<[String; N], Diags> {
    a.pos.clone().try_into().map_err(|_| Diag::error("Required argument missing", what).into())
}

/// An error followed by how the command is used.
fn explain(s: &Session, text: &str, cmd: &str, sub: Option<&str>) -> Result<i32, Diags> {
    s.show(vec![Diag::bare(text)]);
    s.show(vec![Diag::bare(crate::cli::help(cmd, sub).trim_end())]);
    Ok(1)
}

/// The configuration, or an empty one where none is needed.
fn any_config(s: &Session) -> Result<Config, Diags> {
    if config::has_config(Path::new(".")) {
        s.config().or_else(|d| {
            // Looking things up does not need the required version.
            if d.iter().all(|d| d.summary == "Unsupported Terraform Core version") {
                config::load_root(Path::new("."))
            } else {
                Err(d)
            }
        })
    } else {
        Ok(Config { modules: vec![config::Module { dir: ".".into(), ..Default::default() }], warnings: Vec::new() })
    }
}

fn open(s: &Session, a: &Args, op: Option<&str>) -> Result<Access, Diags> {
    let root = if config::has_config(Path::new(".")) { Some(config::load_root(Path::new("."))?) } else { None };
    let vars = match &root {
        Some(c) => s.vars(c, a)?.0,
        None => BTreeMap::new(),
    };
    let b = s.backend(root.as_ref(), &vars)?;
    // Writing state the hosted workspace's Terraform could not read is refused.
    if let crate::backend::Backend::Remote(r) = &b {
        if let Some(c) = r.cloud().filter(|_| op.is_some()) {
            let ws = c.remote_name(&s.workspace()).and_then(|n| c.find(&n)).map_err(crate::cloud::diags)?;
            if let Some(message) = ws.and_then(|w| c.version_conflict(&w)) {
                if !a.on("ignore-remote-version", false) {
                    return Err(Diag::error("Incompatible Terraform version", format!("{message}\n\nIf you're sure you want to upgrade the state, you can force Terraform to continue using the -ignore-remote-version flag. This may result in an unusable workspace.")).into());
                }
                s.show(vec![Diag::warning("Incompatible Terraform version", message)]);
            }
        }
    }
    Access::open(b, &s.workspace(), a.get("state"), a.get("backup"), Locking { on: op.is_some() && a.on("lock", true), wait: wait(a)?, op: op.unwrap_or("") })
}

/// Problems with the contents of a state file, told as a failure to read it.
fn refreshing(d: Diags) -> Diags {
    if !d.iter().all(|d| crate::statefile::is_problem(&d.summary)) {
        return d;
    }
    let all: Vec<String> = d.iter().map(|d| format!("{}: {}", d.summary, d.detail)).collect();
    let why = match &all[..] {
        [one] => one.clone(),
        _ => format!("{} problems:\n\n- {}", all.len(), all.join("\n- ")),
    };
    Diag::error("Failed to refresh the state", format!("Error refreshing the state: {why}")).into()
}

// ---- validate ----

/// Checks everything that can be checked without evaluating real values.
pub fn check_config(core: &Core) -> bool {
    let cfg = &core.cfg;
    for (m, md) in cfg.modules.iter().enumerate() {
        for r in md.resources.values() {
            for p in &r.provisioners {
                if crate::remote::provisioner_schema(&p.ty).is_none() {
                    core.report(Diag::error("Missing required provisioner plugin", format!("This configuration requires provisioner plugin {}, which isn't available. If you're intending to use an external provisioner plugin, you must install it manually into one of the plugin search directories before running Terraform.", go_quote(&p.ty))));
                }
            }
        }
        for (k, r) in &md.resources {
            let p = crate::graph::resource_provider(cfg, m, k);
            if p.key.1.is_some() && !cfg.modules[p.module].providers.contains_key(&p.key) {
                let at = if m == 0 { String::new() } else { md.path_str() + "." };
                let (name, p) = (format!("{at}{k}"), p.state_string(cfg));
                core.report(Diag::error("Provider configuration not present", format!("To work with {name} its original provider configuration at {p} is required, but it has been removed. This occurs when a provider configuration is removed while objects created by that provider still exist in the state. Re-add the provider configuration to destroy {name}, after which you can remove the provider configuration again.")));
                let _ = r;
            }
        }
    }
    !core.failed()
}

pub fn validate_all(core: &Core) {
    core.any_input.store(true, Ordering::Relaxed);
    core.enter(Phase::Validate);
    validate_parts(core);
    // These describe shapes, not instances, and mean nothing to later phases.
    lock(&core.values).clear();
    core.any_input.store(false, Ordering::Relaxed);
}

fn validate_parts(core: &Core) {
    if !check_config(core) || !crate::actions::ready(core) {
        return;
    }
    crate::imports::check(core);
    let order = crate::graph::order(&core.graph.direct).unwrap_or_default();
    for i in order {
        let (m, k) = &core.graph.res[i];
        // What uses something broken can only repeat the problem.
        let bad = |d: &usize| lock(&core.broken).contains(&core.graph.res[*d]);
        if core.graph.direct[i].iter().any(bad) {
            lock(&core.broken).insert((*m, k.clone()));
            continue;
        }
        let before = core.errors();
        validate_resource(core, *m, k);
        if core.errors() > before {
            lock(&core.broken).insert((*m, k.clone()));
        }
    }
    crate::actions::check(core);
    crate::query::check(core);
    for (m, md) in core.cfg.modules.iter().enumerate() {
        let Ok(insts) = core.instances(m) else { continue };
        let Some((path, _)) = insts.first() else { continue };
        for v in md.vars.keys() {
            let _ = core.variable(m, path, v);
        }
        let plain = Rep::default();
        let deps = md.outputs.values().flat_map(|o| &o.depends_on).chain(md.calls.values().flat_map(|c| &c.depends_on)).chain(md.ephemerals.values().flat_map(|e| &e.depends_on));
        deps.for_each(|d| core.scope(m, path, &plain).dependency(d));
        for o in md.outputs.keys() {
            let _ = core.output(m, path, o);
        }
        for k in md.ephemerals.keys() {
            let _ = core.ephemeral(m, path, k);
        }
        core.every_local(m, path);
        for key in md.providers.keys() {
            let _ = core.provider(&crate::graph::provider_ref(&core.cfg, m, key.clone()));
        }
    }
}

fn validate_resource(core: &Core, m: usize, k: &crate::config::ResKey) {
    let r = &core.cfg.modules[m].resources[k];
    let Ok(insts) = core.instances(m) else { return };
    let Some((path, _)) = insts.first() else { return };
    let a = Addr { module: path.clone(), res: k.clone(), key: Key::None };
    let name = a.config_str();
    let p = crate::graph::resource_provider(&core.cfg, m, k);
    let _ = core.expand_res(r, &core.scope(m, path, &Rep::default()));
    // Individual instances are not the point here, only their shape.
    let rep = Rep {
        count: r.count.as_ref().map(|_| Value::unknown(Type::Num)),
        each: r.for_each.as_ref().map(|_| (Value::unknown(Type::Str), Value::unknown(Type::Dyn))),
    };
    let plain = Rep::default();
    r.depends_on.iter().for_each(|d| core.scope(m, path, &plain).dependency(d));
    let Ok(prov) = core.provider(&p) else { return };
    let Ok(s) = core.schema(&prov, k, Some(r.range)) else { return };
    let scope = core.scope(m, path, &rep).of(&name);
    // Nothing about the object is certain yet, only its shape.
    if let Type::Object(m) = &s.ty() {
        core.set_value(&a, Value::object(m.attrs.iter().map(|(k, t)| (k.clone(), Value::unknown(t.clone()))).collect()));
    }
    match decode(&r.body, &s, r.range, &scope, &Vec::new()) {
        Ok(v) => {
            crate::ephemeral::report_misplaced(core, &v, &s, &r.body, r.range, &name);
            let d = prov.validate_resource(&(k.data, k.ty.clone()), &s, &v.unmark_deep());
            core.report_provider(d, &name, Some((&r.body, r.range)));
        }
        Err(_) if r.generated.is_some() => {}
        Err(d) => d.into_iter().for_each(|d| core.report(d)),
    }
    for p in &r.provisioners {
        let before = core.errors();
        check_provisioner(core, p, &core.scope(m, path, &rep).with_self(Value::unknown(Type::Dyn)));
        // The first provisioner found to be wrong ends the look at them.
        if core.errors() > before {
            break;
        }
    }
    for e in r.pre.iter().flat_map(|c| [&c.cond, &c.message]) {
        let _ = core.eval(e, &scope);
    }
    let own = core.scope(m, path, &rep).of(&name).with_self(Value::unknown(s.ty()));
    for e in r.post.iter().flat_map(|c| [&c.cond, &c.message]) {
        let _ = core.eval(e, &own);
    }
    let mut wrong = false;
    for (path, at) in r.ignore.iter().zip(&r.ignore_r) {
        use crate::{hcl::Step, render::PStep};
        let steps: Vec<Step> = path.iter().map(|p| match p {
            PStep::Attr(n) => Step::Attr(n.clone(), *at),
            PStep::Index(v) => Step::Index(v.clone(), *at),
        }).collect();
        if let Err(d) = crate::refcheck::follow(&s, &steps) {
            wrong = true;
            core.report(d);
        } else if wrong {
        } else if let [PStep::Attr(n)] = &path[..] {
            if s.attrs.get(n).is_some_and(|a| a.computed && !a.optional) {
                core.report(Diag::warning("Redundant ignore_changes element", format!("Adding an attribute name to ignore_changes tells Terraform to ignore future changes to the argument in configuration after the object has been created, retaining the value originally configured.\n\nThe attribute {n} is decided by the provider alone and therefore there can be no configured value to compare with. Including this attribute in ignore_changes has no effect. Remove the attribute from ignore_changes to quiet this warning.")).at(crate::core::type_label(r.range)));
            }
        }
    }
}

fn check_provisioner(core: &Core, p: &crate::config::Provisioner, scope: &crate::core::At) {
    let Some(schema) = crate::remote::provisioner_schema(&p.ty) else { return };
    // The provisioner looks at its arguments even when some of them are wrong,
    // so what was written still counts as set.
    let given = decode(&p.body, &schema, p.range, scope, &Vec::new()).map(|v| v.unmark_deep()).unwrap_or_else(|d| {
        d.into_iter().for_each(|d| core.report(d));
        Value::object(p.body.attrs.iter().map(|a| (a.name.clone(), Value::unknown(Type::Dyn))).collect())
    });
    if let Some((s, d)) = crate::remote::check(&p.ty, &given) {
        core.report(Diag::error(s, d));
    }
    if let Some((body, r)) = &p.conn {
        if let Err(d) = decode(body, &crate::remote::connection_schema(), *r, scope, &Vec::new()) {
            // Nothing is suggested for a misspelt connection argument.
            d.into_iter().for_each(|mut d| {
                if let Some(at) = d.detail.find(" Did you mean ") {
                    d.detail.truncate(at);
                }
                core.report(d)
            });
        }
    }
}

pub fn validate(s: &Session, a: &Args) -> Result<i32, Diags> {
    let json = a.on("json", false);
    if a.pos.len() > 1 {
        return Err(usage(Diag::error("Too many command line arguments", "Expected at most one positional argument.")));
    }
    let diags = (|| -> Result<Diags, Diags> {
        let dir = a.pos.first().map_or(".", |d| d);
        if !Path::new(dir).is_dir() {
            return Err(Diag::error("Failed to read module directory", format!("Module directory {dir} does not exist or cannot be read.")).into());
        }
        let loaded = s.load_from(Path::new(dir), a.on("query", false));
        let tests = if a.on("no-tests", false) || dir != "." { Ok(Default::default()) } else { crate::testing::prepare(s, a) };
        let (cfg, (tests, others, remarks)) = match (loaded, tests) {
            (Ok(c), Ok(t)) => (c, t),
            (c, t) => return Err(c.err().into_iter().chain(t.err()).flatten().collect()),
        };
        let mut mixed = crate::wiring::tests(&cfg, &tests, &others);
        mixed.retain(|d| !cfg.warnings.contains(d));
        if crate::diag::has_errors(&mixed) {
            return Err(mixed);
        }
        let state = State::default();
        let plugins = s.locate_plugins(&cfg, &state, true)?;
        let core = Core::new(cfg, s.opts(BTreeMap::new()), plugins, state)?;
        lock(&core.diags).extend(mixed);
        validate_all(&core);
        let mut d = core.cfg.warnings.clone();
        d.extend(remarks);
        let mut found = drain(&core);
        found.extend(core.cfg.modules[0].backend.as_ref().and_then(crate::session::unsupported_backend));
        let mut seen = std::collections::BTreeSet::new();
        for f in &tests {
            found.extend(crate::testing::stray(&core.cfg, f));
            for r in &f.runs {
                let other = others.get(&(f.name.clone(), r.name.clone()));
                if let (Some(o), Some(m)) = (other, r.module.as_ref().filter(|m| crate::modules::is_local(&m.source) && seen.insert(m.source.clone()))) {
                    let _ = m;
                    let state = State::default();
                    let plugins = s.locate_plugins(o, &state, true)?;
                    let c = Core::new(o.clone(), s.opts(BTreeMap::new()), plugins, state)?;
                    validate_all(&c);
                    found.extend(c.cfg.warnings.iter().cloned());
                    found.extend(drain(&c));
                }
                crate::testing::check_run(other.unwrap_or(&core.cfg), f, r, false, &mut found);
            }
        }
        for x in found {
            // The same expression can be reached in several ways.
            if !d.contains(&x) {
                d.push(x);
            }
        }
        Ok(d)
    })().unwrap_or_else(|d| d);
    let errors = diags.iter().filter(|d| d.error).count();
    if json {
        let j = Json::Obj(vec![
            ("format_version".into(), Json::str("1.0")), ("valid".into(), Json::Bool(errors == 0)), ("error_count".into(), Json::int(errors as i64)),
            ("warning_count".into(), Json::int((diags.len() - errors) as i64)), ("diagnostics".into(), Json::Arr(diags.iter().map(crate::jsonout::diag).collect())),
        ]);
        println!("{}", j.pretty(2));
        return Ok((errors > 0) as i32);
    }
    let warned = diags.len() > errors;
    if !s.show(diags) {
        println!("{}{}\n", crate::render::color("[green][bold]Success![reset] The configuration is valid", s.color), if warned { ", but there were some validation warnings\nas shown above." } else { "." });
        return Ok(0);
    }
    Ok(1)
}

// ---- output and show ----

const NO_OUTPUTS: &str = "The state file either has no outputs defined, or all the defined outputs are empty. Please define an output in your configuration with the `output` keyword and run `terraform refresh` for it to become available. If you are using interpolation, please verify the interpolated value is not empty. You can use the `terraform console` command to assist.";

fn output(s: &Session, a: &Args) -> Result<i32, Diags> {
    let (json, raw) = (a.on("json", false), a.on("raw", false));
    let mut bad = Diags::new();
    if a.pos.len() > 1 {
        bad.push(Diag::error("Unexpected argument", "The output command expects exactly one argument with the name of an output variable or no arguments to show all outputs."));
    }
    if json && raw {
        bad.push(Diag::error("Invalid output format", "The -raw and -json options are mutually-exclusive."));
    } else if raw && a.pos.is_empty() {
        bad.push(Diag::error("Output name required", "You must give the name of a single output value when using the -raw option."));
    }
    if !bad.is_empty() {
        return Err(usage(bad));
    }
    let st = open(s, a, None)?.state();
    let none = |s: &Session| s.show(vec![Diag::warning("No outputs found", NO_OUTPUTS)]);
    if let Some(n) = a.pos.first() {
        if st.outputs.is_empty() && !json {
            // Raw output is nothing at all when there is nothing.
            if !raw {
                none(s);
            }
            return Ok(0);
        }
        let v = st.outputs.get(&**n).ok_or_else(|| Diag::error(format!("Output {} not found", go_quote(n)), "The output variable requested could not be found in the state file. If you recently added this to your configuration, be sure to run `terraform apply`, since the state won't be updated with new output variables until that command is run."))?;
        if json {
            println!("{}", v.to_plain_json().compact());
        } else if raw {
            let t = v.convert(&Type::Str).ok().filter(|_| v.ty.is_primitive());
            let t = t.ok_or_else(|| Diag::error("Unsupported value for raw output", format!("The -raw option only supports strings, numbers, and boolean values, but output value {} is {}.\n\nUse the -json option for machine-readable representations of output values that have complex types.", go_quote(n), v.ty.friendly())))?;
            print!("{}", t.as_str().ok_or_else(|| Diag::error("Unsupported value for raw output", "The value is null, so there is nothing to print."))?);
        } else {
            println!("{}", console(&v.unmark_deep(), 0));
        }
        return Ok(0);
    }
    if json {
        println!("{}", crate::jsonout::outputs(&st.outputs, true).pretty(2));
        return Ok(0);
    }
    if st.outputs.is_empty() {
        none(s);
        return Ok(0);
    }
    print!("{}", output_values(&st.outputs));
    Ok(0)
}

fn show(s: &Session, a: &Args) -> Result<i32, Diags> {
    if a.pos.len() > 1 {
        return Err(crate::session::usage(Diag::error("Too many command line arguments", "Expected at most one positional argument.")));
    }
    let json = a.on("json", false);
    if let Some(p) = a.pos.first() {
        crate::planfile::preload(Path::new(p));
    }
    let cfg = any_config(s)?;
    let mut state = None;
    if let Some(p) = a.pos.first() {
        if let Some(run) = crate::cloud::run::bookmark(p) {
            let saved = s.saved_backend();
            let backend = crate::session::Session::open_backend(saved.as_ref())?;
            let cloud = match &backend {
                crate::backend::Backend::Remote(r) => r.cloud(),
                _ => None,
            };
            let Some(cloud) = cloud else { return Err(Diag::error("Couldn't show plan", "HCP Terraform must be configured to show a saved cloud plan.").into()) };
            return crate::cloud::run::show(s, cloud, &run, json);
        }
        let unreadable = |state: String, plan: String| Diag::error("Failed to read the given file as a state or plan file", format!("State read error: {state}\n\nPlan read error: {plan}"));
        if Path::new(p).is_dir() {
            let why = if cfg!(windows) { "Incorrect function." } else { "is a directory" };
            return Err(unreadable(format!("Error reading {p} as a statefile: Failed to read state file: The state file could not be read: read {p}: {why}"), crate::planfile::refusal(Path::new(p))).into());
        }
        if std::fs::read(p).is_ok_and(|d| d.starts_with(b"tfplan")) {
            return Err(Diag::error("Couldn't show local plan", format!("Plan read error: {}", crate::planfile::refusal(Path::new(p)))).into());
        }
        let plan = crate::planfile::open(Path::new(p)).map_err(|e| {
            let e = e.split(" (os error").next().unwrap_or(&e).to_string();
            if Path::new(p).exists() { unreadable("the file is not a state snapshot".into(), e) } else { unreadable(format!("Error loading statefile: {e}"), format!("couldn't load the provided path as either a local plan file ({e}) or a saved cloud plan ({e})")) }
        })?;
        if let Some(plan) = plan {
            let plugins = s.plugins(&cfg, &plan.prior)?;
            let mut core = Core::new(cfg, Opts { color: s.color, ..plan.opts.clone() }, plugins, plan.prior.clone())?;
            let outs = plan.restore(&mut core).map_err(|e| {
                let mut d = drain(&core);
                d.push(Diag::error("Failed to read the saved plan", e));
                d
            })?;
            if json {
                println!("{}", crate::jsonout::plan(&core, &outs).map_err(|()| drain(&core))?.compact());
            } else {
                let v = View { core: &core, color: s.color, width: s.width, errored: plan.errored, automation: s.automation };
                print!("{}", v.plan(&outs));
            }
            return Ok(0);
        }
        let failed = |e: String| unreadable(format!("Error reading {p} as a statefile: {e}"), crate::planfile::refusal(Path::new(p)));
        state = Some(crate::state::read_file(Path::new(p)).map_err(failed)?.ok_or_else(|| failed("no state".into()))?);
    }
    let st = match state {
        Some(s) => s,
        None => open(s, a, None)?.state(),
    };
    if json && st.absent() {
        println!("{{\"format_version\":\"1.0\"}}");
        return Ok(0);
    }
    if !json && st.absent() {
        println!("No state.");
        return Ok(0);
    }
    let core = reading_core(s, a, cfg, st)?;
    core.enter(Phase::Validate);
    if let Some(why) = crate::jsonout::unshowable(&core) {
        eprintln!("Failed to marshal state to json: {why}");
        return Ok(1);
    }
    if json {
        println!("{}", crate::jsonout::state(&core).map_err(|()| drain(&core))?.compact());
    } else {
        print!("{}", View { core: &core, color: s.color, width: s.width, errored: false, automation: s.automation }.state()?);
    }
    Ok(0)
}

// ---- state ----

/// Readies the documented JSON form of a state about to be written, for the
/// backends that take it. Best effort: the state is saved either way.
fn describe(s: &Session, a: &Args, st: &State) {
    if !crate::cloud::JSON_WANTED.load(Ordering::Relaxed) {
        return;
    }
    let full = any_config(s).and_then(|cfg| reading_core(s, a, cfg, st.clone())).ok().and_then(|core| {
        core.enter(Phase::Validate);
        crate::jsonout::state(&core).ok()
    });
    *lock(&crate::cloud::JSON_STATE) = full.map(|j| j.compact());
}

fn save(s: &Session, a: &Args, acc: &Access, st: &State) -> Result<(), Diags> {
    describe(s, a, st);
    acc.write(st).map_err(|e| Diag::error("Failed to save the state", e).into())
}

fn target(t: &str) -> Result<Target, Diags> {
    // Only whole modules may be picked by wildcard.
    let steps: Vec<&str> = t.split('.').collect();
    let modules_only = steps.len().is_multiple_of(2) && steps.chunks(2).all(|c| c[0] == "module");
    if t.contains("[*]") && !modules_only {
        return Err(Diag::error("Invalid resource address", format!("The address {t} contains a wildcard. Wildcards are only supported in module addresses, where they select every instance of a module. A resource address must refer to a single resource or resource instance.")).into());
    }
    // Without a key a module step already stands for every instance.
    let t = if modules_only || t.starts_with("module.") { t.replacen("[*]", "", t.matches("[*]").count()) } else { t.to_string() };
    Target::read(&t, "").map_err(Into::into)
}

fn sorted(st: &State) -> Vec<(&Addr, &Inst)> {
    let mut v: Vec<_> = st.resources.iter().collect();
    v.sort_by_key(|(a, _)| (a.module.clone(), !a.res.data, (*a).clone()));
    v
}

fn unsaved(e: impl std::fmt::Display) -> Diag {
    Diag::error("Failed to save the state", format!("Terraform encountered an error when saving state: {e}"))
}

fn fields<const N: usize>(f: [(&str, Json); N]) -> Json {
    Json::Obj(f.into_iter().map(|(k, v)| (k.into(), v)).collect())
}

/// What `state show -json` prints.
fn shown(resource: Json, problems: &[Diag]) -> Json {
    let problems = problems.iter().map(crate::jsonout::diag).collect();
    fields([("format_version", Json::str("1.0")), ("resource", resource), ("diagnostics", Json::Arr(problems))])
}

/// The instances each address selects in turn, repeats included.
fn picked(st: &State, pos: &[String], allow_missing: bool) -> Result<Vec<Addr>, Diags> {
    let every: Vec<Addr> = sorted(st).into_iter().map(|(a, _)| a.clone()).collect();
    if pos.is_empty() {
        return Ok(every);
    }
    let (mut out, mut bad) = (Vec::new(), Diags::new());
    for t in pos {
        match target(t) {
            Ok(want) => {
                let n = out.len();
                out.extend(every.iter().filter(|x| want.selects(x, false)).cloned());
                if out.len() == n && !allow_missing {
                    bad.extend(lookup(st, std::slice::from_ref(t)).err().unwrap_or_default());
                }
            }
            Err(d) => bad.extend(d),
        }
    }
    if bad.is_empty() { Ok(out) } else { Err(bad) }
}

/// The instances that addresses select, which is all of them for none.
fn lookup(st: &State, pos: &[String]) -> Result<std::collections::BTreeSet<Addr>, Diags> {
    if pos.is_empty() {
        return Ok(st.resources.keys().cloned().collect());
    }
    let mut hits = std::collections::BTreeSet::new();
    let mut bad = Vec::new();
    for t in pos {
        let want = match Target::read(t, "") {
            Ok(t) => t,
            Err(e) => {
                bad.push(e);
                continue;
            }
        };
        let n = hits.len();
        hits.extend(st.resources.keys().filter(|x| want.selects(x, false)).cloned());
        if hits.len() == n && !st.resources.keys().any(|x| want.selects(x, false)) {
            let (what, more) = match &want.res {
                None => ("module", format!("The current state contains no module at {t}. If you've just added this module to the configuration, you must run \"terraform apply\" first to create the module's entry in the state.")),
                Some((_, Some(_))) => ("resource instance", format!("The current state contains no resource instance {t}. If you've just added its resource to the configuration or have changed the count or for_each arguments, you must run \"terraform apply\" first to update the resource's entry in the state.")),
                Some(_) => ("resource", format!("The current state contains no resource {t}. If you've just added this resource to the configuration, you must run \"terraform apply\" first to create the resource's entry in the state.")),
            };
            bad.push(Diag::error(format!("Unknown {what}"), more));
        }
    }
    if !bad.is_empty() {
        return Err(bad);
    }
    Ok(hits)
}

fn state_cmd(s: &Session, a: &Args) -> Result<i32, Diags> {
    let mut a = Args { flags: a.flags.clone(), pos: a.pos.clone() };
    #[cfg(feature = "experiments")]
    if a.pos.first().is_some_and(|p| p == "migrate") {
        return crate::statestore::migrate(s, &a);
    }
    if a.pos.first().is_none_or(|p| !["identities", "list", "mv", "pull", "push", "replace-provider", "rm", "show"].contains(&&**p)) {
        print!("{}", crate::cli::help("state", None));
        return Ok(1);
    }
    let sub = a.pos.remove(0);
    let missing = || Diag::error("No state file was found!\n\nState management commands require a state file. Run this command\nin a directory where Terraform has been run or use the -state flag\nto point the command to a specific state location.", "");
    let present = |st: State| -> Result<State, Diags> { if st.absent() { Err(missing().into()) } else { Ok(st) } };
    match &*sub {
        "list" => {
            let st = present(open(s, &a, None).map_err(refreshing)?.state())?;
            // An instance selected twice is listed twice.
            for x in picked(&st, &a.pos, false)? {
                let id = a.get("id").is_none_or(|id| st.resources[&x].current.iter().any(|o| o.attrs.as_ref().and_then(|j| j.get("id")).and_then(Json::as_str) == Some(id)));
                if id {
                    println!("{x}");
                }
            }
            Ok(0)
        }
        "identities" => {
            if !a.on("json", false) {
                return Err(Diag::error("Missing required -json flag", "The `terraform state identities` command requires the `-json` flag.").into());
            }
            // Problems are reported in the same shape as the answer.
            let answer = || -> Result<(), Diags> {
                let st = open(s, &a, None).map_err(refreshing)?.state();
                if st.absent() {
                    return Err(Diag::error("No state file was found", "State management commands require a state file. Run this command\nin a directory where Terraform has been run or use the -state flag\nto point the command to a specific state location.").into());
                }
                let hits = lookup(&st, &a.pos)?;
                let found: BTreeMap<String, Json> = st.resources.iter().filter(|(x, _)| hits.contains(*x)).filter_map(|(x, i)| {
                    let o = i.current.as_ref()?;
                    let id = o.attrs.as_ref().and_then(|j| j.get("id")).and_then(Json::as_str);
                    a.get("id").is_none_or(|w| id == Some(w)).then(|| Some((x.to_string(), o.identity.as_ref()?.1.clone())))?
                }).collect();
                let out = Json::Obj([("format_version".to_string(), Json::str("1.0")), ("identities".into(), Json::Obj(found.into_iter().collect()))].into_iter().collect());
                println!("{}", out.pretty(2));
                Ok(())
            };
            let Err(found) = answer() else { return Ok(0) };
            let listed = found.iter().map(crate::jsonout::diag).collect();
            let out = Json::Obj([("format_version".to_string(), Json::str("1.0")), ("identities".into(), Json::Obj(Default::default())), ("diagnostics".into(), Json::Arr(listed))].into_iter().collect());
            eprintln!("{}", out.pretty(2));
            Ok(1)
        }
        "show" => {
            let [t] = args(&a, "Exactly one argument expected: the address of a resource instance to show.").map_err(|d| usage(d))?;
            let json = a.on("json", false);
            let show = || -> Result<(), Diags> {
                let how = "\n\nThis command requires that the address references one specific instance.\nTo view the available instances, use \"terraform state list\". Please modify\nthe address to reference a specific instance.";
                let addr = Target::read_instance(&t, "").map_err(|_| Diag::error(format!("Error parsing instance address: {t}{how}"), ""))?;
                let read = open(s, &a, None)?.state();
                s.plugins(&any_config(s)?, &State::default())?;
                let st = present(read)?;
                let mut inst = st.resources.get(&addr).filter(|i| i.current.is_some()).cloned().ok_or_else(|| Diag::error(format!("No instance found for the given address!{how}"), ""))?;
                inst.deposed.clear();
                let one = State { lineage: st.lineage, resources: [(addr, inst)].into(), ..State::default() };
                let core = reading_core(s, &a, any_config(s)?, one)?;
                core.enter(Phase::Validate);
                if let Some(why) = crate::jsonout::unshowable(&core) {
                    return Err(Diag::error(format!("Failed to marshal state to json: {why}"), "").into());
                }
                if json {
                    let r = crate::jsonout::resource(&core).map_err(|()| drain(&core))?;
                    println!("{}", shown(r, &[]).pretty(2));
                } else {
                    print!("{}", View { core: &core, color: s.color, width: s.width, errored: false, automation: s.automation }.state()?);
                }
                Ok(())
            };
            match show() {
                Err(d) if json => {
                    let none = fields([("provider_name", Json::str("")), ("schema_version", Json::int(0))]);
                    println!("{}", shown(none, &d).pretty(2));
                    Ok(1)
                }
                r => r.map(|()| 0),
            }
        }
        "pull" => {
            let acc = open(s, &a, None).map_err(refreshing)?;
            let st = acc.state();
            // Anything but a file shows what it has even before the first write.
            if !st.absent() || !acc.local() {
                println!("{}", st.text());
            }
            Ok(0)
        }
        "push" => {
            let [p] = args(&a, "Exactly one argument expected: the path to a Terraform state file.")?;
            let new = if p == "-" {
                let mut t = String::new();
                std::io::Read::read_to_string(&mut std::io::stdin(), &mut t).map_err(|e| Diag::error("Error reading the state", e.to_string()))?;
                crate::state::decode(&t)
            } else {
                if let Err(e) = std::fs::File::open(&p) {
                    return Err(Diag::error("Failed to open state", format!("Error opening state {}: open {p}: {}", go_quote(&p), crate::registry::plain(&e))).into());
                }
                crate::state::read_file(Path::new(&p)).map(Option::unwrap_or_default)
            }.map_err(|e| Diag::error("Failed to read source state", format!("Error reading source state {}: {e}", go_quote(&p))))?;
            let acc = open(s, &a, Some("state-push"))?;
            let old = acc.state();
            // Anything may replace an empty or unnumbered state.
            let empty = old.resources.is_empty() && old.outputs.is_empty();
            if !a.on("force", false) && !empty && !old.lineage.is_empty() && !new.lineage.is_empty() {
                if old.lineage != new.lineage {
                    return Err(unsaved(format!("cannot import state with lineage {} over unrelated state with lineage {}", go_quote(&new.lineage), go_quote(&old.lineage))).into());
                }
                if new.serial == old.serial && !old.same_content(&new) {
                    return Err(unsaved(format!("cannot overwrite existing state with serial {} with a different state that has the same serial", new.serial)).into());
                }
                if new.serial < old.serial {
                    return Err(unsaved(format!("cannot import state with serial {} over newer state with serial {}", new.serial, old.serial)).into());
                }
            }
            describe(s, &a, &new);
            acc.replace(&new).map_err(unsaved)?;
            Ok(0)
        }
        "rm" => {
            if a.pos.is_empty() {
                return Err(Diag::error("Required argument missing", "At least one address is required.").into());
            }
            let dry = a.on("dry-run", false);
            let acc = open(s, &a, Some("state-rm"))?;
            let mut st = present(acc.state())?;
            let gone = picked(&st, &a.pos, true)?;
            if gone.is_empty() && dry {
                println!("Would have removed nothing.");
                return Ok(0);
            }
            if gone.is_empty() {
                return Err(Diag::error("Invalid target address", "No matching objects found. To view the available instances, use \"terraform state list\". Please modify the address to reference a specific instance.").into());
            }
            for g in &gone {
                println!("{} {g}", if dry { "Would remove" } else { "Removed" });
                st.remove(g);
            }
            if dry {
                return Ok(0);
            }
            save(s, &a, &acc, &st)?;
            println!("Successfully removed {} resource instance(s).", gone.len());
            Ok(0)
        }
        "mv" => {
            let [from, to] = args(&a, "Exactly two arguments expected: the source and destination addresses.")?;
            let dry = a.on("dry-run", false);
            let (f, t) = (target(&from)?, target(&to)?);
            let legacy: Vec<&str> = [("backup", "-backup"), ("backup-out", "-backup-out")].into_iter().filter(|(k, _)| a.get(k).is_some() && a.get("state").is_none()).map(|x| x.1).collect();
            let acc = open(s, &a, Some("state-mv"))?;
            if !legacy.is_empty() && !acc.local() {
                return Err(Diag::error(format!("Invalid command line options: {}", legacy.join(", ")), "Command line options -backup and -backup-out are legacy options that operate on a local state file only. You must specify a local state file with the -state option or switch to the local backend.").into());
            }
            let mut st = present(acc.state())?;
            let other = match a.get("state-out") {
                Some(p) => Some(Access::open(crate::backend::Backend::local(Path::new("")), "default", Some(p), a.get("backup-out"), Locking { on: a.on("lock", true), wait: wait(&a)?, op: "state-mv" })?),
                None => None,
            };
            let mut dest = other.as_ref().map(|o| o.state());
            let hits: Vec<Addr> = st.resources.keys().filter(|x| f.selects(x, true)).cloned().collect();
            if hits.is_empty() {
                return Err(Diag::error("Invalid source address", format!("Cannot move {from}: does not match anything in the current state.")).into());
            }
            let invalid = |m: String| -> Diags { Diag::error("Invalid target address", m).into() };
            // A resource without a key stands for its only instance, if it has one.
            let whole = matches!(&f.res, Some((_, None))) && !hits.iter().any(|h| h.key == Key::None);
            match (&f.res, &t.res) {
                (None, Some(_)) => return Err(invalid(format!("Cannot move {from} to {to}: the target must also be a module."))),
                (Some(_), None) if whole => return Err(invalid(format!("Cannot move {from} to {to}: the source is a whole resource (not a resource instance) so the target must also be a whole resource."))),
                (Some(_), Some((_, Some(_)))) if whole => return Err(invalid(format!("Cannot move {from} to {to}: the source is a whole resource (not a resource instance) so the target must also be a whole resource."))),
                (Some(_), None) => return Err(invalid(format!("Cannot move {from} to {to}: the target must also be a resource instance."))),
                _ => {}
            }
            let mut wrong = Diags::new();
            if let (Some((x, _)), Some((y, _))) = (&f.res, &t.res) {
                let kind = |d: bool| if d { "data" } else { "managed" };
                let of = |t: &Target, r: &ResKey| Addr { module: t.module.clone(), res: r.clone(), key: Key::None }.to_string();
                let both = format!("Cannot move {} to {}", of(&f, x), of(&t, y));
                if x.data != y.data {
                    wrong.push(Diag::error("Invalid state move request", format!("{both}: a {0} resource can be moved only to another {0} resource address.", kind(x.data))));
                }
                if x.ty != y.ty {
                    wrong.push(Diag::error("Invalid state move request", format!("{both}: resource types don't match.")));
                }
                let there = dest.as_ref().unwrap_or(&st);
                if whole && there.resources.keys().any(|k| k.module == t.module && k.res == *y) {
                    wrong.push(invalid(format!("Cannot move to {}: there is already a resource at that address in the current state.", of(&t, y))).remove(0));
                }
            }
            if !wrong.is_empty() {
                return Err(wrong);
            }
            if f.res.is_none() && dest.as_ref().unwrap_or(&st).resources.keys().any(|k| k.module == t.module) {
                return Err(invalid(format!("Cannot move to {to}: the destination module already exists at that address in the current state.")));
            }
            let mut moved: BTreeMap<String, String> = BTreeMap::new();
            for h in &hits {
                let mut n = h.clone();
                n.module = t.module.iter().cloned().chain(h.module[f.module.len()..].iter().cloned()).collect();
                if let (Some((r, k)), Some((_, fk))) = (&t.res, &f.res) {
                    n.res = r.clone();
                    n.key = match (k, fk) {
                        (Some(k), _) => k.clone(),
                        // A single instance named without its key.
                        (None, Some(_)) => Key::None,
                        (None, None) => h.key.clone(),
                    };
                }
                let there = dest.as_ref().unwrap_or(&st);
                if there.resources.contains_key(&n) {
                    return Err(Diag::error("Invalid target address", format!("Cannot move to {n}: there is already a resource instance at that address in the current state.")).into());
                }
                // Whole modules and resources move as one.
                let (a, b) = match &f.res {
                    None => (crate::state::mod_str(&h.module), crate::state::mod_str(&n.module)),
                    Some(_) if whole => (Addr { key: Key::None, ..h.clone() }.to_string(), Addr { key: Key::None, ..n.clone() }.to_string()),
                    Some(_) => (h.to_string(), to.clone()),
                };
                moved.insert(a, b);
                if dry {
                    continue;
                }
                if let Some(i) = st.resources.remove(h) {
                    dest.as_mut().unwrap_or(&mut st).resources.insert(n, i);
                }
            }
            let report = |verb: &str| moved.iter().for_each(|(a, b)| println!("{verb} {} to {}", go_quote(a), go_quote(b)));
            if dry {
                report("Would move");
                return Ok(0);
            }
            // Nothing keeps depending on an address that has moved away.
            let what = |t: &Target| {
                let path: crate::state::ModPath = t.module.iter().map(|(n, _)| (n.clone(), Key::None)).collect();
                match &t.res {
                    None => (crate::state::mod_str(&path), true),
                    Some((r, _)) => (Addr { module: path, res: r.clone(), key: Key::None }.to_string(), false),
                }
            };
            let (gone, whole_module) = what(&f);
            let under = |x: &str, m: &str| x.strip_prefix(m).is_some_and(|r| r.starts_with('.'));
            for inst in dest.as_mut().unwrap_or(&mut st).resources.values_mut() {
                if let Some(o) = &mut inst.current {
                    if o.deps.iter().any(|d| *d == gone || (whole_module && under(d, &gone))) {
                        o.deps.clear();
                    }
                }
            }
            if let (Some(o), Some(d)) = (&other, &dest) {
                save(s, &a, o, d)?;
            }
            save(s, &a, &acc, &st)?;
            report("Move");
            println!("Successfully moved {} object(s).", moved.len());
            Ok(0)
        }
        "replace-provider" => {
            let [from, to] = args(&a, "Exactly two arguments expected: the from and to provider addresses.")?;
            let p = |t: &str, side: &str| crate::registry::typed(t).map_err(|e| Diag::error(format!("Invalid \"{side}\" provider {}", go_quote(t)), e));
            let (f, t) = match (p(&from, "from"), p(&to, "to")) {
                (Ok(f), Ok(t)) => (f, t),
                (f, t) => return Err(f.err().into_iter().chain(t.err()).collect()),
            };
            let acc = open(s, &a, Some("state-replace-provider"))?;
            let mut st = present(acc.state())?;
            let old = format!("provider[\"{f}\"]");
            let hits: Vec<Addr> = st.resources.iter().filter(|(_, i)| i.provider.contains(&old)).map(|(a, _)| a.clone()).collect();
            if hits.is_empty() {
                println!("No matching resources found.");
                return Ok(0);
            }
            let paint = |t: &str| crate::render::color(t, s.color);
            // Counted and listed as resources, whatever their instances.
            let resources: std::collections::BTreeSet<Addr> = hits.iter().map(|h| Addr { key: Key::None, ..h.clone() }).collect();
            print!("Terraform will perform the following actions:\n\n{}{}{}{}", paint("  [yellow]~[reset] Updating provider:\n"), paint(&format!("    [red]-[reset] {f}\n")), paint(&format!("    [green]+[reset] {t}\n\n")), paint(&format!("[bold]Changing[reset] {} resources:\n\n", resources.len())));
            resources.iter().for_each(|r| println!("  {r}"));
            if !a.on("auto-approve", false) {
                if s.ask_in("\nDo you want to make these changes?\nOnly 'yes' will be accepted to continue.", "", false).as_deref() != Some("yes") {
                    println!("Cancelled replacing providers.");
                    return Ok(0);
                }
            }
            for h in &hits {
                if let Some(i) = st.resources.get_mut(h) {
                    i.provider = i.provider.replace(&old, &format!("provider[\"{t}\"]"));
                }
            }
            save(s, &a, &acc, &st)?;
            println!("\nSuccessfully replaced provider for {} resources.", resources.len());
            Ok(0)
        }
        x => Err(Diag::error("Unknown subcommand", format!("There is no \"terraform state {x}\" command.")).into()),
    }
}

fn taint(s: &Session, a: &Args, on: bool) -> Result<i32, Diags> {
    let verb = if on { "taint" } else { "untaint" };
    let [t] = &a.pos[..] else {
        return Err(Diag::error(if a.pos.is_empty() { "Required argument missing" } else { "Too many command line arguments" }, format!("The {verb} command expects exactly one argument: the address of the resource to {verb}.")).into());
    };
    let addr = Target::read_instance(t, "")?;
    if on && addr.res.data {
        return Err(Diag::error("Cannot taint provided address", format!("{addr} cannot be tainted because it is not a managed resource.")).into());
    }
    let acc = open(s, a, Some(if on { "taint" } else { "untaint" }))?;
    let mut st = acc.state();
    let miss = |d: String| -> Result<i32, Diags> {
        if a.on("allow-missing", false) {
            s.show(vec![Diag::warning("No such resource instance", format!("Resource instance {addr} was not found, but this is not an error because -allow-missing was set."))]);
            return Ok(0);
        }
        Err(Diag::error("No such resource instance", d).into())
    };
    if st.is_empty() {
        return miss("The state currently contains no resource instances whatsoever. This may occur if the configuration has never been applied or if it has recently been destroyed.".into());
    }
    let Some(i) = st.resources.get_mut(&addr) else {
        return miss(format!("There is no resource instance in the state with the address {addr}. If the resource configuration has just been added, you must run \"terraform apply\" once to create the corresponding instance(s) before they can be tainted."));
    };
    let Some(o) = &mut i.current else {
        return Err(Diag::error("No such resource instance", format!("Resource instance {addr} is currently part-way through a create_before_destroy replacement action. Run \"terraform apply\" to complete its replacement before tainting it.")).into());
    };
    if !on && !o.tainted {
        return Err(Diag::error("Resource instance is not tainted", format!("Resource instance {addr} is not currently tainted, and so it cannot be untainted.")).into());
    }
    o.tainted = on;
    save(s, a, &acc, &st)?;
    println!("Resource instance {addr} has been {}.", if on { "marked as tainted" } else { "successfully untainted" });
    Ok(0)
}

fn unlock(s: &Session, a: &Args) -> Result<i32, Diags> {
    let [id] = &a.pos[..] else {
        return Err(Diag::error("Invalid number of arguments", "Expected a single argument: LOCK_ID").into());
    };
    let failed = |e: String| -> Diags { Diag::error("Failed to unlock state", format!("Failed to unlock state: {e}")).into() };
    let root = any_config(s)?;
    let (vars, _) = s.vars(&root, a)?;
    let b = s.backend(Some(&root), &vars)?;
    let crate::backend::Backend::Remote(r) = &b else {
        return Err(match a.on("force", false) {
            false => Diag::error("Failed to unlock local state", "Local state cannot be unlocked by another process").into(),
            true => failed("LocalState not locked".into()),
        });
    };
    if !a.on("force", false) {
        let yes = s.ask_in("Do you really want to force-unlock?", "Terraform will remove the lock on the remote state.\nThis will allow local Terraform commands to modify this state, even though it\nmay still be in use. Only 'yes' will be accepted to confirm.", false);
        if yes.as_deref() != Some("yes") {
            return Err(Diag::error("Unlock cancelled", "User did not confirm to proceed with the forced unlock").into());
        }
    }
    r.unlock(&s.workspace(), id).map_err(failed)?;
    println!("{}", crate::render::color("[reset][bold][green]Terraform state has been successfully unlocked![reset][green]\n\nThe state has been unlocked, and Terraform commands should now be able to\nobtain a new lock on the remote state.", s.color));
    Ok(0)
}

// ---- workspace ----

const ENV_DEPRECATED: &str = "Warning: the \"terraform env\" family of commands is deprecated.";
const ENV_ADVICE: &str = "\"Workspace\" is now the preferred term for what earlier Terraform versions\ncalled \"environment\", to reduce ambiguity caused by the latter term colliding\nwith other concepts.\n\nThe \"terraform workspace\" commands should be used instead. \"terraform env\"\nwill be removed in a future Terraform version.\n";
const NO_WORKSPACES: &str = "Terraform cannot find any existing workspaces.";
const NO_SUCH_WORKSPACE: &str = "You can create this workspace with the \"new\" subcommand \nor include the \"-or-create\" flag with the \"select\" subcommand.";

fn workspace(s: &Session, a: &Args, env: bool) -> Result<i32, Diags> {
    let sub = a.pos.first().map_or("", |x| &**x);
    // The old name has no `show`.
    if !["delete", "list", "new", "select"].contains(&sub) && !(sub == "show" && !env) {
        if env {
            match a.on("no-color", false) {
                true => println!("{ENV_DEPRECATED}\n\n{ENV_ADVICE}"),
                false => println!("\x1b[33m{ENV_DEPRECATED}\n\n{ENV_ADVICE}\x1b[0m\x1b[0m"),
            }
        }
        print!("{}", crate::cli::help(if env { "env" } else { "workspace" }, None));
        return Ok(1);
    }
    let notes: Diags = env.then(|| Diag::warning(ENV_ADVICE, ENV_DEPRECATED)).into_iter().collect();
    let json = sub == "list" && a.on("json", false);
    let mut warned = notes.clone();
    let run = |warned: &mut Diags| workspaces(s, a, sub, json, warned);
    match run(&mut warned) {
        Err(d) if json => {
            warned.extend(d);
            println!("{}", listing(Vec::new(), &warned));
            Ok(1)
        }
        Err(d) => {
            warned.extend(d);
            s.show(warned);
            // Only `new` follows a misuse with how it is used.
            if sub == "new" && (a.pos.len() != 2 || !url_safe(&a.pos[1])) {
                print!("{}", crate::cli::help("workspace", Some(sub)));
            }
            Ok(1)
        }
        r => r,
    }
}

/// Whether a name survives being put into a URL path unchanged.
fn url_safe(n: &str) -> bool {
    !n.is_empty() && n.chars().all(|c| c.is_ascii_alphanumeric() || "-_.~$&+=:@".contains(c))
}

/// What `workspace list -json` prints.
fn listing(workspaces: Vec<Json>, problems: &[Diag]) -> String {
    let problems = problems.iter().map(crate::jsonout::diag).collect();
    fields([("format_version", Json::str("1.0")), ("workspaces", Json::Arr(workspaces)), ("diagnostics", Json::Arr(problems))]).pretty(2)
}

fn workspaces(s: &Session, a: &Args, sub: &str, json: bool, warned: &mut Diags) -> Result<i32, Diags> {
    let plain = |t: String| -> Diags { Diag::error(t, "").into() };
    let rest = &a.pos[1..];
    let mut wrong = Diags::new();
    let one = || Diag::error("Expected a single argument: NAME.", "");
    let invalid = |n: &str| Diag::error(format!("\nThe workspace name {} is not allowed. The name must contain only URL safe\ncharacters, contain no path separators, and not be an empty string.\n", go_quote(n)), "");
    match (sub, rest) {
        ("new", [n]) if !url_safe(n) => wrong.push(invalid(n)),
        ("new", [_]) => {}
        ("new", _) | ("select" | "delete", []) => wrong.push(one()),
        ("select", [n, more @ ..]) => {
            if !url_safe(n) {
                wrong.push(invalid(n));
            }
            if !more.is_empty() {
                wrong.push(one());
            }
        }
        ("delete", [n, more @ ..]) => {
            if n.is_empty() {
                wrong.push(Diag::error("Expected a workspace name as an argument, instead got an empty string: \"\"\n", ""));
            }
            if !more.is_empty() {
                wrong.push(one());
            }
        }
        ("list", [_, ..]) => wrong.push(Diag::error("Too many command line arguments. Did you mean to use -chdir?", "")),
        _ => {}
    }
    if !wrong.is_empty() {
        return Err(wrong);
    }
    let io = |e: String| -> Diags { Diag::error(e, "").into() };
    let name = rest.first().cloned().unwrap_or_default();
    let current = s.workspace();
    let overridden = std::env::var("TF_WORKSPACE").is_ok_and(|v| !v.is_empty());
    let say = |t: String| println!("{}", crate::render::color(&t, s.color));
    let show = |d: &mut Diags| {
        s.show(std::mem::take(d));
    };
    if sub == "show" {
        show(warned);
        println!("{current}");
        return Ok(0);
    }
    if sub == "new" && overridden && current != name {
        return Err(plain("\nThe workspace is currently overridden using the TF_WORKSPACE environment\nvariable. You cannot create a new workspace when using this setting.\n\nTo create a new workspace, either unset this environment variable or update it\nto match the workspace name you are trying to create, and then run this command\nagain.\n".into()));
    }
    if sub == "select" && overridden {
        return Err(plain("\nThe selected workspace is currently overridden using the TF_WORKSPACE\nenvironment variable.\n\nTo select a new workspace, either update this environment variable or unset\nit and then run this command again.\n".into()));
    }
    let cfg = any_config(s)?;
    let (vars, _) = s.vars(&cfg, a)?;
    let b = s.backend(Some(&cfg), &vars)?;
    let Some(all) = b.workspaces().map_err(io)? else {
        return Err(plain(if sub == "new" { "Failed to get configured named states: workspaces not supported".into() } else { "workspaces not supported".into() }));
    };
    let missing = || format!("Workspace {} doesn't exist.\n\n{NO_SUCH_WORKSPACE}", go_quote(&name));
    let made = |warned: &mut Diags| -> Result<(), Diags> {
        b.create(&name).map_err(io)?;
        s.select(&name).map_err(|e| plain(format!("Error selecting new workspace: {e}")))?;
        show(warned);
        Ok(())
    };
    let created = || say(format!("[reset][green][bold]Created and switched to workspace {}![reset][green]\n\nYou're now on a new, empty workspace. Workspaces isolate their state,\nso if you run \"terraform plan\" Terraform will not see any existing state\nfor this configuration.", go_quote(&name)));
    match sub {
        "list" => {
            if overridden {
                warned.push(Diag::warning("\n\nThe active workspace is being overridden using the TF_WORKSPACE environment\nvariable.\n", ""));
            }
            if json {
                let list = all.iter().map(|w| {
                    let mut o = vec![("name".to_string(), Json::str(w))];
                    if *w == current {
                        o.push(("is_current".to_string(), Json::Bool(true)));
                    }
                    Json::Obj(o)
                }).collect();
                println!("{}", listing(list, warned));
                return Ok(0);
            }
            show(warned);
            if all.is_empty() {
                let how = if current == "default" { "by running \"terraform init\", by using the \"terraform workspace new\" subcommand or by including" } else { "by using the \"terraform workspace new\" subcommand or including" };
                s.show(vec![Diag::warning(NO_WORKSPACES, format!("The {} workspace is selected in your working directory. You can create this workspace {how} the \"-or-create\" flag with the \"terraform workspace select\" subcommand.", go_quote(&current)))]);
                return Ok(0);
            }
            for w in &all {
                println!("{} {w}", if *w == current { "*" } else { " " });
            }
            println!();
        }
        "new" => {
            if all.contains(&name) {
                return Err(plain(format!("Workspace {} already exists", go_quote(&name))));
            }
            let Some(p) = a.get("state") else {
                made(warned)?;
                created();
                return Ok(0);
            };
            made(warned)?;
            let fill = || -> Result<(), Diags> {
                let acc = Access::open(s.backend(Some(&cfg), &vars)?, &name, None, None, Locking { on: a.on("lock", true), wait: wait(a)?, op: "workspace-new" })?;
                if let Err(e) = std::fs::File::open(p) {
                    return Err(plain(format!("open {p}: {}", crate::registry::plain(&e))));
                }
                let st = crate::state::read_file(Path::new(p)).map_err(io)?.unwrap_or_default();
                acc.replace(&st).map_err(io)
            };
            if let Err(d) = fill() {
                // Each thing wrong with the file is reported by itself.
                for d in d {
                    let listed = d.summary.split_once(" problems:\n\n- ").map(|(_, l)| l.split("\n- ").filter_map(|p| p.split_once(": ")).map(|(k, v)| Diag::error(k, v)).collect());
                    s.show(listed.unwrap_or_else(|| vec![d]));
                }
                say(format!("[reset][yellow][bold]Created and switched to workspace {q}, but failed to initialize the state.[reset][yellow]\n\nYou're now on a new, empty workspace. However, errors prevented Terraform from initializing the new workspace's state\nusing the provided '-state' flag. You will need to address these errors before the workspace's state can be properly\ninitialized. Once they're addressed, you can use \"terraform workspace delete {name}\" to delete the newly created\nworkspace and then reattempt this operation.", q = go_quote(&name)));
                return Ok(1);
            }
            created();
        }
        "select" => {
            if name == current {
                show(warned);
                return Ok(0);
            }
            if !all.contains(&name) {
                if !a.on("or-create", false) {
                    return Err(plain(format!("\n{}", missing())));
                }
                made(warned)?;
                created();
                return Ok(0);
            }
            s.select(&name).map_err(io)?;
            show(warned);
            say(format!("[reset][green]Switched to workspace {}.", go_quote(&name)));
        }
        _ => {
            if !all.contains(&name) {
                return Err(plain(missing()));
            }
            if name == current {
                return Err(plain(format!("Workspace {} is your active workspace.\n\nYou cannot delete the currently active workspace. Please switch\nto another workspace and try again.", go_quote(&name))));
            }
            if name == "default" {
                return Err(plain("Cannot delete the default workspace".into()));
            }
            let force = a.on("force", false);
            let acc = Access::open(s.backend(Some(&cfg), &vars)?, &name, None, None, Locking { on: a.on("lock", true), wait: wait(a)?, op: "state-replace-provider" })?;
            let st = acc.state();
            let mut held = String::new();
            for (at, i) in st.resources.iter().filter(|(at, _)| !at.res.data) {
                if i.current.is_some() {
                    held += &format!("\n  - {at}");
                }
                i.deposed.keys().for_each(|k| held += &format!("\n  - {at} (deposed object {k})"));
            }
            drop(acc);
            if !held.is_empty() && !force {
                return Err(Diag::error("Workspace is not empty", format!("Workspace {} is currently tracking the following resource instances:{held}\n\nDeleting this workspace would cause Terraform to lose track of any associated remote objects, which would then require you to delete them manually outside of Terraform. You should destroy these objects with Terraform before deleting the workspace.\n\nIf you want to delete this workspace anyway, and have Terraform forget about these managed objects, use the -force option to disable this safety check.", go_quote(&name))).into());
            }
            match &b {
                crate::backend::Backend::Remote(r) if r.cloud().is_some() => r.cloud().map_or(Ok(()), |c| c.delete_workspace(&name, force)),
                _ => b.delete(&name),
            }.map_err(io)?;
            if !held.is_empty() {
                warned.push(Diag::warning(format!("Workspace {} was non-empty", go_quote(&name)), "The resources managed by the deleted workspace may still exist, but are no longer manageable by Terraform since the state has been deleted."));
            }
            show(warned);
            say(format!("[reset][green]Deleted workspace {}!", go_quote(&name)));
        }
    }
    Ok(0)
}

// ---- console, graph, providers, import ----

/// Makes resource values from the state available to expressions.
pub fn load_values(core: &Core) {
    let st = lock(&core.state).clone();
    for (m, md) in core.cfg.modules.iter().enumerate() {
        for (p, _) in core.instances(m).iter().flat_map(|i| i.iter()) {
            for k in md.resources.keys() {
                lock(&core.values).entry((p.clone(), k.clone())).or_default();
            }
        }
    }
    for (a, i) in &st.resources {
        let Some(o) = &i.current else { continue };
        let Some(p) = crate::graph::ProvRef::from_state(&core.cfg, &i.provider) else { continue };
        core.enter(Phase::Validate);
        let got = core.provider(&p).and_then(|p| Ok((core.schema(&p, &a.res, None)?, p)));
        core.enter(Phase::Plan);
        if let Ok(v) = got.and_then(|(s, p)| load(core, &p, &s, &a.to_string(), a, o)) {
            core.set_value(a, v);
        }
    }
}

/// A type laid out the way the console prints it.
fn type_string(ty: &Type, depth: usize) -> String {
    let pad = |n: usize| "    ".repeat(n);
    let lines = |parts: Vec<String>| parts.iter().map(|p| format!("{}{p},\n", pad(depth + 1))).collect::<String>();
    let many = |kind: &str, elem: &Type| match elem {
        Type::Object(_) | Type::Tuple(_) => format!("{kind}(\n{}{},\n{})", pad(depth + 1), type_string(elem, depth + 1), pad(depth)),
        _ => format!("{kind}({})", type_string(elem, depth)),
    };
    match ty {
        Type::Object(o) if o.attrs.is_empty() => "object({})".into(),
        Type::Object(o) => format!("object({{\n{}{}}})", lines(o.attrs.iter().map(|(n, t)| format!("{n}: {}", type_string(t, depth + 1))).collect()), pad(depth)),
        Type::Tuple(t) if t.is_empty() => "tuple([])".into(),
        Type::Tuple(t) => format!("tuple([\n{}{}])", lines(t.iter().map(|t| type_string(t, depth + 1)).collect()), pad(depth)),
        Type::List(e) => many("list", e),
        Type::Set(e) => many("set", e),
        Type::Map(e) => many("map", e),
        Type::Dyn => "dynamic".into(),
        Type::Bool => "bool".into(),
        Type::Num => "number".into(),
        Type::Str => "string".into(),
    }
}

fn console_cmd(s: &Session, a: &Args) -> Result<i32, Diags> {
    if !a.pos.is_empty() {
        return Err(Diag::error("Too many command line arguments", "The console command does not expect any positional arguments. Did you mean to use -chdir?").into());
    }
    let cfg = any_config(s)?;
    let place = match a.get("scope").filter(|p| !p.is_empty()) {
        None => Vec::new(),
        Some(p) => {
            let t = Target::read(p, "<module scope address>")?;
            if t.res.is_some() {
                return Err(Diag::error("Invalid module instance address", "The scope must be the address of a module instance.").into());
            }
            t.module
        }
    };
    let st = open(s, a, None)?.state();
    crate::cli::stored_variables(s, a, &cfg)?;
    let core = reading_core(s, a, cfg, st)?;
    let found = core.module_of(&place).filter(|m| core.instances(*m).is_ok_and(|i| i.iter().any(|i| i.0 == place)));
    let Some(within) = found else {
        let m = crate::state::mod_str(&place);
        return Err(Diag::error("Evaluation of a nonexistent module instance", format!("The module instance {m} is not declared in the configuration.")).into());
    };
    load_values(&core);
    s.show(drain(&core));
    let tty = std::io::stdin().is_terminal();
    let (path, rep) = (place, Rep::default());
    let mut code = 0;
    let mut buf = String::new();
    let mut last = String::new();
    let mut left = false;
    loop {
        if tty {
            print!("{}", if buf.is_empty() { "> " } else { ": " });
            let _ = std::io::Write::flush(&mut std::io::stdout());
        }
        let Some(l) = crate::session::read_line() else { break };
        if buf.is_empty() && l.trim().is_empty() {
            continue;
        }
        if buf.is_empty() && l.trim() == "exit" {
            left = true;
            break;
        }
        buf += if tty { &l } else { l.trim() };
        buf.push('\n');
        // Keep reading while brackets are open.
        let open = buf.chars().fold(0i64, |n, c| n + "([{".contains(c) as i64 - ")]}".contains(c) as i64);
        // Piped input is taken one line at a time.
        if tty && open > 0 {
            continue;
        }
        let text = std::mem::take(&mut buf);
        let id = crate::hcl::add_source("<console-input>", text.trim_end());
        if let Some(src) = crate::hcl::source(id) {
            src.hidden.store(true, Ordering::Relaxed);
        }
        core.enter(Phase::Apply);
        let v = match crate::hcl::parse_expr(id) {
            Ok(e) => {
                // Every reference has to lead somewhere, also one that `try`
                // or `can` would never complain about.
                let scope = core.scope(within, &path, &rep);
                let mut wrong: Option<crate::hcl::SynErr> = None;
                e.refs(&mut |root, steps, r| {
                    if wrong.is_none() {
                        wrong = crate::eval::Scope::resolve(&scope, root, steps, r).err().filter(|d| d.summary.starts_with("Reference to undeclared"));
                    }
                });
                // `type` only exists here, and only around a whole input.
                let shape = match &e.k {
                    crate::hcl::Ek::Call { name, args, .. } if &**name == "type" && args.len() == 1 => Some(&args[0]),
                    _ => None,
                };
                // The time of a plan does not exist outside of one.
                shape.unwrap_or(&e).visit(&mut |x| {
                    if let crate::hcl::Ek::Call { name, .. } = &x.k {
                        if wrong.is_none() && &**name == "type" {
                            wrong = Some(crate::hcl::SynErr { summary: "Invalid use of type function".into(), detail: "The console-only \"type\" function cannot be used as part of an expression.".into(), range: x.r });
                        }
                        if wrong.is_none() && &**name == "plantimestamp" {
                            wrong = Some(crate::hcl::SynErr { summary: "Call to unknown function".into(), detail: "There is no function named \"plantimestamp\".".into(), range: x.r });
                        }
                    }
                });
                match wrong {
                    Some(d) => {
                        core.report(d.into());
                        Err(())
                    }
                    None => match shape {
                        Some(of) => core.eval(of, &scope).map(|v| (v.clone(), Some(type_string(&v.ty, 0)))),
                        None => core.eval(&e, &scope).map(|v| (v, None)),
                    },
                }
            }
            Err(e) => {
                core.report(e.into());
                Err(())
            }
        };
        let shown = v.map(|(v, ty)| ty.unwrap_or_else(|| if v.marks & SENSITIVE != 0 { "(sensitive value)".to_string() } else { console(&v, 0) }));
        match shown {
            // Only the last result of piped input is shown.
            Ok(v) if !tty => last = v,
            Ok(v) => println!("{v}"),
            Err(()) => {
                s.show(drain(&core));
                if !tty {
                    code = 1;
                    break;
                }
            }
        }
    }
    if !tty && !left && code == 0 && !last.is_empty() {
        println!("{last}");
    }
    Ok(code)
}

fn graph(s: &Session, a: &Args) -> Result<i32, Diags> {
    use crate::dot;
    let format = a.get("format").unwrap_or("dot");
    let draw = a.on("draw-cycles", false);
    if let Some(d) = a.get("module-depth").filter(|d| d.parse::<i64>().is_err()) {
        return Err(Diag::error("Failed to parse command-line flags", format!("invalid value {} for flag -module-depth: parse error", go_quote(d))).into());
    }
    if !a.pos.is_empty() {
        return Err(Diag::error("Too many command line arguments", "Expected no positional arguments. Did you mean to use -chdir?").into());
    }
    if let Some(p) = a.get("plan").filter(|p| !p.is_empty()) {
        crate::planfile::preload(Path::new(p));
    }
    let cfg = s.config()?;
    let (vars, _) = s.vars(&cfg, a)?;
    s.plugins(&cfg, &State::default())?;
    let unknown = || Diags::from(Diag::bare(format!("Unsupported graph format: {format}")));
    let show = |g: dot::Detailed| {
        match format {
            "mermaid" => print!("{}", g.mermaid(draw)),
            "" | "dot" => println!("{}", g.dot(draw, a.on("verbose", false))),
            _ => return Err(unknown()),
        }
        Ok(0)
    };
    if !draw {
        crate::graph::Graph::build(&cfg)?;
    }
    if let Some(p) = a.get("plan") {
        let kind = dot::kind_of(a.get("type").filter(|t| !t.is_empty()).unwrap_or("apply"))?;
        if let Err(e) = std::fs::metadata(p) {
            return Err(Diag::bare(format!("GetFileAttributesEx {p}: {}", crate::registry::plain(&e))).into());
        }
        let bad = |e| Diag::error("Failed to read the saved plan", e);
        let plan = crate::planfile::open(Path::new(p)).map_err(bad)?.ok_or_else(|| Diag::error(format!("Failed to load {} as a plan file", go_quote(p)), "The file is not a saved plan."))?;
        let plugins = s.plugins(&cfg, &plan.prior)?;
        let mut core = Core::new(cfg, plan.opts.clone(), plugins, plan.prior.clone())?;
        plan.restore(&mut core).map_err(|e| {
            let mut d = drain(&core);
            d.push(bad(e));
            d
        })?;
        let kind = if kind == dot::Kind::Apply && core.opts.destroy { dot::Kind::ApplyDestroy } else { kind };
        return show(dot::build(&core.cfg, &plan.state, kind, &lock(&core.changes)));
    }
    let state = s.backend(Some(&cfg), &vars).and_then(|b| Ok(Access::open(b, &s.workspace(), None, None, Locking { on: false, wait: Default::default(), op: "" })?.state()))?;
    if let Some(t) = a.get("type").filter(|t| !t.is_empty()) {
        return show(dot::build(&cfg, &state, dot::kind_of(t)?, &Default::default()));
    }
    let g = crate::graph::Graph::build(&cfg)?;
    // Resources that only the state still has are part of the picture, too.
    let mut res: Vec<(String, ResKey)> = g.res.iter().map(|(m, k)| (cfg.modules[*m].path_str(), k.clone())).collect();
    let mut gone: BTreeMap<String, (usize, Vec<String>)> = BTreeMap::new();
    for (a, i) in &state.resources {
        let p = a.module.iter().map(|m| format!("module.{}", m.0)).collect::<Vec<_>>().join(".");
        if i.current.is_none() || g.res.iter().any(|(m, k)| *k == a.res && cfg.modules[*m].path_str() == p) {
            continue;
        }
        let e = gone.entry(a.config_str()).or_insert_with(|| {
            res.push((p, a.res.clone()));
            (res.len() - 1, Vec::new())
        });
        e.1.extend(i.current.iter().flat_map(|o| o.deps.iter().cloned()));
    }
    let mut order: Vec<usize> = (0..res.len()).collect();
    order.sort_by_key(|i| (res[*i].0.clone(), !res[*i].1.data, res[*i].1.clone()));
    let path = |i: usize| res[i].0.clone();
    let id = |i: usize| if res[i].0.is_empty() { res[i].1.to_string() } else { format!("{}.{}", res[i].0, res[i].1) };
    let name = |i: usize| go_quote(&id(i));
    let mut edges = Vec::new();
    for &i in &order {
        for &j in &order {
            let linked = match (g.direct.get(i), g.direct.get(j)) {
                // Leave out edges already implied by a longer path.
                (Some(d), Some(_)) => d.contains(&j) && !d.iter().any(|k| *k != j && g.all[*k].contains(&j)),
                // What is gone is destroyed after everything that used it.
                (None, None) => gone.get(&id(j)).is_some_and(|(_, d)| i != j && d.contains(&id(i))),
                _ => false,
            };
            if linked {
                edges.push((i, j));
            }
        }
    }
    if format == "mermaid" {
        println!("flowchart LR");
        if order.is_empty() {
            println!("  %% This configuration does not contain any resources.\n  %% For a more detailed graph, try: terraform graph -type=plan");
        }
        let mut current = String::new();
        for &i in &order {
            let p = path(i);
            if p != current {
                if !current.is_empty() {
                    println!("  end");
                }
                println!("  subgraph {p}");
                current = p;
            }
            println!("{}{}[{}]", if current.is_empty() { "  " } else { "    " }, id(i), dot::label(&res[i].1.to_string()));
        }
        if !current.is_empty() {
            println!("  end");
        }
        for (i, j) in edges {
            println!("  {} --> {}", id(i), id(j));
        }
        return Ok(0);
    }
    if !matches!(format, "" | "dot") {
        return Err(unknown());
    }
    println!("digraph G {{\n  rankdir = \"RL\";\n  node [shape = rect, fontname = \"sans-serif\"];");
    if order.is_empty() {
        println!("  /* This configuration does not contain any resources.         */\n  /* For a more detailed graph, try: terraform graph -type=plan */");
    }
    let mut current = String::new();
    for &i in &order {
        let p = path(i);
        if p != current {
            if !current.is_empty() {
                println!("  }}");
            }
            println!("  subgraph \"cluster_{p}\" {{\n    label = {}\n    fontname = \"sans-serif\"", go_quote(&p));
            current = p;
        }
        println!("{}{} [label={}];", if current.is_empty() { "  " } else { "    " }, name(i), go_quote(&res[i].1.to_string()));
    }
    if !current.is_empty() {
        println!("  }}");
    }
    for (i, j) in edges {
        println!("  {} -> {};", name(i), name(j));
    }
    println!("}}\n");
    Ok(0)
}

fn providers(s: &Session, a: &Args) -> Result<i32, Diags> {
    match a.pos.first().map(|p| &**p) {
        None => {}
        Some("schema") if a.on("json", false) => return crate::introspect::provider_schemas(s),
        Some("schema") => return Err(Diag::error("The -json flag is required", "The `terraform providers schema` command requires the `-json` flag.").into()),
        Some("lock") => return crate::introspect::lock(s, a),
        Some("mirror") => return crate::introspect::mirror(s, a),
        Some(x) => return Err(Diag::error("Too many command line arguments", if x.is_empty() { "" } else { "Did you mean to use -chdir?" }).into()),
    }
    let cfg = s.config()?;
    let st = open(s, a, None).map_err(refreshing)?.state();
    println!("\nProviders required by configuration:\n.");
    /// A line of the tree and what hangs below it.
    struct Branch(String, Vec<Branch>);
    fn requirements(m: &config::Module) -> Vec<Branch> {
        let one = Config { modules: vec![config::Module { parent: None, ..m.clone() }], warnings: Vec::new() };
        one.requirements().iter().map(|(p, c)| {
            let c = c.to_string();
            Branch(format!("provider[{p}]{}", if c.is_empty() { c } else { format!(" {c}") }), Vec::new())
        }).collect()
    }
    fn module(cfg: &Config, m: usize, tests: &[crate::suite::File]) -> Vec<Branch> {
        let md = &cfg.modules[m];
        let mut out = requirements(md);
        for f in tests {
            let name = f.name.strip_suffix(".tftest.hcl").unwrap_or(&f.name).replace('/', ".");
            // Only runs that test another module require anything of their own.
            let runs = f.runs.iter().filter_map(|r| {
                let at = r.module.as_ref().filter(|a| a.source.starts_with('.'))?;
                let other = config::load_root(Path::new(&at.source)).ok()?;
                Some(Branch(format!("run.{}", r.name), module(&other, 0, &[])))
            }).collect();
            out.push(Branch(format!("test.{name}"), runs));
        }
        out.extend(md.calls.iter().map(|(n, c)| Branch(format!("module.{n}"), module(cfg, c.child, &[]))));
        out
    }
    fn tree(all: &[Branch], prefix: &str) {
        for (i, Branch(line, below)) in all.iter().enumerate() {
            let last = i + 1 == all.len();
            println!("{prefix}{}── {line}", if last { "└" } else { "├" });
            tree(below, &format!("{prefix}{}", if last { "    " } else { "│   " }));
        }
    }
    let (tests, _) = crate::suite::load(a.get("test-directory").unwrap_or("tests"))?;
    tree(&module(&cfg, 0, &tests), "");
    println!();
    let used = crate::session::state_providers(&st);
    if !used.is_empty() {
        println!("Providers required by state:\n");
        used.iter().for_each(|p| println!("    provider[{p}]\n"));
    }
    Ok(0)
}

fn import(s: &Session, a: &Args) -> Result<i32, Diags> {
    let [addr, id] = &a.pos[..] else {
        s.show(vec![Diag::error("Wrong number of arguments", "The import command expects two arguments: ADDR and ID.")]);
        s.show(vec![Diag::bare(crate::cli::help("import", None).trim_end())]);
        return Ok(1);
    };
    let addr = match Target::read_instance(addr, "<import-address>") {
        Ok(a) => a,
        Err(e) => {
            s.show(e.into());
            println!("For information on valid syntax, see:\nhttps://developer.hashicorp.com/terraform/cli/state/resource-addressing");
            return Ok(1);
        }
    };
    if addr.res.data {
        return Err(Diag::error("A managed resource address is required. Importing into a data resource is not allowed.", "").into());
    }
    let cfg = match a.get("config") {
        Some(d) if !config::has_config(Path::new(d)) => return Err(Diag::error("No Terraform configuration files", format!("The directory {d} does not contain any Terraform configuration files (.tf or .tf.json). To specify a different configuration directory, use the -config=\"...\" command line option.")).into()),
        Some(d) => s.load_from(Path::new(d), false)?,
        None => s.config()?,
    };
    crate::cli::stored_variables(s, a, &cfg)?;
    let path: Vec<_> = addr.module.iter().map(|(n, _)| n.clone()).collect();
    let m = cfg.modules.iter().position(|m| m.path == path);
    if m.is_none() {
        return Err(Diag::error("Import to non-existent module", format!("{} is not defined in the configuration. Please add configuration for this module before importing into it.", crate::state::mod_str(&addr.module))).into());
    }
    let Some(m) = m.filter(|m| cfg.modules[*m].resources.contains_key(&addr.res)) else {
        let ResKey { ty, name, .. } = &addr.res;
        let place = if path.is_empty() { "the root module".to_string() } else { crate::state::mod_str(&addr.module) };
        return Err(Diag::bare(format!("{} resource address {} does not exist in the configuration.\n\nBefore importing this resource, please create its configuration in {place}. For example:\n\nresource {} {} {{\n  # (resource arguments)\n}}\n", crate::render::color("[reset][bold][red]Error:[reset][bold]", s.color), go_quote(&addr.to_string()), go_quote(ty), go_quote(name))).into());
    };
    let acc = open(s, a, Some("import"))?;
    let st = acc.state();
    let taken = st.resources.contains_key(&addr);
    let core = reading_core(s, a, cfg, st)?;
    load_values(&core);
    core.enter(Phase::Plan);
    let done = (|| -> Result<(), ()> {
        let pr = core.instance_provider(m, &addr, &Rep::of_key(&addr.key))?;
        let p = core.provider(&pr)?;
        let sc = core.schema(&p, &addr.res, None)?;
        let name = addr.to_string();
        let res = &core.cfg.modules[m].resources[&addr.res];
        let declared = core.instances(m)?.iter().any(|(path, _)| *path == addr.module) && core.expand_res(res, &core.scope(m, &addr.module, &Rep::default()))?.iter().any(|(key, _)| *key == addr.key);
        if !declared {
            core.report(Diag::error("Configuration for import target does not exist", format!("The configuration for the given import {addr} does not exist. All target instances must have an associated configuration to be imported.")));
            return Err(());
        }
        core.event(&name, &format!("Importing from ID {}...", go_quote(id)), &None);
        let got = p.import(&addr.res.ty, &sc, &crate::imports::By::Id(id.clone())).map_err(|d| { core.report_provider(d, &name, None); })?;
        core.event(&name, "Import prepared!", &None);
        println!("  Prepared {} for import", addr.res.ty);
        if taken {
            core.report(Diag::error("Resource already managed by Terraform", format!("Terraform is already managing a remote object for {addr}. To import to this address you must first remove the existing object from the state.")));
            return Err(());
        }
        let (v, private) = (got.state.ok_or(())?, got.private);
        core.event(&name, "Refreshing state...", &crate::core::id_of(&v));
        let r = p.read(&addr.res.ty, &sc, &v, &private, &core.meta(m, &p), got.identity.as_ref());
        if core.report_provider(r.diags, &name, None) {
            return Err(());
        }
        let identity = r.identity.or(got.identity);
        let Some(got) = r.state.filter(|g| !g.is_null()) else {
            core.report(Diag::error("Cannot import non-existent remote object", format!("While attempting to import an existing object to {}, the provider detected that no object exists with the given id. Only pre-existing objects can be imported; check that the id is correct and that it is associated with the provider's configured region or endpoint, or use \"terraform apply\" to create a new remote object for this resource.", go_quote(&name))));
            return Err(());
        };
        let i = core.graph.index[&(m, addr.res.clone())];
        let o = store(&sc.mark_sensitive(&got), &sc, if r.private.is_empty() { private } else { r.private }, crate::plan::dep_names(&core, i), false);
        let o = crate::state::Obj { identity: p.keep_id(&addr.res.ty, identity.as_ref()), ..o };
        lock(&core.state).resources.insert(addr.clone(), Inst { provider: pr.state_string(&core.cfg), current: Some(o), deposed: BTreeMap::new() });
        Ok(())
    })();
    if done.is_err() {
        s.show(drain(&core));
        return Ok(1);
    }
    save(s, a, &acc, &lock(&core.state).clone())?;
    println!("{}", crate::render::color("[reset][green]\nImport successful!\n\nThe resources that were imported are shown above. These resources are now in\nyour Terraform state and will henceforth be managed by Terraform.\n[reset]", s.color));
    s.show(drain(&core));
    Ok(0)
}
