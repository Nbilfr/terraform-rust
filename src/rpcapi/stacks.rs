//! The Stacks service.

use super::services::{diagnostics, int, text, Cache, Object, Services};
use super::{Send, Status};
use crate::registry::{self, Locks};
use crate::stack::config::{self, Node};
use crate::stack::validate::{self, Factories};
use crate::stack::source::{Final, Source};
use crate::version::Constraint;
use crate::render::{PStep, Path as VPath};
use crate::stack::apply::{self, Loaded};
use crate::stack::data::StackState;
use crate::stack::migrate;
use crate::stack::run::{self, Event, Mode};
use crate::value::{Type, Value, SENSITIVE};
use crate::wire::{field, Fields, Msg};
use std::collections::BTreeMap;
use std::sync::Arc;

pub struct StackConfig {
    pub root: Node,
    /// The bundle it was read from, which stays open as long as this does.
    pub bundle: i64,
}

impl Services {
    pub fn stacks(&self, method: &str, msg: &[u8], send: &mut Send) -> Result<(), Status> {
        let reply = match method {
            "OpenStackConfiguration" => self.open_config(msg)?,
            "CloseStackConfiguration" => self.close(int(msg, 1), |o| matches!(o, Object::Config(_)), "unknown handle")?,
            "ValidateStackConfiguration" => self.validate_config(msg)?,
            "FindStackConfigurationComponents" => {
                let cfg = self.config(int(msg, 1))?;
                Msg::new().msg(1, &meta(&cfg.root, &[]).0)
            }
            "OpenState" => self.open_state(msg)?,
            "CloseState" => self.close(int(msg, 1), |o| matches!(o, Object::State(_)), "unknown handle")?,
            "OpenPlan" => self.open_plan(msg)?,
            "ClosePlan" => self.close(int(msg, 1), |o| matches!(o, Object::Plan(_)), "unknown handle")?,
            "OpenStackInspector" => self.open_inspector(msg)?,
            "InspectExpressionResult" => self.inspect(msg)?,
            "OpenTerraformState" => self.open_terraform_state(msg)?,
            "CloseTerraformState" => self.close(int(msg, 1), |o| matches!(o, Object::TerraformState(_)), "unknown handle")?,
            "ListResourceIdentities" => self.identities(msg)?,
            "MigrateTerraformState" => return self.migrate(msg, send),
            "PlanStackChanges" => return self.plan(msg, send),
            "ApplyStackChanges" => return self.apply(msg, send),
            _ => return Err(Status { code: 12, message: format!("unknown method {method} for service terraform1.stacks.Stacks") }),
        };
        send(reply);
        Ok(())
    }

    fn open_state(&self, data: &[u8]) -> Result<Msg, Status> {
        let mut state = StackState::default();
        for item in frames(data) {
            let Some(raw) = field(item, 1) else { continue };
            let key = text(raw.bytes(), 1);
            let value = field(raw.bytes(), 2).map_or(&[][..], |f| f.bytes());
            state.add(&key, value).map_err(Status::invalid)?;
        }
        Ok(Msg::new().int(1, self.keep(Object::State(Arc::new(state)))))
    }

    fn open_plan(&self, data: &[u8]) -> Result<Msg, Status> {
        let mut plan = Loaded::default();
        for item in frames(data) {
            plan.add(field(item, 1).map_or(&[][..], |f| f.bytes())).map_err(|e| Status::invalid(format!("invalid raw plan element: {e}")))?;
        }
        let plan = plan.finish().map_err(|e| Status::invalid(format!("invalid raw plan: {e}")))?;
        Ok(Msg::new().int(1, self.keep(Object::Plan(Arc::new(plan)))))
    }

    fn apply(&self, msg: &[u8], send: &mut Send) -> Result<(), Status> {
        let records: Vec<&[u8]> = Fields(msg).filter(|(n, _)| *n == 4).map(|(_, f)| f.bytes()).collect();
        let plan = match int(msg, 8) {
            0 => {
                let mut plan = Loaded::default();
                let bad = |e: String| Status::invalid(format!("invalid planned_changes: {e}"));
                for (i, r) in records.iter().enumerate() {
                    plan.add(r).map_err(|e| bad(format!("raw item {i}: {e}")))?;
                }
                Arc::new(plan.finish().map_err(bad)?)
            }
            _ if !records.is_empty() => return Err(Status::invalid("must not set both plan_handle and planned_changes")),
            h => {
                let Some(Object::Plan(p)) = self.object(h) else { return Err(Status::invalid("the given plan handle is invalid")) };
                // A plan is good for one apply.
                self.close(h, |o| matches!(o, Object::Plan(_)), "unknown handle").map_err(|_| Status::internal("failed to close the plan handle"))?;
                p
            }
        };
        let cfg = self.config(int(msg, 1))?;
        let locks = match int(msg, 5) {
            0 => Default::default(),
            h => self.locks(h).map_err(|_| Status::invalid("the given dependency locks handle is invalid"))?,
        };
        let cache = match int(msg, 6) {
            0 => None,
            h => Some(self.cache(h).ok_or_else(|| Status::invalid("the given provider cache handle is invalid"))?),
        };
        let factories = factories(&locks, cache.as_deref()).map_err(|e| Status::invalid(format!("provider dependencies are inconsistent: {e}")))?;
        let inputs = input_values(msg, 7)?;
        let bundle = self.bundle(cfg.bundle)?;
        let send = std::cell::RefCell::new(send);
        let emit = |e: Event| {
            let event = match e {
                Event::Applied(m) => Msg::new().msg(1, &m),
                Event::Progress(m) => Msg::new().msg(3, &m),
                Event::Diag(d) => diagnostics(Msg::new(), 2, &[d]),
                Event::Planned(_) => return,
            };
            (send.borrow_mut())(event);
        };
        let state = StackState::default();
        let _running = self.long();
        apply::apply(run::Request { root: &cfg.root, bundle: &bundle, locks: &locks, factories: &factories, state: &state, inputs: &inputs, mode: Mode::Normal }, &plan, &emit);
        Ok(())
    }

    fn plan(&self, msg: &[u8], send: &mut Send) -> Result<(), Status> {
        let cfg = self.config(int(msg, 2))?;
        let locks = match int(msg, 4) {
            0 => Default::default(),
            h => self.locks(h).map_err(|_| Status::invalid("the given dependency locks handle is invalid"))?,
        };
        let cache = match int(msg, 5) {
            0 => None,
            h => Some(self.cache(h).ok_or_else(|| Status::invalid("the given provider cache handle is invalid"))?),
        };
        let legacy: Vec<&[u8]> = Fields(msg).filter(|(n, _)| *n == 3).map(|(_, f)| f.bytes()).collect();
        let state = match int(msg, 7) {
            0 => {
                let mut state = StackState::default();
                for e in &legacy {
                    let value = field(e, 2).map_or(&[][..], |f| f.bytes());
                    state.add(&text(e, 1), value).map_err(|e| Status::invalid(format!("can't load previous state: {e}")))?;
                }
                Arc::new(state)
            }
            _ if !legacy.is_empty() => return Err(Status::invalid("must not set both previous_state_handle and previous_state")),
            h => match self.object(h) {
                Some(Object::State(s)) => s,
                _ => return Err(Status::invalid("the given previous state handle is invalid")),
            },
        };
        let inputs = input_values(msg, 6)?;
        let factories = factories(&locks, cache.as_deref()).map_err(|e| Status::invalid(format!("provider dependencies are inconsistent: {e}")))?;
        let mode = match int(msg, 1) {
            0 => Mode::Normal,
            1 => Mode::RefreshOnly,
            2 => Mode::Destroy,
            n => return Err(Status::invalid(format!("unsupported planning mode {n}"))),
        };
        let bundle = self.bundle(cfg.bundle)?;
        let send = std::cell::RefCell::new(send);
        let emit = |e: Event| {
            let event = match e {
                Event::Planned(m) => Msg::new().msg(1, &m),
                Event::Progress(m) => Msg::new().msg(10, &m),
                Event::Diag(d) => diagnostics(Msg::new(), 2, &[d]),
                Event::Applied(_) => return,
            };
            (send.borrow_mut())(event);
        };
        let _running = self.long();
        run::plan(run::Request { root: &cfg.root, bundle: &bundle, locks: &locks, factories: &factories, state: &state, inputs: &inputs, mode }, &emit);
        Ok(())
    }

    fn open_terraform_state(&self, msg: &[u8]) -> Result<Msg, Status> {
        let (state, diags) = match (field(msg, 1), field(msg, 2)) {
            (_, Some(raw)) => {
                let state = crate::backend::parse(Some(raw.bytes().to_vec())).and_then(|s| s.ok_or_else(|| "no state".into()));
                (Some(state.map_err(|e| Status::invalid(format!("invalid raw state data: {e}")))?), Vec::new())
            }
            (Some(path), None) => migrate::load(path.str()),
            (None, None) => return Err(Status::invalid("invalid state source")),
        };
        Ok(diagnostics(Msg::new().int(1, self.keep(Object::TerraformState(state.map(Arc::new)))), 2, &diags))
    }

    /// Stack states do not record identities, so there are none to list, but
    /// everything that would be needed for it is still checked.
    fn identities(&self, msg: &[u8]) -> Result<Msg, Status> {
        let Some(Object::State(_)) = self.object(int(msg, 1)) else { return Err(Status::invalid("the given stack state handle is invalid")) };
        let locks = match int(msg, 2) {
            0 => Default::default(),
            h => self.locks(h).map_err(|_| Status::invalid("the given dependency locks handle is invalid"))?,
        };
        let cache = match int(msg, 3) {
            0 => None,
            h => Some(self.cache(h).ok_or_else(|| Status::invalid("the given provider cache handle is invalid"))?),
        };
        let factories = factories(&locks, cache.as_deref()).map_err(|e| Status::invalid(format!("provider dependencies are inconsistent: {e}")))?;
        for (a, exe) in &factories.plugins {
            let p = crate::provider::Provider::start(a, Some(exe), &Default::default())
                .map_err(|d| Status::invalid(format!("provider {a} failed to initialize: {}", d.first().map_or("", |d| &d.detail))))?;
            p.stop();
        }
        Ok(Msg::new())
    }

    fn migrate(&self, msg: &[u8], send: &mut Send) -> Result<(), Status> {
        let Some(Object::TerraformState(Some(state))) = self.object(int(msg, 1)) else { return Err(Status::invalid("the given state handle is invalid")) };
        let cfg = match self.object(int(msg, 2)) {
            Some(Object::Config(c)) => c,
            _ => return Err(Status::invalid("the given config handle is invalid")),
        };
        let locks = self.locks(int(msg, 3)).map_err(|_| Status::invalid("the given dependency locks handle is invalid"))?;
        let cache = self.cache(int(msg, 4)).ok_or_else(|| Status::invalid("the given provider cache handle is invalid"))?;
        let factories = factories(&locks, Some(&cache)).map_err(|e| Status::invalid(format!("provider dependencies are inconsistent: {e}")))?;
        let mapping = field(msg, 5).ok_or_else(|| Status::invalid("missing migration mapping"))?;
        let map = |n: u32| -> BTreeMap<String, String> { Fields(mapping.bytes()).filter(|(f, _)| *f == n).map(|(_, e)| (text(e.bytes(), 1), text(e.bytes(), 2))).collect() };
        let (resources, modules) = (map(1), map(2));
        let bundle = self.bundle(cfg.bundle)?;
        let send = std::cell::RefCell::new(send);
        let emit = |e: Event| {
            let event = match e {
                Event::Diag(d) => diagnostics(Msg::new(), 1, &[d]),
                Event::Applied(m) => Msg::new().msg(2, &m),
                Event::Planned(_) | Event::Progress(_) => return,
            };
            (send.borrow_mut())(event);
        };
        migrate::migrate(migrate::Request { root: &cfg.root, bundle: &bundle, locks: &locks, factories: &factories, state: &state, resources: &resources, modules: &modules }, &emit);
        Ok(())
    }

    fn open_inspector(&self, msg: &[u8]) -> Result<Msg, Status> {
        let cfg = self.config(int(msg, 1))?;
        let locks = match int(msg, 3) {
            0 => Default::default(),
            h => self.locks(h).map_err(|_| Status::invalid("the given dependency locks handle is invalid"))?,
        };
        let cache = match int(msg, 4) {
            0 => None,
            h => Some(self.cache(h).ok_or_else(|| Status::invalid("the given provider cache handle is invalid"))?),
        };
        let factories = factories(&locks, cache.as_deref()).map_err(|e| Status::invalid(format!("provider dependencies are inconsistent: {e}")))?;
        let inputs = input_values(msg, 5)?;
        let mut state = StackState::default();
        for (_, e) in Fields(msg).filter(|(n, _)| *n == 2) {
            let value = field(e.bytes(), 2).map_or(&[][..], |f| f.bytes());
            state.add(&text(e.bytes(), 1), value).map_err(|e| Status::invalid(format!("can't load state snapshot: {e}")))?;
        }
        let bundle = self.bundle(cfg.bundle)?;
        Ok(Msg::new().int(1, self.keep(Object::Inspector(Arc::new(Inspector { cfg, bundle, locks, factories, inputs, state })))))
    }

    fn inspect(&self, msg: &[u8]) -> Result<Msg, Status> {
        let Some(Object::Inspector(i)) = self.object(int(msg, 1)) else { return Err(Status::invalid("the given stack inspector handle is invalid")) };
        let expr = match crate::hcl::parse_expr(crate::hcl::add_source("<external expression>", &text(msg, 2))) {
            Ok(e) => e,
            Err(d) => return Ok(diagnostics(Msg::new(), 2, &[d.into()])),
        };
        if !text(msg, 3).is_empty() {
            return Err(Status::invalid("the InspectExpressionResult operation currently only supports evaluating in the topmost stack"));
        }
        let (value, diags) = run::inspect(run::Request { root: &i.cfg.root, bundle: &i.bundle, locks: &i.locks, factories: &i.factories, state: &i.state, inputs: &i.inputs, mode: Mode::Normal }, &expr);
        let (mut out, mut diags) = (Msg::new(), diags);
        match value.map(|v| sendable(&v).map(|()| v)) {
            Some(Ok(v)) => out = out.msg(1, &crate::stack::data::rpc_value(&v, &Type::Dyn)),
            Some(Err(why)) => diags.push(crate::diag::Diag::error("Result is not serializable", format!("Cannot return the result of the given expression: {why}."))),
            None => {}
        }
        Ok(diagnostics(out, 2, &diags))
    }

    fn config(&self, handle: i64) -> Result<Arc<StackConfig>, Status> {
        match self.object(handle) {
            Some(Object::Config(c)) => Ok(c),
            _ => Err(Status::invalid("the given stack configuration handle is invalid")),
        }
    }

    fn validate_config(&self, msg: &[u8]) -> Result<Msg, Status> {
        let cfg = self.config(int(msg, 1))?;
        let locks = match int(msg, 2) {
            0 => Default::default(),
            h => self.locks(h).map_err(|_| Status::invalid("the given dependency locks handle is invalid"))?,
        };
        let cache = match int(msg, 3) {
            0 => None,
            h => Some(self.cache(h).ok_or_else(|| Status::invalid("the given provider cache handle is invalid"))?),
        };
        let factories = factories(&locks, cache.as_deref()).map_err(|e| Status::invalid(format!("provider dependencies are inconsistent: {e}")))?;
        let bundle = self.bundle(cfg.bundle)?;
        Ok(diagnostics(Msg::new(), 1, &validate::validate(&cfg.root, &bundle, &locks, &factories)))
    }

    fn open_config(&self, msg: &[u8]) -> Result<Msg, Status> {
        let handle = int(msg, 1);
        let bundle = self.bundle(handle).map_err(|_| Status::invalid("the given source bundle handle is invalid"))?;
        let address = field(msg, 2).map(|f| f.bytes()).unwrap_or(&[]);
        let source = final_source(&bundle, &text(address, 1), &text(address, 2)).map_err(|e| Status::invalid(format!("invalid source address: {e}")))?;
        let (root, diags) = config::load(source, &bundle);
        let failed = diags.iter().any(|d| d.error);
        let reply = match root.filter(|_| !failed) {
            Some(root) => Msg::new().int(1, self.keep(Object::Config(Arc::new(StackConfig { root, bundle: handle })))),
            None => Msg::new(),
        };
        Ok(diagnostics(reply, 2, &diags))
    }
}

/// The messages of a request stream.
fn frames(mut data: &[u8]) -> impl Iterator<Item = &[u8]> {
    std::iter::from_fn(move || {
        let len = u32::from_be_bytes(data.get(1..5)?.try_into().ok()?) as usize;
        let frame = data.get(5..5usize.checked_add(len)?)?;
        data = &data[5 + len..];
        Some(frame)
    })
}

/// The value of a `DynamicValueWithSource` entry of the inputs.
fn input_values(msg: &[u8], n: u32) -> Result<BTreeMap<String, Value>, Status> {
    Fields(msg).filter(|(f, _)| *f == n).map(|(_, f)| Ok((text(f.bytes(), 1), input_value(f.bytes()).map_err(|e| Status::invalid(format!("invalid input values: {e}")))?))).collect()
}

fn input_value(entry: &[u8]) -> Result<Value, String> {
    let sub = |m: &'_ [u8], n: u32| -> Vec<u8> { field(m, n).map_or(Vec::new(), |f| f.bytes().to_vec()) };
    let dynamic = sub(&sub(entry, 2), 1);
    let mut value = crate::wire::unpack(&sub(&dynamic, 1), &Type::Dyn)?;
    for (_, p) in Fields(&dynamic).filter(|(n, _)| *n == 2) {
        let path: VPath = Fields(p.bytes()).filter(|(n, _)| *n == 1).filter_map(|(_, step)| {
            Fields(step.bytes()).next().map(|(n, f)| match n {
                1 => PStep::Attr(f.str().into()),
                2 => PStep::Index(Value::str(f.str())),
                _ => PStep::Index(Value::int(f.int())),
            })
        }).collect();
        value = crate::state::update_path(&value, &path, &|v| v.clone().marked(SENSITIVE));
    }
    Ok(value)
}

/// Whether a value can leave the server.
fn sendable(v: &Value) -> Result<(), String> {
    if let Some(p) = crate::state::paths_marked(v, crate::value::EPHEMERAL).first() {
        return Err(format!("{}: unhandled value marks cty.NewValueMarks(marks.Ephemeral) (this is a bug in Terraform)", crate::query::path_text(p)));
    }
    match foreign(&v.ty, 0) {
        Some(why) => Err(format!("failed to serialize type: {why}")),
        None => Ok(()),
    }
}

/// Why a type cannot be written down, if it names a provider configuration.
fn foreign(t: &Type, depth: usize) -> Option<String> {
    if let Some(p) = validate::provider_of_type(t) {
        return Some(format!("{}type not allowed: configuration for {p} provider", "json: error calling MarshalJSON for type *cty.Type: ".repeat(depth)));
    }
    match t {
        Type::Object(o) => o.attrs.values().find_map(|t| foreign(t, depth + 1)),
        Type::Tuple(all) => all.iter().find_map(|t| foreign(t, depth + 1)),
        t => foreign(t.elem()?, depth + 1),
    }
}

/// Everything needed to evaluate expressions against a stack.
pub struct Inspector {
    cfg: Arc<StackConfig>,
    bundle: Arc<super::bundle::Bundle>,
    locks: Arc<Locks>,
    factories: Factories,
    inputs: BTreeMap<String, Value>,
    state: StackState,
}

/// The locked providers, which all have to be in the cache unchanged.
fn factories(locks: &Locks, cache: Option<&Cache>) -> Result<Factories, String> {
    let mut plugins = BTreeMap::new();
    let external = locks.iter().filter(|(a, _)| !a.is_builtin());
    let Some(cache) = cache else {
        return match external.count() {
            0 => Ok(Factories { plugins }),
            _ => Err("only built-in providers are available without a plugin cache directory".into()),
        };
    };
    let mut wrong = Vec::new();
    for (addr, lock) in external {
        let dir = cache.package(addr, &lock.version);
        let version = &lock.version;
        if !dir.is_dir() {
            wrong.push(format!("plugin cache directory does not contain {addr} v{version}"));
            continue;
        }
        match registry::hash_dir(&dir) {
            Err(e) => wrong.push(format!("failed to calculate checksum for cached {addr} v{version}: {}", registry::plain(&e))),
            Ok(h) if !lock.hashes.contains(&h) => wrong.push(format!("cached package for {addr} v{version} does not match any of the locked checksums")),
            Ok(_) => match registry::executable(&dir, addr) {
                Some(exe) => {
                    plugins.insert(addr.clone(), exe);
                }
                None => wrong.push(format!("unusuable cached package for {addr} v{version}: could not find executable file starting with terraform-provider-{}", addr.name)),
            },
        }
    }
    if wrong.is_empty() {
        Ok(Factories { plugins })
    } else {
        Err(wrong.join("\n"))
    }
}

/// The exact address a request names.
fn final_source(bundle: &super::bundle::Bundle, source: &str, versions: &str) -> Result<Final, String> {
    let parsed = Source::parse(source).map_err(|e| format!("invalid location: {e}"))?;
    let mut want = Constraint::default();
    if parsed.takes_version() {
        if !versions.is_empty() {
            want = Constraint::parse(versions).map_err(|e| format!("invalid version constraints: {e}"))?;
        }
    } else if !versions.is_empty() {
        return Err("can't use version constraints with this source type".into());
    }
    Ok(match parsed {
        Source::Local(p) => Final::Local(p),
        Source::Remote { package, sub } => Final::Remote { package, sub },
        Source::Registry { package, sub } => {
            let newest = crate::registry::newest(&bundle.registry_versions(&package), &want);
            let version = newest.or_else(|| crate::version::Version::parse("0.0.0")).ok_or("no versions")?;
            Final::Registry { package, version, sub }
        }
    })
}

/// What a stack declares, for wrapping tools.
fn meta(node: &Node, path: &[String]) -> Msg {
    let entry = |name: &str, value: Msg| Msg::new().str(1, name).msg(2, &value.0);
    let flag = |m: Msg, at: u32, on: bool| if on { m.int(at, 1) } else { m };
    // SINGLE is the default and is left out.
    let instances = |m: Msg, at: u32, many: bool| if many { m.int(at, 2) } else { m };
    let component_addr = |relative: &[String], name: &str| {
        let full: Vec<String> = path.iter().chain(relative).cloned().collect();
        crate::stack::addr::in_stack(&full, &format!("component.{name}"))
    };
    let stack = &node.stack;
    let mut out = Msg::new();
    for (name, c) in &stack.components {
        let source = c.from.resolved.as_ref().map_or(String::new(), |f| f.to_string());
        let m = instances(Msg::new().str(1, &source), 2, c.for_each.is_some());
        out = out.msg(1, &entry(name, m.str(3, &component_addr(&[], name))).0);
    }
    for (name, child) in &node.children {
        let many = stack.embedded.get(name).is_some_and(|c| c.for_each.is_some());
        let m = instances(Msg::new().str(1, &child.source.to_string()), 2, many);
        let inner: Vec<String> = path.iter().chain([name]).cloned().collect();
        out = out.msg(2, &entry(name, m.msg(3, &meta(child, &inner).0)).0);
    }
    for (name, v) in &stack.variables {
        let optional = v.default.as_ref().is_some_and(|d| !d.is_null());
        let m = flag(flag(flag(Msg::new(), 1, optional), 2, v.sensitive), 3, v.ephemeral);
        out = out.msg(3, &entry(name, m).0);
    }
    for (name, v) in &stack.outputs {
        out = out.msg(4, &entry(name, flag(flag(Msg::new(), 1, v.sensitive), 2, v.ephemeral)).0);
    }
    for (address, blocks) in &stack.removed_components {
        let each: Vec<Msg> = blocks.iter().filter_map(|r| {
            let t = r.component.as_ref()?;
            let source = r.from.resolved.as_ref().map_or(String::new(), |f| f.to_string());
            let m = instances(Msg::new().str(1, &source), 2, r.for_each.is_some());
            Some(flag(m.str(3, &component_addr(&r.stack_path(), &t.name)), 4, r.destroy))
        }).collect();
        // The first block is repeated in the older fields.
        let Some(first) = each.first() else { continue };
        let all = each.iter().fold(Msg(first.0.clone()), |m, b| m.msg(5, &b.0));
        out = out.msg(5, &entry(address, all).0);
    }
    out
}
