//! Moving the state of an ordinary configuration into a stack: every object
//! goes to the component that its address is mapped to.

use super::addr::{self, Key};
use super::apply::{component_change, dropped_object, object_change};
use super::config::{Component, Node};
use super::data::{Comp, Instance};
use super::run::Event;
use super::validate::{body_refs, parse_ref, refs_of, Ev, Factories, Target, Walker};
use crate::backend::Backend;
use crate::config::{local_provider, Config, ProviderKey, ResKey};
use crate::diag::{Diag, Diags};
use crate::hcl::{self, Expr, Range, Step};
use crate::json::Json;
use crate::provider::Provider;
use crate::registry::{Locks, ProviderAddr};
use crate::session::{Access, Locking};
use crate::state::{Addr, State};
use crate::value::{go_quote, Type, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;

pub struct Request<'a> {
    pub root: &'a Node,
    pub bundle: &'a crate::rpcapi::bundle::Bundle,
    pub locks: &'a Locks,
    pub factories: &'a Factories,
    pub state: &'a State,
    /// Where resource instances go, and where top-level modules go.
    pub resources: &'a BTreeMap<String, String>,
    pub modules: &'a BTreeMap<String, String>,
}

/// An object's new place.
struct Placed {
    id: Instance,
    addr: Addr,
}

struct Move<'a, 'e> {
    q: Request<'a>,
    ev: Ev<'a>,
    emit: &'e dyn Fn(Event),
    modules: BTreeMap<String, Rc<Config>>,
}

/// Splits an address into a component instance and what follows it, which
/// starts at the offset returned.
fn component_at(s: &str) -> Result<(Instance, usize), Diag> {
    let file = hcl::add_source("", s);
    let (root, steps) = hcl::parse_partial_address(file).map_err(|e| {
        let from = match &*e.summary {
            "Variable name required" => None,
            "Unclosed index brackets" => s[..e.range.start as usize].rfind('[').map(|i| i as u32),
            _ => Some(0),
        };
        let around = from.map(|start| Range { start, ..e.range });
        Diag { around, ..e.into() }
    })?;
    let whole = Range { file, start: 0, end: s.len() as u32 };
    let place = |s: &Step| match s {
        Step::Attr(_, r) | Step::Index(_, r) => *r,
    };
    let key_of = |v: &Value, r: Range, what: &str| match (v.as_str(), v.as_num().and_then(|n| n.to_i64())) {
        (Some(s), _) => Ok(Key::Str(s.into())),
        (_, Some(n)) => Ok(Key::Int(n)),
        _ if !v.is_known() => Ok(Key::Wildcard),
        _ => Err(Diag::error(what, "Invalid instance key: must be a string or an integer.").at(r)),
    };
    let mut stack = Vec::new();
    let mut word = Some((root.to_string(), Range { end: root.len() as u32, ..whole }));
    let mut rest = steps.iter().peekable();
    let invalid = |r: Range| Diag::error("Invalid component instance address", "The component instance address must include the keyword \"component\" followed by a component name.").at(r);
    loop {
        let (kind, r) = word.take().unwrap_or_default();
        let is_stack = kind == "stack";
        if !is_stack && kind != "component" {
            return Err(invalid(r));
        }
        let name = match rest.next() {
            Some(Step::Attr(n, _)) => n.to_string(),
            other => {
                let r = other.map_or(whole, place);
                return Err(if is_stack { Diag::error("Invalid stack instance address", "The \"stack\" keyword must be followed by an attribute specifying the name of the embedded stack.").at(r) } else { invalid(r) });
            }
        };
        let key = match rest.peek() {
            Some(Step::Index(v, r)) => {
                let k = key_of(v, *r, if is_stack { "Invalid stack instance address" } else { "Invalid component instance address" })?;
                rest.next();
                k
            }
            _ => Key::None,
        };
        if !is_stack {
            let next = rest.next().map_or(s.len(), |s| place(s).start as usize);
            return Ok((Instance { comp: Comp { stack, name }, key }, next));
        }
        stack.push((name, key));
        match rest.next() {
            Some(s @ Step::Attr(n, _)) => word = Some((n.to_string(), place(s))),
            other => return Err(invalid(other.map_or(whole, place))),
        }
    }
}

impl<'a> Move<'a, '_> {
    fn report(&self, d: Diag) {
        (self.emit)(Event::Diag(d));
    }

    fn change(&self, e: Result<Event, String>) {
        match e {
            Ok(e) => (self.emit)(e),
            Err(why) => self.report(Diag::error("Failed to serialize change", format!("Failed to serialize state change for recording in the migration plan: {why}"))),
        }
    }

    /// Where the maps send an object.
    fn search(&self, a: &Addr) -> Result<Placed, Diag> {
        let only = |t: &str| Diag::error("Invalid component instance", format!("Only root component instances are allowed, got {}", go_quote(t)));
        if let Some(target) = self.q.resources.get(&a.to_string()) {
            let (id, at) = component_at(target)?;
            if !id.comp.stack.is_empty() {
                return Err(only(target));
            }
            let rest = &target[at..];
            if rest.is_empty() {
                return Ok(Placed { id, addr: a.clone() });
            }
            let skip = at + usize::from(rest.starts_with('.'));
            let addr = crate::state::Target::read_instance(&target[skip..], "\u{0}").map_err(|mut d| {
                if let Some(r) = &mut d.range {
                    *r = Range { file: hcl::add_source("", target), start: r.start + skip as u32, end: r.end + skip as u32 };
                }
                d
            })?;
            return Ok(Placed { id, addr });
        }
        let Some(((name, key), inner)) = a.module.split_first() else {
            let r = Addr { module: Vec::new(), ..a.clone() };
            return Err(Diag::error("Resource not found", format!("Resource {} exists in state, but was not included in any provided mapping.", go_quote(&r.to_string()))));
        };
        let Some(target) = self.q.modules.get(&**name) else {
            return Err(Diag::error("Module not found", format!("Module {} exists in state, but was not included in any provided mapping.", go_quote(name))));
        };
        let target = format!("component.{}", target.strip_prefix("component.").unwrap_or(target));
        let (mut id, at) = component_at(&target)?;
        if at < target.len() || !id.comp.stack.is_empty() {
            return Err(only(""));
        }
        id.key = match key {
            crate::state::Key::None => Key::None,
            crate::state::Key::Int(n) => Key::Int(*n),
            crate::state::Key::Str(s) => Key::Str(s.to_string()),
        };
        Ok(Placed { id, addr: Addr { module: inner.to_vec(), ..a.clone() } })
    }

    fn module(&mut self, c: &Component) -> Result<Rc<Config>, Diags> {
        let missing = |at: String| Diag::error("Component configuration not found", format!("No module configuration found for component {} at {at}.", go_quote(&c.name))).at(c.from.source_r);
        let Some(source) = &c.from.resolved else { return Err(missing(c.from.source.to_string()).into()) };
        let known = source.to_string();
        if let Some(m) = self.modules.get(&known) {
            return Ok(m.clone());
        }
        let dir = self.q.bundle.path_of(source).ok().filter(|d| super::validate::has_config(d)).ok_or_else(|| missing(known.clone()))?;
        let mut walker = Walker { bundle: self.q.bundle, sources: BTreeMap::from([(String::new(), source.clone())]), dirs: vec![(dir.clone(), source.clone())] };
        let config = crate::config::load_with(&dir, &mut walker, &|_| Ok(Default::default()), false).map(Rc::new).map_err(|mut d| {
            d.iter_mut().for_each(|d| walker.rename(d));
            d
        })?;
        self.modules.insert(known, config.clone());
        Ok(config)
    }

    /// The component and the module that an object goes to.
    fn load(&mut self, id: &Instance) -> Result<(&'a Component, Rc<Config>), Diags> {
        let root: &'a Node = self.q.root;
        let Some(c) = root.stack.components.get(&id.comp.name) else {
            return Err(Diag::error("Component not found", format!("Component {} not found in stack \"<main>\".", go_quote(&id.comp.name))).into());
        };
        let module = self.module(c).map_err(|mut d| {
            d.push(Diag::error("Module configuration not found", format!("Module configuration for component {} not found.", go_quote(&c.name))).at(c.from.source_r));
            d
        })?;
        Ok((c, module))
    }

    /// The provider configuration of a resource, as the topmost module of the
    /// component knows it.
    fn provider_key(&self, source: &Addr, to: &Placed, config: &Config, m: usize, path: &[(crate::value::Str, crate::state::Key)], k: &ResKey) -> Result<ProviderKey, Diag> {
        let nowhere = |what: String| Diag::error("Resource mapped to non-existent target", format!("Could not migrate resource {}. {what} not found in component {}.", go_quote(&source.to_string()), go_quote(&to.id.to_string())));
        let module = &config.modules[m];
        let Some(((name, _), inner)) = path.split_first() else {
            let r = module.resources.get(k).ok_or_else(|| nowhere(format!("Target resource {}", go_quote(&Addr { module: Vec::new(), res: k.clone(), key: crate::state::Key::None }.to_string()))))?;
            return Ok((local_provider(k, r), r.provider.as_ref().and_then(|p| p.1.clone())));
        };
        let whole = path.iter().map(|(n, _)| format!("module.{n}")).collect::<Vec<_>>().join(".");
        let call = module.calls.get(name).ok_or_else(|| nowhere(format!("Module {}", go_quote(&whole))))?;
        let inside = self.provider_key(source, to, config, call.child, inner, k)?;
        Ok(call.providers.get(&inside).cloned().unwrap_or(inside))
    }

    /// The provider of an object and how the state names its configuration.
    fn owner(&self, source: &Addr, to: &Placed, c: &Component, config: &Config) -> Result<(ProviderAddr, String, Arc<Provider>), Diags> {
        let (local, alias) = self.provider_key(source, to, config, 0, &to.addr.module, &to.addr.res)?;
        let given = c.providers.iter().find(|((l, a), _)| **l == *local && a == alias.as_deref().unwrap_or(""));
        let Some((_, expr)) = given else {
            return Err(Diag::error("Provider not found for component", format!("Provider {} not found in component {}.", go_quote(&local), go_quote(&c.name))).at(c.from.source_r).into());
        };
        let refs = refs_of(expr);
        let [(root, steps, r)] = &refs[..] else {
            return Err(Diag::error("Invalid provider reference", "Provider references should be a simple reference to a single provider.").at(expr.r).into());
        };
        let strange = || Diag::error("Invalid reference", "Non-provider reference found in provider configuration.").at(expr.r);
        let name = match parse_ref(root, steps, *r) {
            Ok((Target::Provider(t, _), _)) => t,
            Ok(_) => return Err(strange().into()),
            Err(d) => return Err(vec![d, strange()]),
        };
        let addr = self.q.root.stack.required.as_ref().and_then(|q| q.list.get(&name)).map(|q| q.provider.clone()).ok_or_else(|| {
            Diag::error("Provider not found for component", format!("Provider {name} was needed by the resource {}.{} but was not found in the stack configuration.", to.id, to.addr)).at(c.from.source_r)
        })?;
        let p = self.provider(&addr).map_err(|d| d.at(c.from.source_r))?;
        let written = match &alias {
            Some(a) => format!("provider[{}].{a}", go_quote(&addr.to_string())),
            None => format!("provider[{}]", go_quote(&addr.to_string())),
        };
        Ok((addr, written, p))
    }

    fn provider(&self, a: &ProviderAddr) -> Result<Arc<Provider>, Diag> {
        if !self.q.factories.has(a) {
            return Err(Diag::error("Provider not found", format!("Provider {} not found in required_providers.", a.display())));
        }
        self.ev.provider(a).map_err(|e| Diag::error("Provider initialization failed", format!("Failed to initialize provider {}: {e}", a.display())))
    }

    /// Moves every object, returning how many each component got.
    fn resources(&mut self) -> BTreeMap<Instance, usize> {
        let mut out: BTreeMap<Instance, usize> = BTreeMap::new();
        for (a, inst) in &self.q.state.resources {
            let done = (|| {
                let to = self.search(a)?;
                let (c, config) = self.load(&to.id)?;
                *out.entry(to.id.clone()).or_default() += 1;
                let (source, provider, p) = self.owner(a, &to, c, &config)?;
                let Some(schema) = p.schema(&(a.res.data, a.res.ty.clone())) else {
                    let nowhere = Range { file: hcl::add_source("", ""), start: 0, end: 0 };
                    return Err(Diag::error("Invalid resource type", format!("Resource type {} not found in provider schema.", a.res.ty)).at(nowhere).into());
                };
                let ty = schema.ty();
                self.change(match &inst.current {
                    Some(o) => object_change(&to.id, &to.addr, None, o, &provider, &source, &ty, None),
                    None => Ok(dropped_object(&to.id, &to.addr, None)),
                });
                for (k, o) in &inst.deposed {
                    self.change(object_change(&to.id, &to.addr, Some(k), o, &provider, &source, &ty, None));
                }
                Ok::<(), Diags>(())
            })();
            done.unwrap_or_else(|d| d.into_iter().for_each(|d| self.report(d)));
        }
        out
    }

    fn components(&mut self, moved: BTreeMap<Instance, usize>) {
        let mut needs: BTreeMap<Comp, BTreeSet<Comp>> = BTreeMap::new();
        let mut users: BTreeMap<Comp, BTreeSet<Comp>> = BTreeMap::new();
        let last: BTreeMap<&Comp, usize> = moved.iter().map(|(id, n)| (&id.comp, *n)).collect();
        for (comp, n) in last {
            let Some(c) = self.q.root.stack.components.get(&comp.name) else { continue };
            // Problems are found anew for every object.
            for _ in 0..n {
                let mut deps = BTreeSet::new();
                let mut diags = Diags::new();
                c.inputs.iter().chain(&c.depends_on).chain(&c.for_each).for_each(|e| self.dependencies(e, &mut deps, &mut diags));
                c.providers.iter().for_each(|(_, e)| self.provider_dependencies(e, &mut deps, &mut diags));
                diags.into_iter().for_each(|d| self.report(d));
                needs.insert(comp.clone(), deps);
            }
            for d in needs.get(comp).into_iter().flatten() {
                users.entry(d.clone()).or_default().insert(comp.clone());
            }
        }
        let none = BTreeSet::new();
        for id in moved.keys() {
            let Ok((_, config)) = self.load(id) else { continue };
            let unknown = |names: Vec<String>| -> BTreeMap<String, Value> { names.into_iter().map(|n| (n, Value::unknown(Type::Dyn))).collect() };
            let m = &config.modules[0];
            let inputs = unknown(m.vars.keys().map(|n| n.to_string()).collect());
            let outputs = unknown(m.outputs.keys().map(|n| n.to_string()).collect());
            (self.emit)(component_change(id, &outputs, &inputs, needs.get(&id.comp).unwrap_or(&none), users.get(&id.comp).unwrap_or(&none)));
        }
    }

    fn dependencies(&self, e: &Expr, out: &mut BTreeSet<Comp>, diags: &mut Diags) {
        refs_of(e).iter().for_each(|r| self.dependency(r, out, diags));
    }

    fn dependency(&self, (root, steps, r): &(crate::value::Str, Vec<Step>, Range), out: &mut BTreeSet<Comp>, diags: &mut Diags) {
        match parse_ref(root, steps, *r) {
            Ok((Target::Component(name), _)) => drop(out.insert(Comp { stack: Vec::new(), name })),
            // Nothing is ever moved into an embedded stack, so there is
            // nothing in one to depend on.
            Ok((Target::Stack(n), at)) if !self.q.root.children.contains_key(&n) => {
                diags.push(Diag::error("Stack not found", format!("Stack {} not found in configuration.", go_quote(&addr::stack_name(&[n])))).at(at));
            }
            Ok(_) => {}
            Err(d) => diags.push(d),
        }
    }

    fn provider_dependencies(&self, e: &Expr, out: &mut BTreeSet<Comp>, diags: &mut Diags) {
        let stack = &self.q.root.stack;
        for (root, steps, r) in refs_of(e) {
            let (t, n) = match parse_ref(&root, &steps, r) {
                Ok((Target::Provider(t, n), _)) => (t, n),
                Ok(_) => continue,
                Err(d) => {
                    diags.push(d);
                    continue;
                }
            };
            let Some(c) = stack.providers.get(&(t.clone(), n)) else { continue };
            c.for_each.iter().for_each(|e| self.dependencies(e, out, diags));
            let Some(body) = &c.config else { continue };
            let Some(q) = stack.required.as_ref().and_then(|q| q.list.get(&t)) else {
                diags.push(Diag::error("Provider not found", format!("Provider {t} not found in required_providers.")));
                continue;
            };
            match self.provider(&q.provider) {
                Ok(p) => {
                    let mut refs = Vec::new();
                    body_refs(body, &p.config, &mut refs);
                    refs.iter().for_each(|r| self.dependency(r, out, diags));
                }
                Err(d) => diags.push(d),
            }
        }
    }
}

/// Moves a state, reporting the records of the stack's new state.
pub fn migrate(q: Request, emit: &dyn Fn(Event)) {
    let ev = Ev { root: q.root, bundle: q.bundle, locks: q.locks, factories: q.factories, busy: Default::default(), cycle: Default::default(), memo: Default::default(), started: Default::default(), now: crate::funcs::now(), run: None };
    let mut m = Move { q, ev, emit, modules: BTreeMap::new() };
    let moved = m.resources();
    m.components(moved);
    for p in m.ev.started.borrow().values().flatten() {
        p.stop();
    }
}

/// Reads the state of the working directory at `path`, from wherever its
/// backend keeps it, unless there is none yet. An empty one is returned along
/// with any problem.
pub fn load(path: &str) -> (Option<State>, Diags) {
    let failed = |s: String| (Some(State::default()), Diags::from(Diag::error(s, "")));
    let base = Path::new(path);
    let data = match std::env::var("TF_DATA_DIR") {
        Ok(d) if !d.is_empty() => PathBuf::from(d),
        _ => base.join(".terraform"),
    };
    let escaped = |w: &str| w.bytes().all(|b| b.is_ascii_alphanumeric() || b"-_.~$&+:=@".contains(&b));
    let workspace = match std::env::var("TF_WORKSPACE") {
        Ok(w) if !w.is_empty() => {
            if !escaped(&w) {
                return failed("error loading working directory: failed to load workspace: Invalid workspace name set using TF_WORKSPACE".into());
            }
            w
        }
        _ => {
            let file = data.join("environment");
            let w = std::fs::read_to_string(&file).unwrap_or_default().trim().to_string();
            if !escaped(&w) {
                return failed(format!("error loading working directory: failed to load workspace: Invalid workspace name: The selected workspace described in {} has an invalid name. This suggests that the file contents were edited by something other than Terraform. To select a different, valid workspace name use commands `terraform workspace select` or `terraform workspace select -or-create`.", go_quote(&file.components().collect::<PathBuf>().to_string_lossy())));
            }
            if w.is_empty() { "default".into() } else { w }
        }
    };
    // The original only looks for the first name, which `init` never writes,
    // and so misses every state that is not in the working directory.
    let saved = [".terraform.tfstate", "terraform.tfstate"].iter().find_map(|n| std::fs::read_to_string(data.join(n)).ok());
    let saved = match saved.map(|t| Json::parse(&t)).transpose() {
        Ok(s) => s.and_then(|j| {
            let b = j.get("backend")?;
            let conf = b.get("config").map(Json::as_obj).unwrap_or(&[]).iter().filter(|(_, v)| !matches!(v, Json::Null));
            Some((b.get("type")?.as_str()?.to_string(), conf.map(|(k, v)| (k.clone(), Value::from_plain_json(v))).collect::<BTreeMap<_, _>>()))
        }),
        Err(e) => return failed(format!("error loading backend state: {e}")),
    };
    let backend = match &saved {
        None => Backend::Local { path: base.join("terraform.tfstate"), workspace_dir: base.into() },
        Some((kind, _)) if kind != "cloud" && !crate::backend::KINDS.contains(&&**kind) => return failed(format!("unknown backend type {}", go_quote(kind))),
        Some((kind, conf)) => match Backend::new(kind, conf, Path::new("")) {
            Ok(b) => b,
            Err(e) => return (Some(State::default()), Diag::error("Invalid backend configuration", e).into()),
        },
    };
    let missing = backend.file(&workspace).is_some_and(|p| std::fs::metadata(p).map_or(true, |m| m.len() == 0));
    match Access::open(backend, &workspace, None, None, Locking { on: true, wait: std::time::Duration::ZERO, op: "" }) {
        Ok(a) => (Some(a.state()).filter(|s| !missing && (a.local() || !s.lineage.is_empty())), Diags::new()),
        Err(d) => {
            let Some(d) = d.into_iter().next() else { return failed("error loading state".into()) };
            let why = d.detail.strip_prefix("Error message: ").unwrap_or(&d.detail);
            let why = why.split("\n\nTerraform acquires a state lock").next().unwrap_or(why);
            if d.summary == "Error acquiring the state lock" {
                return (Some(State::default()), Diag::error("Failed to lock state", format!("The state is currently locked by another operation: {why}. Please retry the migration later.")).into());
            }
            failed(format!("error loading state: {why}"))
        }
    }
}
