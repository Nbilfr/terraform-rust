//! Ephemeral resources, which exist only while a run needs them, and
//! functions contributed by providers.

use crate::analysis::Checked;
use crate::config::{Config, ResKey};
use crate::core::{go_duration, lock, Core, Phase, Rep};
use crate::decode::decode;
use crate::diag::Diag;
use crate::eval::FnErr;
use crate::graph::{expr_nodes, provider_ref, Node, ProvRef};
use crate::provider::Provider;
use crate::registry::ProviderAddr;
use crate::render::{Action, PStep, Path as VPath};
use crate::schema::{Attr, Block, Nesting};
use crate::state::{Key, ModPath};
use crate::value::{go_quote, Marks, Str, Type, Value, EPHEMERAL};
use crate::wire::{dynamic_value, field, Fields, Msg};
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

pub type EphKey = (Str, Str);
pub type Cell = Arc<Mutex<Option<Result<Value, ()>>>>;

/// An ephemeral object that is currently open.
pub struct Open {
    prov: Arc<Provider>,
    ty: Str,
    name: String,
    private: Vec<u8>,
    renew: Option<SystemTime>,
}

pub fn eph_provider(cfg: &Config, m: usize, k: &EphKey) -> ProvRef {
    let r = &cfg.modules[m].ephemerals[k];
    let (local, alias) = r.provider.clone().unwrap_or_else(|| (k.0.split('_').next().unwrap_or("").into(), None));
    provider_ref(cfg, m, (local, alias))
}

fn time(msg: &[u8]) -> Option<SystemTime> {
    let s = field(msg, 1).map_or(0, |f| f.int());
    let n = field(msg, 2).map_or(0, |f| f.int());
    UNIX_EPOCH.checked_add(Duration::new(u64::try_from(s).ok()?, u32::try_from(n).ok()?))
}

impl Core {
    /// The value of an ephemeral resource, opening it on first use.
    pub fn ephemeral(&self, m: usize, path: &ModPath, k: &EphKey) -> Result<Value, ()> {
        let cell = lock(&self.ephemerals).entry((path.clone(), k.clone())).or_default().clone();
        let mut cell = lock(&cell);
        if cell.is_none() {
            *cell = Some(self.open_all(m, path, k));
        }
        cell.clone().unwrap_or(Err(()))
    }

    fn open_all(&self, m: usize, path: &ModPath, k: &EphKey) -> Result<Value, ()> {
        let r = &self.cfg.modules[m].ephemerals[k];
        let reps = self.expand_res(r, &self.scope(m, path, &Rep::default()))?;
        let mut vals = Vec::new();
        for (key, rep) in reps {
            let v = self.open_one(m, path, k, &key, &rep)?;
            vals.push((key, v));
        }
        if self.phase() == Phase::Validate && (r.count.is_some() || r.for_each.is_some()) {
            return Ok(Value::unknown(Type::Dyn).marked(EPHEMERAL));
        }
        Ok(if r.count.is_some() {
            Value::tuple(vals.into_iter().map(|v| v.1).collect())
        } else if r.for_each.is_some() {
            Value::object(vals.into_iter().filter_map(|(k, v)| match k { Key::Str(s) => Some((s, v)), _ => None }).collect())
        } else {
            vals.pop().map_or(Value::unknown(Type::Dyn), |v| v.1)
        })
    }

    fn open_one(&self, m: usize, path: &ModPath, k: &EphKey, key: &Key, rep: &Rep) -> Result<Value, ()> {
        let r = &self.cfg.modules[m].ephemerals[k];
        let id = ResKey { data: false, ty: format!("ephemeral.{}", k.0).as_str().into(), name: k.1.clone() };
        let at = crate::state::mod_str(path);
        let name = format!("{at}{}{id}{key}", if at.is_empty() { "" } else { "." });
        let of = || (m, path, Checked::Resource(id.clone(), key.clone()));
        let at = crate::state::Addr { module: path.clone(), res: ResKey { data: false, ty: k.0.clone(), name: k.1.clone() }, key: key.clone() };
        let prov = self.provider_for(&eph_provider(&self.cfg, m, k), crate::mock::Kind::Ephemeral, &at)?;
        let Some(s) = prov.section(8, &k.0) else {
            self.report(Diag::error("Invalid ephemeral resource", format!("The provider {} does not support ephemeral resource {}.", prov.addr.display(), go_quote(&k.0))).at(r.range));
            return Err(());
        };
        let scope = self.scope(m, path, rep).of(&name);
        let config = decode(&r.body, &s, r.range, &scope, &Vec::new()).map_err(|d| d.into_iter().for_each(|d| self.report(d.on(&name))))?;
        let plain = config.unmark_deep();
        let place = Some((&r.body, r.range));
        if self.report_provider(prov.validate_ephemeral(&k.0, &s, &plain), &name, place) {
            return Err(());
        }
        let later = Value::unknown(s.ty()).marked(EPHEMERAL);
        if self.phase() == Phase::Validate {
            return Ok(later);
        }
        if !self.check(&r.pre, "Resource precondition", Some(&name), &scope, true, of()) {
            return Err(());
        }
        if !plain.wholly_known() || self.waits(m, &r.depends_on) {
            return Ok(later);
        }
        self.event(&name, "Opening...", &None);
        let start = Instant::now();
        let (v, private, renew, d) = prov.open_ephemeral(&k.0, &s, &plain);
        if self.report_provider(d, &name, place) {
            return Err(());
        }
        let v = v.ok_or(())?.marked(EPHEMERAL);
        self.event(&name, &format!("Opening complete after {}", go_duration(start.elapsed())), &None);
        lock(&self.open).push(Open { prov, ty: k.0.clone(), name: name.clone(), private, renew });
        if !self.check(&r.post, "Resource postcondition", Some(&name), &self.scope(m, path, rep).with_self(v.clone()), true, of()) {
            return Err(());
        }
        Ok(v)
    }

    /// Whether something in a `depends_on` list still has to change.
    fn waits(&self, m: usize, deps: &[crate::hcl::Expr]) -> bool {
        if self.phase() != Phase::Plan {
            return false;
        }
        let mut nodes = Vec::new();
        deps.iter().for_each(|e| expr_nodes(&self.cfg, m, e, &[], true, &mut nodes));
        let changes = lock(&self.changes);
        nodes.iter().any(|n| match n {
            Node::Res(m, k) => {
                let path = &self.cfg.modules[*m].path;
                changes.values().any(|c| c.action != Action::NoOp && c.addr.res == *k && c.addr.module.iter().map(|p| &p.0).eq(path))
            }
            _ => false,
        })
    }

    /// Renews leases that are about to run out.
    pub fn renew_ephemerals(&self) {
        let now = SystemTime::now();
        // Taken out of the list so that a slow provider blocks nobody else.
        let due: Vec<Open> = {
            let mut all = lock(&self.open);
            let (due, rest) = std::mem::take(&mut *all).into_iter().partition(|o| o.renew.is_some_and(|t| t <= now));
            *all = rest;
            due
        };
        for mut o in due {
            self.event(&o.name, "Renewing...", &None);
            let (private, renew, d) = o.prov.renew_ephemeral(&o.ty, &o.private);
            self.report_provider(d, &o.name, None);
            o.private = private.unwrap_or(o.private);
            o.renew = renew;
            lock(&self.open).push(o);
        }
    }

    /// Closes everything that is open, latest first.
    pub fn close_ephemerals(&self) {
        let mut all = std::mem::take(&mut *lock(&self.open));
        lock(&self.ephemerals).clear();
        while let Some(o) = all.pop() {
            self.event(&o.name, "Closing...", &None);
            let start = Instant::now();
            let d = o.prov.close_ephemeral(&o.ty, &o.private);
            if !self.report_provider(d, &o.name, None) {
                self.event(&o.name, &format!("Closing complete after {}", go_duration(start.elapsed())), &None);
            }
        }
    }

    /// Calls `provider::NAME::FUNCTION`.
    pub fn provider_function(&self, m: usize, name: &str, args: &[Value]) -> Result<Value, FnErr> {
        let unknown = |d: String| FnErr { arg: None, msg: d, unknown_function: true, refused: false };
        let rest = name.strip_prefix("provider::").unwrap_or(name);
        let Some((local, func)) = rest.split_once("::") else {
            return Err(unknown("The function call must include the provider name after the \"provider::\" prefix.".into()));
        };
        let md = &self.cfg.modules[m];
        let addr = match md.required.get(local) {
            Some((a, _)) => a.clone(),
            None => return Err(unknown(format!("There is no function named {}. Ensure that provider name {} is declared in this module's required_providers block, and that this provider offers a function named {}.", go_quote(name), go_quote(local), go_quote(func)))),
        };
        if addr.is_builtin() {
            if let Some((_, param)) = BUILTIN_FUNCTIONS.iter().find(|(f, _)| *f == func) {
                crate::diag::declare(name, &[param.to_string()], None);
            }
            return builtin(func, args).unwrap_or_else(|| Err(unknown(format!("The function {} is not available from the provider {}.", go_quote(func), go_quote(local)))));
        }
        let p = self.function_provider(&addr).map_err(FnErr::new)?;
        p.function(local, func, args)
    }

    /// The provider function a bare name may have been meant for.
    pub fn namespaced(&self, m: usize, func: &str) -> Option<String> {
        let mut required: Vec<_> = self.cfg.modules[m].required.iter().collect();
        required.sort_by(|a, b| a.0.cmp(b.0));
        required.into_iter().find_map(|(local, (addr, _))| {
            let offered = if addr.is_builtin() {
                BUILTIN_FUNCTIONS.iter().any(|(f, _)| *f == func)
            } else {
                self.function_provider(addr).ok().is_some_and(|p| p.signature(func).ok().flatten().is_some())
            };
            offered.then(|| format!("provider::{local}::{func}"))
        })
    }

    /// Functions work on a provider that was never configured.
    fn function_provider(&self, addr: &ProviderAddr) -> Result<Arc<Provider>, String> {
        let mut all = lock(&self.functions);
        if let Some(p) = all.get(addr) {
            return Ok(p.clone());
        }
        let p = Provider::start(addr, self.plugins.get(addr).map(|p| &**p), &Default::default()).map_err(|d| d.into_iter().map(|d| format!("{}: {}", d.summary, d.detail)).collect::<Vec<_>>().join("\n"))?;
        let p = Arc::new(p);
        all.insert(addr.clone(), p.clone());
        Ok(p)
    }
}

// ---- Provider calls ----

type Opened = (Option<Value>, Vec<u8>, Option<SystemTime>, Vec<crate::provider::PDiag>);

impl Provider {
    fn validate_ephemeral(&self, ty: &str, s: &Block, config: &Value) -> Vec<crate::provider::PDiag> {
        self.check("ValidateEphemeralResourceConfig", Msg::new().str(1, ty).value(2, config, &s.ty()), 1)
    }

    fn open_ephemeral(&self, ty: &str, s: &Block, config: &Value) -> Opened {
        if let Some(f) = self.mock(crate::mock::Kind::Ephemeral, ty) {
            let (v, d) = crate::mock::read(config, s, f);
            return (v, Vec::new(), None, d);
        }
        let t = s.ty();
        let run = || -> Result<Opened, String> {
            let r = self.call("OpenEphemeralResource", &Msg::new().str(1, ty).value(2, config, &t).0)?;
            let d = crate::provider::diags(&r, 1);
            if crate::provider::errors(&d) {
                return Ok((None, Vec::new(), None, d));
            }
            let v = dynamic_value(field(&r, 3).map_or(&[], |f| f.bytes()), &t)?;
            Ok((Some(v), field(&r, 4).map_or(Vec::new(), |f| f.bytes().to_vec()), field(&r, 2).and_then(|f| time(f.bytes())), d))
        };
        run().unwrap_or_else(|e| (None, Vec::new(), None, crate::provider::failed(e)))
    }

    fn renew_ephemeral(&self, ty: &str, private: &[u8]) -> (Option<Vec<u8>>, Option<SystemTime>, Vec<crate::provider::PDiag>) {
        match self.call("RenewEphemeralResource", &Msg::new().str(1, ty).bytes(2, private).0) {
            Ok(r) => (field(&r, 3).map(|f| f.bytes().to_vec()), field(&r, 2).and_then(|f| time(f.bytes())), crate::provider::diags(&r, 1)),
            Err(e) => (None, None, crate::provider::failed(e)),
        }
    }

    fn close_ephemeral(&self, ty: &str, private: &[u8]) -> Vec<crate::provider::PDiag> {
        if self.mock(crate::mock::Kind::Ephemeral, ty).is_some() {
            return Vec::new();
        }
        self.check("CloseEphemeralResource", Msg::new().str(1, ty).bytes(2, private), 1)
    }

    pub(crate) fn has_functions(&self) -> bool {
        self.signature("").is_ok() && lock(&self.functions).as_ref().is_some_and(|f| !f.is_empty())
    }

    pub(crate) fn function(&self, local: &str, name: &str, args: &[Value]) -> Result<Value, FnErr> {
        let sig = self.signature(name).map_err(FnErr::new)?.ok_or_else(|| FnErr { arg: None, msg: format!("The function {} is not available from the provider {}.", go_quote(name), go_quote(local)), unknown_function: true, refused: false })?;
        let params: Vec<&[u8]> = Fields(&sig).filter(|(n, _)| *n == 1).map(|(_, p)| p.bytes()).collect();
        let variadic = field(&sig, 2).map(|p| p.bytes());
        let ty = |m: &[u8], n: u32| field(m, n).and_then(|t| crate::json::Json::parse(t.str()).ok()).and_then(|j| Type::from_json(&j).ok()).unwrap_or(Type::Dyn);
        let ret = ty(field(&sig, 3).map_or(&[], |f| f.bytes()), 1);
        let named = |p: &[u8]| field(p, 1).map_or("", |f| f.str()).to_string();
        let names: Vec<String> = params.iter().map(|p| named(p)).collect();
        crate::diag::declare(&format!("provider::{local}::{name}"), &names, variadic.map(named).as_deref());
        if args.len() < params.len() || (args.len() > params.len() && variadic.is_none()) {
            return Err(miscounted(args.len(), params.len(), variadic.is_some()));
        }
        let mut msg = Msg::new().str(1, name);
        let mut marks = Marks::default();
        let mut unknown = false;
        for (i, a) in args.iter().enumerate() {
            let p = params.get(i).copied().or(variadic).unwrap_or(&[]);
            let flag = |n: u32| field(p, n).is_some_and(|f| f.int() != 0);
            marks |= a.deep_marks();
            let want = ty(p, 2);
            let v = a.unmark_deep().convert(&want).map_err(|e| FnErr::arg(i, e))?;
            if !v.wholly_known() && !flag(4) {
                unknown = true;
            } else if v.is_null() && !flag(3) {
                let name = names.get(i).cloned().unwrap_or_else(|| variadic.map(named).unwrap_or_default());
                return Err(FnErr::new(format!("argument {} cannot be null", go_quote(&name))));
            }
            msg = msg.value(2, &v, &want);
        }
        if unknown {
            return Ok(Value::unknown(ret).marked(marks));
        }
        let r = self.call("CallFunction", &msg.0).map_err(FnErr::new)?;
        if let Some(e) = field(&r, 2) {
            let e = e.bytes();
            let text = field(e, 1).map_or("", |f| f.str());
            return Err(match field(e, 2).and_then(|f| usize::try_from(f.int()).ok()) {
                Some(i) => FnErr::arg(i, text),
                None => FnErr::new(text),
            });
        }
        dynamic_value(field(&r, 1).map_or(&[], |f| f.bytes()), &ret).map(|v| v.marked(marks)).map_err(FnErr::new)
    }
}

fn miscounted(got: usize, want: usize, variadic: bool) -> FnErr {
    let which = if got < want { "not enough" } else { "too many" };
    FnErr::new(format!("{which} function arguments: expected {}{want}, got {got}", if variadic { "at least " } else { "" }))
}

// ---- Functions of the built-in provider ----

/// Each function of the built-in provider and the name of its only parameter.
const BUILTIN_FUNCTIONS: &[(&str, &str)] = &[("encode_expr", "value"), ("encode_tfvars", "value"), ("decode_tfvars", "src")];

pub(crate) fn builtin(name: &str, args: &[Value]) -> Option<Result<Value, FnErr>> {
    let f: fn(&Value) -> Result<Value, FnErr> = match name {
        "encode_expr" => |v| Ok(Value::str(encode(v))),
        "encode_tfvars" => encode_tfvars,
        "decode_tfvars" => decode_tfvars,
        _ => return None,
    };
    let [v] = args else { return Some(Err(miscounted(args.len(), 1, false))) };
    let marks = v.deep_marks();
    let mut plain = v.unmark_deep();
    if name == "decode_tfvars" {
        plain = match plain.convert(&Type::Str) {
            Ok(text) => text,
            Err(e) => return Some(Err(FnErr::arg(0, e))),
        };
    }
    // No parameter of these functions accepts null.
    if plain.is_null() {
        return Some(Err(FnErr::arg(0, "argument must not be null")));
    }
    if !plain.wholly_known() {
        let first = match &plain.ty {
            _ if name != "encode_expr" || !plain.never_null() => "",
            Type::Object(_) | Type::Map(_) => "{",
            Type::Tuple(_) | Type::List(_) | Type::Set(_) => "[",
            Type::Str => "\"",
            _ => "",
        };
        let ty = if name == "decode_tfvars" { Type::Dyn } else { Type::Str };
        return Some(Ok(Value::unknown(ty).refine(|r| drop(r.not_null().full_prefix(first))).marked(marks)));
    }
    Some(f(&plain).map(|v| v.marked(marks)))
}

/// A value as a formatted expression.
fn encode(v: &Value) -> String {
    let mut out = String::from("x = ");
    literal(v, &mut out);
    crate::fmt::format(&out)[4..].trim().to_string()
}

/// A value as an HCL expression, still without alignment.
pub fn literal(v: &Value, out: &mut String) {
    if v.is_null() {
        return out.push_str("null");
    }
    if let Some(s) = v.as_str() {
        return out.push_str(&quote(s));
    }
    if let Some(m) = v.entries() {
        if m.is_empty() {
            return out.push_str("{}");
        }
        out.push_str("{\n");
        for (k, x) in m {
            out.push_str(&if crate::hcl::valid_identifier(k) { k.to_string() } else { quote(k) });
            out.push_str(" = ");
            literal(x, out);
            out.push('\n');
        }
        return out.push('}');
    }
    if v.ty.is_primitive() {
        return out.push_str(&v.to_plain_json().compact());
    }
    out.push('[');
    for (i, x) in v.seq().iter().enumerate() {
        out.push_str(if i > 0 { ", " } else { "" });
        literal(x, out);
    }
    out.push(']');
}

/// A quoted string in which nothing is taken for a template.
fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    let mut it = s.chars().peekable();
    while let Some(c) = it.next() {
        match c {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '$' | '%' if it.peek() == Some(&'{') => out.extend([c, c]),
            c if c.is_control() => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn encode_tfvars(v: &Value) -> Result<Value, FnErr> {
    // The provider reports these as failures of the call, not of the argument.
    let m = v.entries().ok_or_else(|| FnErr::new("invalid value to encode: must be an object whose attribute names will become the encoded variable names"))?;
    let mut out = String::new();
    for (k, x) in m {
        if !crate::hcl::valid_identifier(k) {
            return Err(FnErr::new(format!("invalid variable name {}: must be a valid identifier, per Terraform's rules for input variable declarations", go_quote(k))));
        }
        out += &format!("{k} = ");
        literal(x, &mut out);
        out.push('\n');
    }
    Ok(Value::str(crate::fmt::format(&out)))
}

fn decode_tfvars(v: &Value) -> Result<Value, FnErr> {
    let s = v.as_str().unwrap_or("");
    let show = |what: &str, e: crate::hcl::SynErr| FnErr::new(format!("{what}: {}: {}; {}", crate::core::place(e.range), e.summary, e.detail));
    let b = crate::hcl::parse_body(crate::hcl::add_source("<decode_tfvars argument>", s)).map_err(|e| show("invalid tfvars syntax", e))?;
    if let Some(x) = b.blocks.first() {
        let why = crate::hcl::SynErr {
            summary: format!("Unexpected {} block", go_quote(&x.ty)),
            detail: "Blocks are not allowed here.".into(),
            range: x.ty_r,
        };
        return Err(show("invalid tfvars content", why));
    }
    let m = b.attrs.iter().map(|a| {
        let value = crate::eval::eval(&a.expr, &crate::config::Static).map_err(|mut e| {
            // Only the name that cannot be looked up is pointed at.
            let mut name = None;
            a.expr.refs(&mut |root, _, r| {
                if name.is_none() && r.start == e.range.start {
                    name = Some(r.start + root.len() as u32);
                }
            });
            if let Some(end) = name.filter(|_| e.summary == "Variables not allowed") {
                e.range.end = end;
            }
            show(&format!("invalid expression for variable {}", go_quote(&a.name)), e)
        })?;
        Ok((a.name.clone(), value))
    });
    Ok(Value::object(m.collect::<Result<BTreeMap<_, _>, FnErr>>()?))
}

// ---- Where ephemeral values may go ----

/// Reports an ephemeral value in an argument that would be saved; returns
/// whether there was one.
pub fn report_misplaced(core: &Core, v: &Value, s: &Block, body: &crate::hcl::Body, range: crate::hcl::Range, name: &str) -> bool {
    let Some(p) = misplaced(v, s) else { return false };
    let at = p.iter().fold(String::new(), |t, p| match p {
        PStep::Attr(n) => format!("{t}{}{n}", if t.is_empty() { "" } else { "." }),
        PStep::Index(k) => format!("{t}[{}]", k.as_str().map_or_else(|| k.to_plain_json().compact(), go_quote)),
    });
    let block = matches!(&p[..], [PStep::Attr(n)] | [PStep::Attr(n), PStep::Index(_)] if s.blocks.contains_key(n));
    let why = if block { "it is not an assignable attribute" } else { "it is not a write-only attribute and must be persisted to state" };
    core.report(Diag::error("Invalid use of ephemeral value", format!("Ephemeral values are not valid for {}, because {why}.", go_quote(&at))).at(crate::decode::locate(body, range, &p)).on(name));
    true
}

/// Finds an ephemeral value in a place whose content would be saved.
fn misplaced(v: &Value, s: &Block) -> Option<VPath> {
    fn attrs(v: &Value, all: &BTreeMap<Str, Attr>, path: &mut VPath) -> bool {
        all.iter().filter(|(_, a)| !a.write_only).any(|(k, a)| {
            let Some(x) = v.attr(k) else { return false };
            path.push(PStep::Attr(k.clone()));
            let hit = match &a.nested {
                _ if x.marks & EPHEMERAL != 0 => true,
                Some(n) if n.nesting == Nesting::Single => attrs(&x, &n.attrs, path),
                Some(n) => each(&x, path, |x, p| attrs(x, &n.attrs, p)),
                None => x.deep_marks() & EPHEMERAL != 0,
            };
            if !hit {
                path.pop();
            }
            hit
        })
    }
    fn each(v: &Value, path: &mut VPath, f: impl Fn(&Value, &mut VPath) -> bool) -> bool {
        let items: Vec<(Value, &Value)> = match v.entries() {
            Some(m) => m.iter().map(|(k, x)| (Value::str(k), x)).collect(),
            None => v.seq().iter().enumerate().map(|(i, x)| (Value::int(i as i64), x)).collect(),
        };
        items.into_iter().any(|(k, x)| {
            path.push(PStep::Index(k));
            let hit = x.marks & EPHEMERAL != 0 || f(x, path);
            if !hit {
                path.pop();
            }
            hit
        })
    }
    fn block(v: &Value, s: &Block, path: &mut VPath) -> bool {
        attrs(v, &s.attrs, path) || s.blocks.iter().any(|(k, b)| {
            let Some(x) = v.attr(k) else { return false };
            path.push(PStep::Attr(k.clone()));
            let hit = x.marks & EPHEMERAL != 0 || match b.nesting {
                Nesting::Single | Nesting::Group => block(&x, &b.block, path),
                _ => each(&x, path, |x, p| block(x, &b.block, p)),
            };
            if !hit {
                path.pop();
            }
            hit
        })
    }
    if v.deep_marks() & EPHEMERAL == 0 {
        return None;
    }
    let mut p = VPath::new();
    (v.marks & EPHEMERAL != 0 || block(v, s, &mut p)).then_some(p)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn values_are_encoded_like_upstream() {
        let o = |i: Vec<(&str, Value)>| Value::object(i.into_iter().map(|(k, v)| (k.into(), v)).collect());
        let e = |v: &Value| builtin("encode_expr", std::slice::from_ref(v)).unwrap().map(|v| v.as_str().unwrap().to_string()).ok().unwrap();
        assert_eq!(e(&Value::str("hel${lo\n%{x}\\")), "\"hel$${lo\\n%%{x}\\\\\"");
        assert_eq!(e(&o(vec![("number", Value::int(5)), ("string", Value::str("..."))])), "{\n  number = 5\n  string = \"...\"\n}");
        assert_eq!(e(&Value::tuple(vec![Value::int(5), Value::str("...")])), "[5, \"...\"]");
        assert_eq!(e(&o(vec![])), "{}");
        let v = o(vec![("a", Value::int(1)), ("long", o(vec![("x y", Value::bool(true))]))]);
        let t = encode_tfvars(&v).ok().unwrap();
        assert_eq!(t.as_str(), Some("a = 1\nlong = {\n  \"x y\" = true\n}\n"));
        assert!(decode_tfvars(&t).ok().unwrap().raw_eq(&v));
    }
}
