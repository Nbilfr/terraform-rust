//! Made-up provider answers for `terraform test`, and the names test files
//! may refer to.

use crate::config::{ProviderConf, Validation};
use crate::core::Core;
use crate::diag::Diag;
use crate::eval::{FnErr, Res, Scope};
use crate::funcs::Env;
use crate::graph::ProvRef;
use crate::hcl::{Range, Step, SynErr};
use crate::provider::PDiag;
use crate::render::PStep;
use crate::schema::{Attr, Block, NestedAttrs, Nesting};
use crate::state::{Addr, Key, ModPath, Target};
use crate::value::{go_quote, Str, Type, Value, V};
use std::collections::BTreeMap;
use std::sync::Arc;

/// What a mock or an override applies to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Module,
    Resource,
    Data,
    Ephemeral,
}

impl Kind {
    /// The attribute holding the values, and the block's name.
    pub fn words(self) -> (&'static str, &'static str) {
        match self {
            Kind::Module => ("outputs", "override_module"),
            Kind::Resource => ("values", "override_resource"),
            Kind::Data => ("values", "override_data"),
            Kind::Ephemeral => ("values", "override_ephemeral"),
        }
    }
}

/// Values to use wherever a provider would have computed something.
#[derive(Clone, Debug, Default)]
pub struct Fill {
    pub values: Option<Value>,
    /// Use them while planning already, instead of unknown values.
    pub plan: bool,
    pub range: Range,
}

/// Answers of a mocked provider by kind and type name. Types not listed get
/// generated values.
#[derive(Clone, Debug, Default)]
pub struct Mock {
    pub items: BTreeMap<(Kind, Str), Fill>,
}

#[derive(Clone, Debug)]
pub struct Overriding {
    pub kind: Kind,
    pub target: Target,
    pub fill: Fill,
    /// Set for overrides that belong to one mocked provider.
    pub provider: Option<(Str, Option<Str>)>,
}

/// Everything a test changes about how the configuration is evaluated.
#[derive(Clone, Default)]
pub struct Mocks {
    /// Mocked provider configurations of the root module.
    pub providers: BTreeMap<(Str, Option<Str>), Arc<Mock>>,
    pub overrides: Vec<Overriding>,
    pub names: Names,
}

impl Mocks {
    /// Whether the resources of a module instance are left out entirely.
    pub fn hides(&self, path: &ModPath) -> bool {
        self.overrides.iter().any(|o| o.kind == Kind::Module && o.target.covers(&Addr { module: path.clone(), res: nothing(), key: Key::None }))
    }

    /// The value of an output of an overridden module.
    pub fn output(&self, path: &ModPath, name: &str) -> Option<Value> {
        let hit = |o: &&Overriding| o.kind == Kind::Module && o.target.module.len() == path.len() && o.target.covers(&Addr { module: path.clone(), res: nothing(), key: Key::None });
        // The target with an instance key wins over the one without.
        let o = self.overrides.iter().filter(hit).max_by_key(|o| o.target.module_keyed)?;
        Some(o.fill.values.as_ref().and_then(|v| v.attr(name)).unwrap_or(Value::null(Type::Dyn)))
    }

    pub fn fill(&self, kind: Kind, a: &Addr, p: &ProvRef) -> Option<&Fill> {
        let hit = |o: &&Overriding| {
            o.kind == kind && o.target.module.len() == a.module.len() && o.target.res.is_some() && o.target.covers(a)
                && o.provider.as_ref().is_none_or(|k| p.module == 0 && *k == p.key)
        };
        let keyed = |o: &&Overriding| (o.target.res.as_ref().is_some_and(|r| r.1.is_some()), o.provider.is_none());
        self.overrides.iter().filter(hit).max_by_key(keyed).map(|o| &o.fill)
    }
}

fn nothing() -> crate::config::ResKey {
    crate::config::ResKey { data: false, ty: "".into(), name: "".into() }
}

// ---- Names in test files ----

/// The results of earlier runs and the variables a test file can use.
#[derive(Clone, Default)]
pub struct Names {
    /// Outputs by run; `None` until the run has finished.
    pub runs: BTreeMap<Str, Option<Value>>,
    pub vars: BTreeMap<Str, Value>,
    pub now: i64,
}

impl Names {
    pub fn run(&self, steps: &[Step], r: Range) -> Res<(Value, usize)> {
        let bad = |s: &str, d: String| Err(SynErr { summary: s.into(), detail: d, range: r });
        let Some(Step::Attr(n, _)) = steps.first() else {
            return bad("Invalid reference", "The \"run\" object cannot be accessed directly. Instead, access one of its attributes.".into());
        };
        match self.runs.get(n) {
            None => bad("Reference to unknown run block", format!("The run block {} does not exist within this test file.", go_quote(n))),
            Some(None) => bad("Reference to unavailable run block", format!("The run block {} has not executed yet. You can only reference previously executed run blocks.", go_quote(n))),
            Some(Some(v)) => Ok((v.clone(), 1)),
        }
    }
}

impl Scope for Names {
    fn resolve(&self, root: &Str, steps: &[Step], r: Range) -> Res<(Value, usize)> {
        let bad = |s: &str, d: String| Err(SynErr { summary: s.into(), detail: d, range: r });
        match (&**root, steps.first()) {
            ("run", _) => {
                let (v, n) = self.run(steps, r)?;
                // Only a plan can leave results open, which nothing before
                // the next apply could make use of.
                let at = crate::eval::walk(v.clone(), &steps[n..], r)?;
                if !at.wholly_known() {
                    let name = match &steps[0] { Step::Attr(n, _) => n.to_string(), Step::Index(..) => String::new() };
                    let full = steps.iter().fold("run".to_string(), |t, s| match s {
                        Step::Attr(a, _) => format!("{t}.{a}"),
                        Step::Index(k, _) => format!("{t}[{}]", k.to_plain_json().compact()),
                    });
                    return bad("Reference to unknown value", format!("The value for {full} is unknown. Run block {} is executing a \"plan\" operation, and the specified output value is only known after apply.", go_quote(&name)));
                }
                Ok((v, n))
            }
            ("var", Some(Step::Attr(n, _))) => match self.vars.get(n) {
                Some(v) => Ok((v.clone(), 1)),
                None => bad("Reference to unavailable variable", format!("The input variable {} does not exist within this test file.", go_quote(n))),
            },
            _ => bad("Invalid reference", "You can only reference run blocks and variables from within Terraform Test files.".into()),
        }
    }

    fn call(&self, name: &str, args: &[Value]) -> Result<Value, FnErr> {
        let env = Env { base_dir: std::path::PathBuf::new(), plan_time: self.now, pure_only: false };
        crate::core::call(name, args, &env, self)
    }
}

// ---- Filling in values ----

fn problem(d: String, path: &[PStep]) -> PDiag {
    PDiag { diag: Diag::error("Failed to compute attribute", d), path: path.to_vec() }
}

struct Filler<'a> {
    fill: Option<&'a Fill>,
    /// Replace with unknown values rather than with real ones.
    unknown: bool,
    /// Whether nulls or unknowns are what gets replaced.
    nulls: bool,
    diags: Vec<PDiag>,
}

impl Filler<'_> {
    fn open(&self, v: &Value) -> bool {
        if self.nulls { v.is_null() } else { !v.is_known() }
    }

    fn block(&mut self, v: &Value, s: &Block, given: Option<&Value>, path: &mut Vec<PStep>) -> Value {
        let (Some(m), true) = (v.entries(), v.is_known()) else { return v.clone() };
        let out = m.iter().map(|(k, x)| {
            path.push(PStep::Attr(k.clone()));
            let g = given.and_then(|g| g.entries()).and_then(|m| m.get(k));
            let n = match (s.attrs.get(k), s.blocks.get(k)) {
                (Some(a), _) => self.attr(x, a, g, path),
                (_, Some(b)) => match b.nesting {
                    Nesting::Single | Nesting::Group => self.block(x, &b.block, g, path),
                    _ => self.each(x, path, &mut |me, x, p| me.block(x, &b.block, g, p)),
                },
                _ => x.clone(),
            };
            path.pop();
            (k.clone(), n)
        }).collect();
        Value::object(out).marked(v.marks)
    }

    fn each(&mut self, v: &Value, path: &mut Vec<PStep>, f: &mut dyn FnMut(&mut Self, &Value, &mut Vec<PStep>) -> Value) -> Value {
        match &v.v {
            V::Seq(s) => {
                let items = s.iter().enumerate().map(|(i, x)| {
                    path.push(PStep::Index(Value::int(i as i64)));
                    let n = f(self, x, path);
                    path.pop();
                    n
                }).collect();
                match &v.ty {
                    Type::Set(t) => Value::set((**t).clone(), items),
                    Type::Tuple(_) => Value::tuple(items),
                    t => Value::new(t.clone(), V::Seq(Arc::new(items))),
                }.marked(v.marks)
            }
            V::Map(m) => {
                let items = m.iter().map(|(k, x)| {
                    path.push(PStep::Index(Value::str(k)));
                    let n = f(self, x, path);
                    path.pop();
                    (k.clone(), n)
                }).collect();
                Value::new(v.ty.clone(), V::Map(Arc::new(items))).marked(v.marks)
            }
            _ => v.clone(),
        }
    }

    fn attr(&mut self, v: &Value, a: &Attr, given: Option<&Value>, path: &mut Vec<PStep>) -> Value {
        if a.write_only {
            return Value::null(a.ty.clone());
        }
        let v = match &a.nested {
            Some(n) if !v.is_null() && v.is_known() => match n.nesting {
                Nesting::Single | Nesting::Group => self.nested(v, n, given, path),
                _ => self.each(v, path, &mut |me, x, p| me.nested(x, n, given, p)),
            },
            _ => v.clone(),
        };
        if !a.computed || !self.open(&v) {
            return v;
        }
        if self.unknown {
            return Value::unknown(a.ty.clone());
        }
        match given {
            Some(g) => match fill_attr(g, a) {
                Ok(v) => v,
                Err(m) => {
                    let at = self.fill.map_or(String::new(), |f| crate::core::place(f.range));
                    self.diags.push(problem(format!("Terraform could not compute a value for the target type {} with the mocked data defined at {at} with the attribute {}: {m}.", a.ty.friendly(), go_quote(&dotted(path))), path));
                    generate(a)
                }
            },
            None => generate(a),
        }
    }

    fn nested(&mut self, v: &Value, n: &NestedAttrs, given: Option<&Value>, path: &mut Vec<PStep>) -> Value {
        let (Some(m), true) = (v.entries(), v.is_known()) else { return v.clone() };
        let out = m.iter().map(|(k, x)| {
            let Some(a) = n.attrs.get(k) else { return (k.clone(), x.clone()) };
            path.push(PStep::Attr(k.clone()));
            let r = self.attr(x, a, given.and_then(|g| g.entries()).and_then(|m| m.get(k)), path);
            path.pop();
            (k.clone(), r)
        }).collect();
        Value::object(out).marked(v.marks)
    }
}

fn dotted(path: &[PStep]) -> String {
    path.iter().fold(String::new(), |t, s| match s {
        PStep::Attr(a) if t.is_empty() => a.to_string(),
        PStep::Attr(a) => format!("{t}.{a}"),
        PStep::Index(k) => format!("{t}[{}]", k.to_plain_json().compact()),
    })
}

fn populate(v: &Value, s: &Block, fill: Option<&Fill>, unknown: bool, nulls: bool) -> (Option<Value>, Vec<PDiag>) {
    let mut f = Filler { fill, unknown, nulls, diags: Vec::new() };
    let given = fill.and_then(|f| f.values.as_ref());
    if let Some(g) = given.filter(|g| !matches!(g.ty, Type::Object(_))) {
        let mut d = Diag::error("Invalid replacement value", format!("The requested replacement value must be an object type, but was {}.", g.ty.friendly()));
        d.range = fill.map(|f| f.range);
        return (None, vec![PDiag { diag: d, path: Vec::new() }]);
    }
    let out = f.block(v, s, given, &mut Vec::new());
    match out.convert(&s.ty()) {
        Ok(v) if f.diags.is_empty() => (Some(v), f.diags),
        Ok(_) => (None, f.diags),
        Err(m) => {
            f.diags.push(problem(format!("The generated object does not fit the schema: {m}."), &[]));
            (None, f.diags)
        }
    }
}

/// The planned state of an object that is about to be created.
pub fn planned(proposed: &Value, s: &Block, fill: Option<&Fill>) -> (Option<Value>, Vec<PDiag>) {
    populate(proposed, s, fill, !fill.is_some_and(|f| f.plan), true)
}

/// The state of a created object.
pub fn applied(planned: &Value, s: &Block, fill: Option<&Fill>) -> (Option<Value>, Vec<PDiag>) {
    populate(planned, s, fill, false, false)
}

/// The result of reading something described by `config`.
pub fn read(config: &Value, s: &Block, fill: Option<&Fill>) -> (Option<Value>, Vec<PDiag>) {
    populate(config, s, fill, false, true)
}

fn generate(a: &Attr) -> Value {
    match &a.nested {
        Some(n) if matches!(n.nesting, Nesting::Single | Nesting::Group) => Value::object(n.attrs.iter().map(|(k, a)| (k.clone(), generate(a))).collect()),
        _ => generate_type(&a.ty),
    }
}

fn generate_type(t: &Type) -> Value {
    match t {
        Type::Str => Value::str(random(8)),
        Type::Num => Value::int(0),
        Type::Bool => Value::bool(false),
        Type::List(e) => Value::list((**e).clone(), Vec::new()),
        Type::Set(e) => Value::set((**e).clone(), Vec::new()),
        Type::Map(e) => Value::map((**e).clone(), BTreeMap::new()),
        Type::Object(o) => Value::object(o.attrs.iter().map(|(k, t)| (k.clone(), generate_type(t))).collect()),
        Type::Tuple(ts) => Value::tuple(ts.iter().map(generate_type).collect()),
        Type::Dyn => Value::null(Type::Dyn),
    }
}

fn random(n: usize) -> String {
    const CHARS: &[u8] = b"abcdefghijklmnopqrstuvwxyz0123456789";
    let mut b = vec![0u8; n];
    // Without a source of randomness the text is still a valid stand-in.
    let _ = getrandom::getrandom(&mut b);
    b.iter().map(|x| CHARS[*x as usize % CHARS.len()] as char).collect()
}

fn fill_attr(v: &Value, a: &Attr) -> Result<Value, String> {
    let Some(n) = &a.nested else { return fill_type(v, &a.ty) };
    let Type::Object(_) = v.ty else { return Err(format!("incompatible types; expected object type, found {}", v.ty.friendly())) };
    if !matches!(n.nesting, Nesting::Single | Nesting::Group) {
        return Ok(generate_type(&a.ty));
    }
    let given = v.entries();
    n.attrs.iter().map(|(k, a)| Ok((k.clone(), match given.and_then(|m| m.get(k)) {
        Some(x) => fill_attr(x, a).map_err(|e| format!(".{k}: {e}"))?,
        None => generate(a),
    }))).collect::<Result<_, String>>().map(Value::object)
}

/// Converts a given value, making up whatever object attributes it lacks.
fn fill_type(v: &Value, t: &Type) -> Result<Value, String> {
    let bad = || format!("incompatible types; expected {}, found {}", t.friendly(), v.ty.friendly());
    if v.is_null() || !v.is_known() {
        return v.convert(t);
    }
    match t {
        Type::Object(o) => {
            let m = v.entries().ok_or_else(bad)?;
            o.attrs.iter().map(|(k, t)| Ok((k.clone(), match m.get(k) {
                Some(x) => fill_type(x, t)?,
                None => generate_type(t),
            }))).collect::<Result<_, String>>().map(Value::object)
        }
        Type::List(e) | Type::Set(e) if matches!(**e, Type::Object(_)) => {
            if v.entries().is_some() || v.ty.is_primitive() {
                return Err(bad());
            }
            let items = v.seq().iter().map(|x| fill_type(x, e)).collect::<Result<Vec<_>, _>>()?;
            Ok(if matches!(t, Type::Set(_)) { Value::set((**e).clone(), items) } else { Value::list((**e).clone(), items) })
        }
        Type::Map(e) if matches!(**e, Type::Object(_)) => {
            let m = v.entries().ok_or_else(bad)?;
            Ok(Value::map((**e).clone(), m.iter().map(|(k, x)| Ok((k.clone(), fill_type(x, e)?))).collect::<Result<_, String>>()?))
        }
        _ => v.convert(t),
    }
}

// ---- Test-only parts of the core ----

impl Core {
    /// Puts the provider configurations of a test file in place.
    pub fn conf_of(&self, r: &ProvRef) -> (Option<&ProviderConf>, Option<Arc<Mock>>) {
        let mock = if r.module == 0 { self.mocks.providers.get(&r.key).cloned() } else { None };
        (self.cfg.modules[r.module].providers.get(&r.key), mock)
    }

    /// Whether one assertion holds; problems are reported.
    pub fn assert(&self, c: &Validation, verbose: bool) -> Outcome {
        let (path, rep) = (Vec::new(), crate::core::Rep::default());
        let s = self.scope(0, &path, &rep).in_test();
        let mut eph = Vec::new();
        for e in [&c.cond, &c.message] {
            e.refs(&mut |root, _, r| if &**root == "ephemeral" { eph.push(r) });
        }
        if !eph.is_empty() {
            for r in eph {
                self.report(Diag::error("Ephemeral resources cannot be asserted", "Ephemeral resources are closed when the test is finished, and are not available within the test context for assertions.").at(r));
            }
            return Outcome::Error;
        }
        let Ok(msg) = self.eval(&c.message, &s) else { return Outcome::Error };
        let msg = self.wording(Ok(msg));
        let Ok(v) = self.eval(&c.cond, &s) else { return Outcome::Error };
        let bad = |title: &str, d: &str| {
            let mut d = Diag::error(title, d).at(c.cond.r);
            d.values = s.facts(&c.cond, None);
            self.report(d);
            Outcome::Error
        };
        if !v.is_known() {
            return bad("Unknown condition value", "Condition expression could not be evaluated at this time. This means you have executed a `run` block with `command = plan` and one of the values your condition depended on is not known until after the plan has been applied. Either remove this value from your condition, or execute an `apply` command from this `run` block. Alternatively, if there is an override for this value, you can make it available during the plan phase by setting `override_during = plan` in the `override_` block.");
        }
        if v.is_null() {
            return bad("Invalid condition run", "Condition expression must return either true or false, not null.");
        }
        let v = match v.convert(&Type::Bool) {
            Ok(v) => v,
            Err(m) => return bad("Invalid condition run", &format!("Invalid condition run value: {m}.")),
        };
        if v.as_bool() == Some(true) {
            return Outcome::Pass;
        }
        let mut d = Diag::error("Test assertion failed", msg).at(c.cond.r);
        d.values = s.facts(&c.cond, None);
        d.compared = Some(Box::new(compare(self, c, &s, verbose)));
        self.report(d);
        Outcome::Fail
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Outcome {
    Pending,
    Skip,
    Pass,
    Fail,
    Error,
}

impl Outcome {
    pub fn name(self) -> &'static str {
        ["pending", "skip", "pass", "fail", "error"][self as usize]
    }
}

fn compare(core: &Core, c: &Validation, s: &crate::core::At, verbose: bool) -> crate::diag::Compared {
    let none = crate::diag::Compared { sides: None, warning: false, verbose };
    let crate::hcl::Ek::Bin(_, a, b) = &c.cond.k else { return none };
    let _ = core;
    match (crate::eval::eval(a, s), crate::eval::eval(b, s)) {
        (Ok(a), Ok(b)) => crate::diag::Compared { warning: a.ty != b.ty, sides: Some((shown(&a), shown(&b))), verbose },
        _ => none,
    }
}

/// A value as JSON, with secrets and unknown parts replaced by a note.
fn shown(v: &Value) -> String {
    fn hide(v: &Value) -> Value {
        use crate::value::{EPHEMERAL, SENSITIVE};
        if v.marks & SENSITIVE != 0 {
            return Value::str("(sensitive value)");
        }
        if v.marks & EPHEMERAL != 0 {
            return Value::str("(ephemeral value)");
        }
        match &v.v {
            V::Unknown(_) => Value::str("(known after apply)"),
            V::Seq(s) => Value::tuple(s.iter().map(hide).collect()),
            V::Map(m) => Value::object(m.iter().map(|(k, x)| (k.clone(), hide(x))).collect()),
            _ => v.clone(),
        }
    }
    hide(v).to_plain_json().pretty(2)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn attr(ty: Type, computed: bool) -> Attr {
        Attr { ty, nested: None, required: false, optional: true, computed, sensitive: false, write_only: false, deprecated: None }
    }

    fn schema() -> Block {
        let attrs = [("id", attr(Type::Str, true)), ("size", attr(Type::Num, true)), ("name", attr(Type::Str, false))];
        Block { attrs: attrs.into_iter().map(|(k, a)| (k.into(), a)).collect(), ..Block::default() }
    }

    #[test]
    fn computed_values_are_filled_in_when_due() {
        let s = schema();
        let fill = Fill { values: Some(Value::object([("id".into(), Value::str("x"))].into())), ..Fill::default() };
        let p = planned(&s.empty(), &s, Some(&fill)).0.unwrap();
        assert!(!p.attr("id").unwrap().is_known() && p.attr("name").unwrap().is_null());
        let a = applied(&p, &s, Some(&fill)).0.unwrap();
        assert_eq!(a.attr("id").unwrap().as_str(), Some("x"));
        assert_eq!(a.attr("size").unwrap().as_num().and_then(|n| n.to_i64()), Some(0));
        let early = Fill { plan: true, ..fill };
        assert_eq!(planned(&s.empty(), &s, Some(&early)).0.unwrap().attr("id").unwrap().as_str(), Some("x"));
        let wrong = Fill { values: Some(Value::object([("size".into(), Value::str("big"))].into())), plan: true, ..Fill::default() };
        assert_eq!(planned(&s.empty(), &s, Some(&wrong)).1.len(), 1);
        assert_eq!(random(8).len(), 8);
    }
}
