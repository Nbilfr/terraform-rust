//! Terraform's value and type system (the equivalent of go-cty): typed nulls,
//! unknown values, sensitivity marks, conversion and unification.

use crate::json::Json;
use crate::num::Num;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex, PoisonError};

pub type Str = Arc<str>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Type {
    /// Type not yet known, or "any" in a constraint.
    Dyn,
    Bool,
    Num,
    Str,
    List(Arc<Type>),
    Set(Arc<Type>),
    Map(Arc<Type>),
    Tuple(Arc<Vec<Type>>),
    Object(Arc<ObjType>),
}

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct ObjType {
    pub attrs: BTreeMap<Str, Type>,
    /// Attributes that conversion may fill with null when absent.
    pub optional: BTreeSet<Str>,
}

pub const SENSITIVE: Marks = Marks(1);
pub const EPHEMERAL: Marks = Marks(2);

/// Why something is deprecated, and the address it was taken from.
pub type Deprecation = (Arc<str>, Arc<str>);

/// The marks on a value: flags in the low byte, and above them the number of
/// a set of deprecations, so that values stay small and cheap to copy.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Marks(pub u32);

/// Every distinct set of deprecations met so far; number `n` is at `n - 1`.
static SETS: Mutex<Vec<Vec<Deprecation>>> = Mutex::new(Vec::new());

fn intern(set: Vec<Deprecation>) -> u32 {
    let mut all = SETS.lock().unwrap_or_else(PoisonError::into_inner);
    let n = all.iter().position(|s| *s == set).unwrap_or_else(|| {
        all.push(set);
        all.len() - 1
    });
    (n as u32 + 1) << 8
}

impl Marks {
    pub fn deprecated(why: &str, origin: &str) -> Marks {
        Marks(intern(vec![(why.into(), origin.into())]))
    }

    pub fn deprecations(self) -> Vec<Deprecation> {
        match (self.0 >> 8) as usize {
            0 => Vec::new(),
            n => SETS.lock().unwrap_or_else(PoisonError::into_inner)[n - 1].clone(),
        }
    }

    pub fn flags(self) -> Marks {
        Marks(self.0 & 0xff)
    }
}

impl std::ops::BitOr for Marks {
    type Output = Marks;
    fn bitor(self, o: Marks) -> Marks {
        let (a, b) = (self.0 & !0xff, o.0 & !0xff);
        let set = if a == b || b == 0 {
            a
        } else if a == 0 {
            b
        } else {
            // In the order met: warnings come out in the order of the marks.
            let mut all = self.deprecations();
            for d in o.deprecations() {
                if !all.contains(&d) {
                    all.push(d);
                }
            }
            intern(all)
        };
        Marks(set | ((self.0 | o.0) & 0xff))
    }
}

impl std::ops::BitOrAssign for Marks {
    fn bitor_assign(&mut self, o: Marks) {
        *self = *self | o;
    }
}

impl std::ops::BitAnd for Marks {
    type Output = Marks;
    fn bitand(self, o: Marks) -> Marks {
        Marks(self.0 & o.0)
    }
}

impl std::ops::BitAndAssign for Marks {
    fn bitand_assign(&mut self, o: Marks) {
        self.0 &= o.0;
    }
}

impl std::ops::Not for Marks {
    type Output = Marks;
    fn not(self) -> Marks {
        Marks(!self.0)
    }
}

impl PartialEq<u32> for Marks {
    fn eq(&self, o: &u32) -> bool {
        self.0 == *o
    }
}

#[derive(Clone, Debug)]
pub struct Value {
    pub ty: Type,
    pub v: V,
    /// Marks on this value itself; nested values carry their own.
    pub marks: Marks,
}

#[derive(Clone, Debug)]
pub enum V {
    Null,
    /// With whatever is known about the value already.
    Unknown(Option<Arc<crate::refine::Refine>>),
    Bool(bool),
    Num(Num),
    Str(Str),
    /// Elements of a list, set or tuple. Sets are kept sorted and distinct.
    Seq(Arc<Vec<Value>>),
    /// Elements of a map or object.
    Map(Arc<BTreeMap<Str, Value>>),
}

impl Type {
    pub fn list(t: Type) -> Type {
        Type::List(Arc::new(t))
    }

    pub fn set(t: Type) -> Type {
        Type::Set(Arc::new(t))
    }

    pub fn map(t: Type) -> Type {
        Type::Map(Arc::new(t))
    }

    pub fn object(attrs: BTreeMap<Str, Type>) -> Type {
        Type::Object(Arc::new(ObjType { attrs, optional: BTreeSet::new() }))
    }

    pub fn object_with(attrs: BTreeMap<Str, Type>, optional: BTreeSet<Str>) -> Type {
        Type::Object(Arc::new(ObjType { attrs, optional }))
    }

    pub fn is_primitive(&self) -> bool {
        matches!(self, Type::Bool | Type::Num | Type::Str)
    }

    pub fn elem(&self) -> Option<&Type> {
        match self {
            Type::List(t) | Type::Set(t) | Type::Map(t) => Some(t),
            _ => None,
        }
    }

    pub fn has_dyn(&self) -> bool {
        match self {
            Type::Dyn => true,
            Type::List(t) | Type::Set(t) | Type::Map(t) => t.has_dyn(),
            Type::Tuple(ts) => ts.iter().any(Type::has_dyn),
            Type::Object(o) => o.attrs.values().any(Type::has_dyn),
            _ => false,
        }
    }

    /// Name used in user-facing error messages.
    pub fn friendly(&self) -> String {
        if let Some(p) = crate::stack::validate::provider_of_type(self) {
            return format!("configuration for {p} provider");
        }
        match self {
            Type::Dyn => "dynamic".into(),
            Type::Bool => "bool".into(),
            Type::Num => "number".into(),
            Type::Str => "string".into(),
            Type::List(t) => format!("list of {}", t.friendly_elem()),
            Type::Set(t) => format!("set of {}", t.friendly_elem()),
            Type::Map(t) => format!("map of {}", t.friendly_elem()),
            Type::Tuple(_) => "tuple".into(),
            Type::Object(_) => "object".into(),
        }
    }

    fn friendly_elem(&self) -> String {
        if *self == Type::Dyn { "any single type".into() } else { self.friendly() }
    }

    pub fn to_json(&self) -> Json {
        let pair = |k: &str, v| Json::Arr(vec![Json::str(k), v]);
        match self {
            Type::Dyn => Json::str("dynamic"),
            Type::Bool | Type::Num | Type::Str => Json::Str(self.friendly()),
            Type::List(t) => pair("list", t.to_json()),
            Type::Set(t) => pair("set", t.to_json()),
            Type::Map(t) => pair("map", t.to_json()),
            Type::Tuple(ts) => pair("tuple", Json::Arr(ts.iter().map(Type::to_json).collect())),
            Type::Object(o) => {
                let attrs = o.attrs.iter().map(|(k, t)| (k.to_string(), t.to_json())).collect();
                let mut out = vec![Json::str("object"), Json::Obj(attrs)];
                if !o.optional.is_empty() {
                    out.push(Json::Arr(o.optional.iter().map(|s| Json::str(&**s)).collect()));
                }
                Json::Arr(out)
            }
        }
    }

    pub fn from_json(j: &Json) -> Result<Type, String> {
        if let Some(s) = j.as_str() {
            return Ok(match s {
                "dynamic" => Type::Dyn,
                "bool" => Type::Bool,
                "number" => Type::Num,
                "string" => Type::Str,
                _ => return Err(format!("invalid primitive type name {s:?}")),
            });
        }
        let a = j.as_arr();
        let (Some(kind), Some(arg)) = (a.first().and_then(Json::as_str), a.get(1)) else {
            return Err("invalid type description".into());
        };
        Ok(match kind {
            "list" => Type::list(Type::from_json(arg)?),
            "set" => Type::set(Type::from_json(arg)?),
            "map" => Type::map(Type::from_json(arg)?),
            "tuple" => {
                Type::Tuple(Arc::new(arg.as_arr().iter().map(Type::from_json).collect::<Result<_, _>>()?))
            }
            "object" => {
                let mut attrs = BTreeMap::new();
                for (k, t) in arg.as_obj() {
                    attrs.insert(k.as_str().into(), Type::from_json(t)?);
                }
                let optional = a.get(2).map(Json::as_arr).unwrap_or(&[]);
                let optional = optional.iter().filter_map(Json::as_str).map(Into::into).collect();
                Type::Object(Arc::new(ObjType { attrs, optional }))
            }
            _ => return Err(format!("invalid complex type kind {kind:?}")),
        })
    }
}

impl Value {
    pub fn new(ty: Type, v: V) -> Value {
        Value { ty, v, marks: Marks::default() }
    }

    pub fn null(ty: Type) -> Value {
        Value::new(ty, V::Null)
    }

    pub fn unknown(ty: Type) -> Value {
        Value::new(ty, V::Unknown(None))
    }

    pub fn str(s: impl AsRef<str>) -> Value {
        Value::new(Type::Str, V::Str(s.as_ref().into()))
    }

    pub fn bool(b: bool) -> Value {
        Value::new(Type::Bool, V::Bool(b))
    }

    pub fn num(n: Num) -> Value {
        Value::new(Type::Num, V::Num(n))
    }

    pub fn int(i: i64) -> Value {
        Value::num(Num::Int(i))
    }

    pub fn tuple(vals: Vec<Value>) -> Value {
        let ty = Type::Tuple(Arc::new(vals.iter().map(|v| v.ty.clone()).collect()));
        Value::new(ty, V::Seq(Arc::new(vals)))
    }

    pub fn object(m: BTreeMap<Str, Value>) -> Value {
        let ty = Type::object(m.iter().map(|(k, v)| (k.clone(), v.ty.clone())).collect());
        Value::new(ty, V::Map(Arc::new(m)))
    }

    pub fn list(ety: Type, vals: Vec<Value>) -> Value {
        Value::new(Type::list(ety), V::Seq(Arc::new(vals)))
    }

    pub fn map(ety: Type, m: BTreeMap<Str, Value>) -> Value {
        Value::new(Type::map(ety), V::Map(Arc::new(m)))
    }

    /// Builds a set. Marks cannot live inside a set, so they move to the set.
    pub fn set(ety: Type, vals: Vec<Value>) -> Value {
        let mut marks = Marks::default();
        let mut vals: Vec<Value> = vals
            .into_iter()
            .map(|v| {
                marks |= v.deep_marks();
                v.unmark_deep()
            })
            .collect();
        vals.sort_by(set_cmp);
        // Two unknowns may turn out to be different, so they never merge.
        vals.dedup_by(|a, b| a.wholly_known() && a.raw_eq(b));
        Value { ty: Type::set(ety), v: V::Seq(Arc::new(vals)), marks }
    }

    pub fn is_null(&self) -> bool {
        matches!(self.v, V::Null)
    }

    pub fn is_known(&self) -> bool {
        !matches!(self.v, V::Unknown(_))
    }

    pub fn wholly_known(&self) -> bool {
        match &self.v {
            V::Unknown(_) => false,
            V::Seq(s) => s.iter().all(Value::wholly_known),
            V::Map(m) => m.values().all(Value::wholly_known),
            _ => true,
        }
    }

    pub fn marked(mut self, marks: Marks) -> Value {
        self.marks |= marks;
        self
    }

    pub fn deep_marks(&self) -> Marks {
        self.marks
            | match &self.v {
                V::Seq(s) => s.iter().fold(Marks::default(), |m, v| m | v.deep_marks()),
                V::Map(o) => o.values().fold(Marks::default(), |m, v| m | v.deep_marks()),
                _ => Marks::default(),
            }
    }

    /// The same value without deprecation marks, at this level or all through.
    pub fn undeprecated(mut self, deep: bool) -> Value {
        self.marks = self.marks.flags();
        if deep && self.deep_marks().0 > 0xff {
            self.v = match &self.v {
                V::Seq(s) => V::Seq(Arc::new(s.iter().map(|v| v.clone().undeprecated(true)).collect())),
                V::Map(m) => V::Map(Arc::new(m.iter().map(|(k, v)| (k.clone(), v.clone().undeprecated(true))).collect())),
                v => v.clone(),
            };
        }
        self
    }

    pub fn unmark_deep(&self) -> Value {
        if self.deep_marks() == 0 {
            return self.clone();
        }
        let v = match &self.v {
            V::Seq(s) => V::Seq(Arc::new(s.iter().map(Value::unmark_deep).collect())),
            V::Map(m) => {
                V::Map(Arc::new(m.iter().map(|(k, v)| (k.clone(), v.unmark_deep())).collect()))
            }
            v => v.clone(),
        };
        Value::new(self.ty.clone(), v)
    }

    /// The same value with each member replaced, named by key or index.
    pub fn map_members(self, f: &mut dyn FnMut(&str, &Value) -> Value) -> Value {
        let v = match &self.v {
            V::Map(m) => V::Map(Arc::new(m.iter().map(|(k, x)| (k.clone(), f(k, x))).collect())),
            V::Seq(s) => V::Seq(Arc::new(s.iter().enumerate().map(|(i, x)| f(&i.to_string(), x)).collect())),
            _ => return self,
        };
        Value { v, ..self }
    }

    pub fn as_str(&self) -> Option<&str> {
        match &self.v {
            V::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self.v {
            V::Bool(b) => Some(b),
            _ => None,
        }
    }

    pub fn as_num(&self) -> Option<&Num> {
        match &self.v {
            V::Num(n) => Some(n),
            _ => None,
        }
    }

    pub fn seq(&self) -> &[Value] {
        match &self.v {
            V::Seq(s) => s,
            _ => &[],
        }
    }

    pub fn entries(&self) -> Option<&BTreeMap<Str, Value>> {
        match &self.v {
            V::Map(m) => Some(m),
            _ => None,
        }
    }

    /// Attribute of an object, propagating null and unknown from the object.
    pub fn attr(&self, name: &str) -> Option<Value> {
        let Type::Object(o) = &self.ty else { return None };
        let ty = o.attrs.get(name)?;
        Some(match &self.v {
            V::Map(m) => m.get(name)?.clone().marked(self.marks),
            V::Null => Value::null(ty.clone()),
            _ => Value::unknown(ty.clone()).marked(self.marks),
        })
    }

    /// Structural equality including types, ignoring marks and refinements.
    pub fn raw_eq(&self, o: &Value) -> bool {
        self.ty == o.ty
            && match (&self.v, &o.v) {
                (V::Null, V::Null) | (V::Unknown(_), V::Unknown(_)) => true,
                (V::Bool(a), V::Bool(b)) => a == b,
                (V::Num(a), V::Num(b)) => a == b,
                (V::Str(a), V::Str(b)) => a == b,
                (V::Seq(a), V::Seq(b)) => {
                    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.raw_eq(y))
                }
                (V::Map(a), V::Map(b)) => {
                    a.len() == b.len()
                        && a.iter().zip(b.iter()).all(|((k, x), (l, y))| k == l && x.raw_eq(y))
                }
                _ => false,
            }
    }

    // ---- JSON ----

    /// Encodes the value; `ty` is the type the reader will assume, and values
    /// under a dynamic position are wrapped with their type.
    pub fn to_json(&self, ty: &Type) -> Json {
        if *ty == Type::Dyn && !self.is_null() {
            return Json::Obj(vec![
                ("value".into(), self.to_json(&self.ty)),
                ("type".into(), self.ty.to_json()),
            ]);
        }
        self.encode(&|v, t| v.to_json(t), ty)
    }

    /// Encodes without any type information, as `jsonencode` does.
    pub fn to_plain_json(&self) -> Json {
        self.encode(&|v, _| v.to_plain_json(), &self.ty)
    }

    fn encode(&self, f: &dyn Fn(&Value, &Type) -> Json, ty: &Type) -> Json {
        match &self.v {
            V::Null | V::Unknown(_) => Json::Null,
            V::Bool(b) => Json::Bool(*b),
            V::Num(n) => Json::Num(n.clone()),
            V::Str(s) => Json::str(&**s),
            V::Seq(s) => Json::Arr(
                s.iter()
                    .enumerate()
                    .map(|(i, v)| match ty {
                        Type::Tuple(ts) => f(v, ts.get(i).unwrap_or(&Type::Dyn)),
                        _ => f(v, ty.elem().unwrap_or(&Type::Dyn)),
                    })
                    .collect(),
            ),
            V::Map(m) => Json::Obj(
                m.iter()
                    .map(|(k, v)| {
                        let t = match ty {
                            Type::Object(o) => o.attrs.get(k),
                            _ => ty.elem(),
                        };
                        (k.to_string(), f(v, t.unwrap_or(&Type::Dyn)))
                    })
                    .collect(),
            ),
        }
    }

    /// Value with the type implied by the JSON itself, as `jsondecode` returns.
    pub fn from_plain_json(j: &Json) -> Value {
        match j {
            Json::Null => Value::null(Type::Dyn),
            Json::Bool(b) => Value::bool(*b),
            Json::Num(n) => Value::num(n.clone()),
            Json::Str(s) => Value::str(s),
            Json::Arr(a) => Value::tuple(a.iter().map(Value::from_plain_json).collect()),
            Json::Obj(o) => Value::object(
                o.iter().map(|(k, v)| (k.as_str().into(), Value::from_plain_json(v))).collect(),
            ),
        }
    }

    pub fn from_json(j: &Json, ty: &Type) -> Result<Value, String> {
        if matches!(j, Json::Null) {
            return Ok(Value::null(ty.clone()));
        }
        let bad = || format!("{} is required", ty.friendly());
        Ok(match ty {
            Type::Dyn => {
                let (Some(t), Some(v)) = (j.get("type"), j.get("value")) else {
                    return Err("missing type in dynamically-typed value".into());
                };
                return Value::from_json(v, &Type::from_json(t)?);
            }
            Type::Bool | Type::Num | Type::Str => {
                let v = match j {
                    Json::Arr(_) | Json::Obj(_) => return Err(bad()),
                    _ => Value::from_plain_json(j),
                };
                return v.convert(ty);
            }
            Type::List(t) | Type::Set(t) => {
                let Json::Arr(a) = j else { return Err(bad()) };
                let vals = a.iter().map(|v| Value::from_json(v, t)).collect::<Result<Vec<_>, _>>()?;
                match ty {
                    Type::Set(_) => Value::set((**t).clone(), vals),
                    _ => Value::new(ty.clone(), V::Seq(Arc::new(vals))),
                }
            }
            Type::Tuple(ts) => {
                let Json::Arr(a) = j else { return Err(bad()) };
                if a.len() != ts.len() {
                    return Err(format!("a tuple of {} elements is required", ts.len()));
                }
                let vals = a.iter().zip(ts.iter()).map(|(v, t)| Value::from_json(v, t));
                Value::tuple(vals.collect::<Result<_, _>>()?)
            }
            Type::Map(t) => {
                let Json::Obj(o) = j else { return Err(bad()) };
                let mut m = BTreeMap::new();
                for (k, v) in o {
                    m.insert(k.as_str().into(), Value::from_json(v, t)?);
                }
                Value::new(ty.clone(), V::Map(Arc::new(m)))
            }
            Type::Object(ot) => {
                let Json::Obj(o) = j else { return Err(bad()) };
                if let Some((k, _)) = o.iter().find(|(k, _)| !ot.attrs.contains_key(k.as_str())) {
                    return Err(format!("unsupported attribute {k:?}"));
                }
                let mut m = BTreeMap::new();
                for (k, t) in &ot.attrs {
                    let v = j.get(k).unwrap_or(&Json::Null);
                    m.insert(k.clone(), Value::from_json(v, t).map_err(|e| format!(".{k}: {e}"))?);
                }
                // Dynamic attributes take the type of the value they hold.
                Value::object(m)
            }
        })
    }

    // ---- Conversion ----

    pub fn convert(&self, want: &Type) -> Result<Value, String> {
        if self.ty == *want || *want == Type::Dyn {
            return Ok(self.clone());
        }
        let done = |v: Value| Ok(v.marked(self.marks));
        // A provider configuration only ever converts into its own kind.
        let provider = crate::stack::validate::provider_of_type;
        if self.ty != Type::Dyn && (provider(&self.ty).is_some() || provider(want).is_some()) {
            return Err(match provider(want) {
                Some(_) => format!("{} required", want.friendly()),
                None => mismatch(&self.ty, want),
            });
        }
        if matches!(self.v, V::Null | V::Unknown(_)) {
            if self.ty != Type::Dyn {
                check_convertible(&self.ty, want)?;
            }
            let ty = resolve_type(&self.ty, want);
            return done(if self.is_null() { Value::null(ty) } else { self.retype(ty) });
        }
        let mismatch = || Err(mismatch(&self.ty, want));
        match (want, &self.v) {
            (Type::Str, V::Bool(b)) => done(Value::str(if *b { "true" } else { "false" })),
            (Type::Str, V::Num(n)) => done(Value::str(n.to_string())),
            (Type::Num, V::Str(s)) => match Num::parse(s) {
                Some(n) => done(Value::num(n)),
                None => Err("a number is required".into()),
            },
            (Type::Bool, V::Str(s)) => match &**s {
                "true" | "1" => done(Value::bool(true)),
                "false" | "0" => done(Value::bool(false)),
                "True" | "TRUE" => {
                    Err("a bool is required; to convert from string, use lowercase \"true\"".into())
                }
                "False" | "FALSE" => {
                    Err("a bool is required; to convert from string, use lowercase \"false\"".into())
                }
                _ => Err("a bool is required".into()),
            },
            (Type::List(t) | Type::Set(t), V::Seq(s)) => {
                let (ety, vals) = convert_elems(s.iter(), t, |i, e| within(format!("[{i}]"), format!("element {i}"), e))?;
                done(match want {
                    Type::Set(_) => Value::set(ety, vals),
                    _ => Value::list(ety, vals),
                })
            }
            (Type::Tuple(ts), V::Seq(s)) if !matches!(self.ty, Type::Set(_)) => {
                if s.len() != ts.len() {
                    return Err("tuple required".into());
                }
                let vals = s.iter().zip(ts.iter()).enumerate().map(|(i, (v, t))| v.convert(t).map_err(|e| within(format!("[{i}]"), format!("element {i}"), e)));
                done(Value::tuple(vals.collect::<Result<_, _>>()?))
            }
            (Type::Map(t), V::Map(m)) => {
                let keys: Vec<Str> = m.keys().cloned().collect();
                let (ety, vals) = convert_elems(m.values(), t, |i, e| within(format!("[{:?}]", &*keys[i]), format!("element {:?}", &*keys[i]), e))?;
                done(Value::map(ety, keys.iter().cloned().zip(vals).collect()))
            }
            (Type::Object(o), V::Map(m)) => {
                let mut out = BTreeMap::new();
                let mut missing = Vec::new();
                for (k, t) in &o.attrs {
                    match m.get(k) {
                        Some(v) => {
                            let v = v.convert(t).map_err(|e| within(format!(".{k}"), format!("attribute {:?}", &**k), e))?;
                            out.insert(k.clone(), v);
                        }
                        None if o.optional.contains(k) => {
                            out.insert(k.clone(), Value::null(strip_optional(t)));
                        }
                        None => missing.push(format!("{:?}", &**k)),
                    }
                }
                match missing.len() {
                    0 => done(Value::object(out)),
                    1 => Err(format!("attribute {} is required", missing[0])),
                    n => Err(format!(
                        "attributes {} and {} are required",
                        missing[..n - 1].join(", "),
                        missing[n - 1]
                    )),
                }
            }
            _ => mismatch(),
        }
    }
}

pub(crate) fn mismatch(have: &Type, want: &Type) -> String {
    let (h, w) = (have.friendly(), want.friendly());
    let shape = matches!((have, want), (Type::Tuple(_), Type::Map(_)) | (Type::Object(_), Type::List(_) | Type::Set(_)));
    if h == w || shape { format!("{w} required") } else { format!("{w} required, but have {h}") }
}

/// Says where inside a value a conversion failed. Problems with a value are
/// located by path, problems with its type in words.
fn within(path: String, words: String, e: String) -> String {
    if e.starts_with(['[', '.']) {
        format!("{path}{e}")
    } else if e.starts_with("a number is") || e.starts_with("a bool is") {
        format!("{path}: {e}")
    } else {
        format!("{words}: {e}")
    }
}

fn convert_elems<'a>(
    vals: impl Iterator<Item = &'a Value> + Clone,
    want: &Type,
    ctx: impl Fn(usize, String) -> String,
) -> Result<(Type, Vec<Value>), String> {
    let mut ety = want.clone();
    if want.has_dyn() {
        // "any" stands for one single type, so the elements have to agree.
        let types = vals.clone().map(|v| v.convert(want).map(|v| v.ty)).collect::<Result<Vec<_>, _>>()?;
        ety = match types.len() {
            0 => want.clone(),
            _ => unify(&types).ok_or("all elements must have the same type")?,
        };
    }
    let out = vals.enumerate().map(|(i, v)| v.convert(&ety).map_err(|e| ctx(i, e)));
    let out = out.collect::<Result<Vec<_>, _>>()?;
    if want.has_dyn() {
        // Unknown and null elements may have refined the element type.
        if let Some(t) = out.iter().map(|v| &v.ty).find(|t| !t.has_dyn()) {
            ety = t.clone();
        }
    }
    Ok((strip_optional(&ety), out))
}

/// Removes optional-attribute annotations, which only belong in constraints.
pub fn strip_optional(t: &Type) -> Type {
    match t {
        Type::List(t) => Type::list(strip_optional(t)),
        Type::Set(t) => Type::set(strip_optional(t)),
        Type::Map(t) => Type::map(strip_optional(t)),
        Type::Tuple(ts) => Type::Tuple(Arc::new(ts.iter().map(strip_optional).collect())),
        Type::Object(o) => {
            Type::object(o.attrs.iter().map(|(k, t)| (k.clone(), strip_optional(t))).collect())
        }
        _ => t.clone(),
    }
}

fn resolve_type(have: &Type, want: &Type) -> Type {
    match (have, want) {
        (_, Type::Dyn) => have.clone(),
        (Type::List(h) | Type::Set(h), Type::List(w)) => Type::list(resolve_type(h, w)),
        (Type::List(h) | Type::Set(h), Type::Set(w)) => Type::set(resolve_type(h, w)),
        (Type::Map(h), Type::Map(w)) => Type::map(resolve_type(h, w)),
        _ => strip_optional(want),
    }
}

/// Reports whether values of type `have` could ever convert to `want`.
fn check_convertible(have: &Type, want: &Type) -> Result<(), String> {
    let ok = match (have, want) {
        (Type::Dyn, _) | (_, Type::Dyn) => true,
        (a, b) if a == b => true,
        (a, Type::Str) => a.is_primitive(),
        (Type::Str, Type::Num | Type::Bool) => true,
        (Type::List(a) | Type::Set(a), Type::List(b) | Type::Set(b)) | (Type::Map(a), Type::Map(b)) => {
            return check_convertible(a, b)
        }
        (Type::Tuple(ts), Type::List(b) | Type::Set(b)) => {
            return ts.iter().try_for_each(|t| check_convertible(t, b))
        }
        (Type::Tuple(a), Type::Tuple(b)) if a.len() == b.len() => {
            return a.iter().zip(b.iter()).try_for_each(|(a, b)| check_convertible(a, b))
        }
        (Type::Object(o), Type::Map(b)) => {
            return o.attrs.values().try_for_each(|t| check_convertible(t, b))
        }
        (Type::Object(a), Type::Object(b)) => {
            for (k, t) in &b.attrs {
                match a.attrs.get(k) {
                    Some(h) => check_convertible(h, t)?,
                    None if b.optional.contains(k) => {}
                    None => return Err(format!("attribute {:?} is required", &**k)),
                }
            }
            true
        }
        (Type::Map(_), Type::Object(_)) | (Type::List(_), Type::Tuple(_)) => true,
        _ => false,
    };
    if ok { Ok(()) } else { Err(mismatch(have, want)) }
}

/// Finds the single type all the given types can convert to.
pub fn unify(types: &[Type]) -> Option<Type> {
    let known: Vec<&Type> = types.iter().filter(|t| **t != Type::Dyn).collect();
    let Some(first) = known.first() else { return Some(Type::Dyn) };
    if known.iter().all(|t| t == first) {
        return Some((*first).clone());
    }
    if known.iter().all(|t| t.is_primitive()) {
        let non_str = known.iter().any(|t| **t == Type::Num) && known.iter().any(|t| **t == Type::Bool);
        // Numbers and bools only meet at string when a string is involved.
        return (!non_str || known.iter().any(|t| **t == Type::Str)).then_some(Type::Str);
    }
    let elems = |pick: &dyn Fn(&Type) -> Option<Vec<Type>>| -> Option<Type> {
        let mut all = Vec::new();
        for t in &known {
            all.extend(pick(t)?);
        }
        unify(&all)
    };
    if known.iter().all(|t| matches!(t, Type::Object(_))) {
        let objs: Vec<&ObjType> =
            known.iter().filter_map(|t| if let Type::Object(o) = t { Some(&**o) } else { None }).collect();
        if objs.iter().all(|o| o.attrs.keys().eq(objs[0].attrs.keys())) {
            let mut attrs = BTreeMap::new();
            for k in objs[0].attrs.keys() {
                let ts: Vec<Type> = objs.iter().map(|o| o.attrs[k].clone()).collect();
                attrs.insert(k.clone(), unify(&ts)?);
            }
            return Some(Type::object(attrs));
        }
    }
    if known.iter().all(|t| matches!(t, Type::Object(_) | Type::Map(_))) {
        return elems(&|t| match t {
            Type::Object(o) => Some(o.attrs.values().cloned().collect()),
            Type::Map(t) => Some(vec![(**t).clone()]),
            _ => None,
        })
        .map(Type::map);
    }
    if known.iter().all(|t| matches!(t, Type::Tuple(_))) {
        let tuples: Vec<&Vec<Type>> =
            known.iter().filter_map(|t| if let Type::Tuple(ts) = t { Some(&**ts) } else { None }).collect();
        if tuples.iter().all(|t| t.len() == tuples[0].len()) {
            let cols = (0..tuples[0].len())
                .map(|i| unify(&tuples.iter().map(|t| t[i].clone()).collect::<Vec<_>>()));
            return Some(Type::Tuple(Arc::new(cols.collect::<Option<_>>()?)));
        }
    }
    let any_list = known.iter().any(|t| matches!(t, Type::List(_)));
    let any_set = known.iter().any(|t| matches!(t, Type::Set(_)));
    let ety = elems(&|t| match t {
        Type::Tuple(ts) => Some((**ts).clone()),
        Type::List(t) | Type::Set(t) => Some(vec![(**t).clone()]),
        _ => None,
    })?;
    Some(if any_set && !any_list { Type::set(ety) } else { Type::list(ety) })
}

/// Ordering of set elements, which decides iteration order and state layout.
fn set_cmp(a: &Value, b: &Value) -> Ordering {
    let rank = |v: &Value| match v.v {
        V::Null => 2,
        V::Unknown(_) => 1,
        _ => 0,
    };
    rank(a).cmp(&rank(b)).then_with(|| match (&a.v, &b.v) {
        (V::Str(x), V::Str(y)) => x.cmp(y),
        (V::Num(x), V::Num(y)) => x.cmp(y),
        (V::Bool(x), V::Bool(y)) => x.cmp(y),
        _ => {
            let (mut x, mut y) = (String::new(), String::new());
            set_key(a, &mut x);
            set_key(b, &mut y);
            x.as_bytes().cmp(y.as_bytes())
        }
    })
}

fn set_key(v: &Value, out: &mut String) {
    match &v.v {
        V::Unknown(_) => out.push('?'),
        V::Null => out.push('~'),
        V::Num(n) => out.push_str(&general10(n)),
        V::Bool(b) => out.push(if *b { 'T' } else { 'F' }),
        V::Str(s) => out.push_str(&go_quote(s)),
        V::Seq(s) => {
            let (open, close) = if matches!(v.ty, Type::Tuple(_)) { ('<', '>') } else { ('[', ']') };
            out.push(open);
            for e in s.iter() {
                set_key(e, out);
                out.push(';');
            }
            out.push(close);
        }
        V::Map(m) => {
            let is_map = matches!(v.ty, Type::Map(_));
            out.push(if is_map { '{' } else { '<' });
            for (k, e) in m.iter() {
                if is_map {
                    out.push_str(&go_quote(k));
                    out.push(':');
                }
                set_key(e, out);
                out.push(';');
            }
            out.push(if is_map { '}' } else { '>' });
        }
    }
}

/// `big.Float.String()`: ten significant digits, `%g` style.
fn general10(n: &Num) -> String {
    let s = n.to_string();
    let (neg, body) = s.strip_prefix('-').map_or((false, &*s), |b| (true, b));
    let (int, frac) = body.split_once('.').unwrap_or((body, ""));
    let all = format!("{int}{frac}");
    let lead = all.len() - all.trim_start_matches('0').len();
    let digits = &all[lead..];
    if digits.is_empty() {
        return "0".into();
    }
    let mut exp = int.len() as i64 - lead as i64 - 1;
    let mut d: Vec<u8> = digits.bytes().map(|b| b - b'0').collect();
    if d.len() > 10 {
        let up = d[10] > 5 || (d[10] == 5 && (d[11..].iter().any(|x| *x > 0) || d[9] % 2 == 1));
        d.truncate(10);
        if up {
            let mut i = 10;
            loop {
                if i == 0 {
                    d.insert(0, 1);
                    exp += 1;
                    break;
                }
                i -= 1;
                if d[i] < 9 {
                    d[i] += 1;
                    break;
                }
                d[i] = 0;
            }
        }
    }
    while d.len() > 1 && d.last() == Some(&0) {
        d.pop();
    }
    let ds: String = d.iter().map(|x| (x + b'0') as char).collect();
    let out = if !(-4..10).contains(&exp) {
        let frac = if ds.len() > 1 { format!(".{}", &ds[1..]) } else { String::new() };
        format!("{}{frac}e{}{:02}", &ds[..1], if exp < 0 { '-' } else { '+' }, exp.abs())
    } else if exp < 0 {
        format!("0.{}{ds}", "0".repeat((-exp - 1) as usize))
    } else if ds.len() as i64 <= exp + 1 {
        format!("{ds}{}", "0".repeat((exp + 1) as usize - ds.len()))
    } else {
        format!("{}.{}", &ds[..(exp + 1) as usize], &ds[(exp + 1) as usize..])
    };
    if neg { format!("-{out}") } else { out }
}

/// Go's `%q` for strings.
pub fn go_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{7}' => out.push_str("\\a"),
            '\u{8}' => out.push_str("\\b"),
            '\u{b}' => out.push_str("\\v"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 || c as u32 == 0x7f => out.push_str(&format!("\\x{:02x}", c as u32)),
            c if c.is_control() || (c.is_whitespace() && c != ' ') || c == '\u{feff}' => {
                out.push_str(&format!("\\u{:04x}", c as u32))
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn j(s: &str) -> Value {
        Value::from_plain_json(&Json::parse(s).unwrap())
    }

    #[test]
    fn converts_collections_and_unifies_elements() {
        let l = j(r#"[1,"a"]"#).convert(&Type::list(Type::Dyn)).unwrap();
        assert_eq!(l.ty, Type::list(Type::Str));
        assert_eq!(l.to_plain_json().compact(), r#"["1","a"]"#);
        assert!(j(r#"[1,true]"#).convert(&Type::list(Type::Dyn)).is_err());
        let s = j(r#"["b","a","b"]"#).convert(&Type::set(Type::Str)).unwrap();
        assert_eq!(s.to_plain_json().compact(), r#"["a","b"]"#);
    }

    #[test]
    fn optional_attributes_become_null() {
        let ty = Type::Object(Arc::new(ObjType {
            attrs: [("a".into(), Type::Str), ("b".into(), Type::Num)].into(),
            optional: ["b".into()].into(),
        }));
        let v = j(r#"{"a":1,"extra":2}"#).convert(&ty).unwrap();
        assert_eq!(v.to_plain_json().compact(), r#"{"a":"1","b":null}"#);
        assert_eq!(j("{}").convert(&ty).unwrap_err(), "attribute \"a\" is required");
    }

    #[test]
    fn sensitivity_moves_from_set_elements_to_the_set() {
        let s = Value::set(Type::Str, vec![Value::str("x").marked(SENSITIVE)]);
        assert_eq!((s.marks, s.seq()[0].marks), (SENSITIVE, Marks::default()));
    }

    #[test]
    fn equality_with_unknowns_is_undecided_until_a_difference_is_found() {
        let u = Value::unknown(Type::Str);
        assert_eq!(u.equals(&Value::str("a")), None);
        let a = Value::tuple(vec![u.clone(), Value::int(1)]);
        let b = Value::tuple(vec![Value::str("x"), Value::int(2)]);
        assert_eq!(a.equals(&b), None);
        let c = |s| Value::tuple(vec![Value::str(s), u.clone()]);
        assert_eq!(c("x").equals(&c("y")), Some(false));
    }

    #[test]
    fn type_json_round_trips() {
        let src = r#"["object",{"a":["list","string"],"b":["tuple",["bool","dynamic"]]}]"#;
        assert_eq!(Type::from_json(&Json::parse(src).unwrap()).unwrap().to_json().compact(), src);
    }

    #[test]
    fn set_number_keys_use_ten_significant_digits() {
        assert_eq!(general10(&Num::parse("12345678901").unwrap()), "1.23456789e+10");
        assert_eq!(general10(&Num::parse("0.5").unwrap()), "0.5");
        assert_eq!(general10(&Num::Int(100)), "100");
    }
}
