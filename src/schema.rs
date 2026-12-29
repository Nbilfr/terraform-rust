//! Provider schemas and the rules that merge configuration with prior state.

use crate::json::Json;
use crate::value::{Str, Type, Value, V};
use crate::wire::{Field, Fields};
use std::collections::BTreeMap;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Nesting {
    Single,
    List,
    Set,
    Map,
    Group,
}

#[derive(Clone, Debug, Default)]
pub struct Block {
    pub version: i64,
    pub attrs: BTreeMap<Str, Attr>,
    pub blocks: BTreeMap<Str, NestedBlock>,
    /// Set for deprecated ones, to the message that explains it, if any.
    pub deprecated: Option<Str>,
    /// Whether the provider may fill the block in when configuration does not.
    pub computed: bool,
}

#[derive(Clone, Debug)]
pub struct Attr {
    pub ty: Type,
    pub nested: Option<Arc<NestedAttrs>>,
    pub required: bool,
    pub optional: bool,
    pub computed: bool,
    pub sensitive: bool,
    pub write_only: bool,
    /// Set for deprecated ones, to the message that explains it, if any.
    pub deprecated: Option<Str>,
}

#[derive(Clone, Debug)]
pub struct NestedAttrs {
    pub nesting: Nesting,
    pub attrs: BTreeMap<Str, Attr>,
}

#[derive(Clone, Debug)]
pub struct NestedBlock {
    pub nesting: Nesting,
    pub block: Block,
    pub min: i64,
    pub max: i64,
}

fn nesting(i: i64) -> Result<Nesting, String> {
    Ok(match i {
        1 => Nesting::Single,
        2 => Nesting::List,
        3 => Nesting::Set,
        4 => Nesting::Map,
        5 => Nesting::Group,
        _ => return Err(format!("unsupported nesting mode {i}")),
    })
}

fn wrap(n: Nesting, obj: Type) -> Type {
    match n {
        Nesting::Single | Nesting::Group => obj,
        // Elements of differing types cannot share a list, so a dynamic
        // attribute anywhere inside makes the whole collection dynamic.
        Nesting::List | Nesting::Map if obj.has_dyn() => Type::Dyn,
        Nesting::List => Type::list(obj),
        Nesting::Set => Type::set(obj),
        Nesting::Map => Type::map(obj),
    }
}

fn attrs_type(attrs: &BTreeMap<Str, Attr>) -> BTreeMap<Str, Type> {
    attrs.iter().map(|(k, a)| (k.clone(), a.ty.clone())).collect()
}

impl Attr {
    /// The type a configured value is read as: within a nested type, only the
    /// required attributes have to be written.
    pub fn constraint(&self) -> Type {
        let Some(n) = &self.nested else { return self.ty.clone() };
        let attrs = n.attrs.iter().map(|(k, a)| (k.clone(), a.constraint())).collect();
        let optional = n.attrs.iter().filter(|(_, a)| !a.required).map(|(k, _)| k.clone()).collect();
        let obj = Type::object_with(attrs, optional);
        match n.nesting {
            Nesting::Single | Nesting::Group => obj,
            Nesting::List => Type::list(obj),
            Nesting::Set => Type::set(obj),
            Nesting::Map => Type::map(obj),
        }
    }

    fn decode(msg: &[u8]) -> Result<(Str, Attr), String> {
        let mut name: Str = "".into();
        let mut a = Attr { ty: Type::Dyn, nested: None, required: false, optional: false, computed: false, sensitive: false, write_only: false, deprecated: None };
        for (n, f) in Fields(msg) {
            match n {
                1 => name = f.str().into(),
                2 if !f.bytes().is_empty() => a.ty = Type::from_json(&Json::parse(f.str())?)?,
                4 => a.required = f.int() != 0,
                5 => a.optional = f.int() != 0,
                6 => a.computed = f.int() != 0,
                7 => a.sensitive = f.int() != 0,
                9 if f.int() != 0 => a.deprecated = a.deprecated.or(Some("".into())),
                // From here on the two versions of the protocol number things
                // differently: version 5 has the flag for write-only
                // attributes at 10 and the message at 11.
                10 | 11 if matches!(f, Field::Int(_)) => a.write_only = f.int() != 0,
                11 | 12 if !f.bytes().is_empty() => a.deprecated = Some(f.str().into()),
                10 => {
                    let mut attrs = BTreeMap::new();
                    let mut mode = Nesting::Single;
                    for (n, f) in Fields(f.bytes()) {
                        match n {
                            1 => {
                                let (k, v) = Attr::decode(f.bytes())?;
                                attrs.insert(k, v);
                            }
                            3 => mode = nesting(f.int())?,
                            _ => {}
                        }
                    }
                    let obj = Type::object(attrs_type(&attrs));
                    a.ty = match mode {
                        Nesting::List => Type::list(obj),
                        Nesting::Map => Type::map(obj),
                        m => wrap(m, obj),
                    };
                    a.nested = Some(Arc::new(NestedAttrs { nesting: mode, attrs }));
                }
                _ => {}
            }
        }
        Ok((name, a))
    }
}

impl Block {
    /// Decodes a `Schema` message.
    pub fn decode_schema(msg: &[u8]) -> Result<Block, String> {
        let (mut version, mut block) = (0, Block::default());
        for (n, f) in Fields(msg) {
            match n {
                1 => version = f.int(),
                2 => block = Block::decode(f.bytes())?,
                _ => {}
            }
        }
        block.version = version;
        Ok(block)
    }

    fn decode(msg: &[u8]) -> Result<Block, String> {
        let mut b = Block::default();
        for (n, f) in Fields(msg) {
            match n {
                2 => {
                    let (k, a) = Attr::decode(f.bytes())?;
                    b.attrs.insert(k, a);
                }
                3 => {
                    let (mut name, mut inner, mut mode, mut min, mut max) = ("", Block::default(), 0, 0, 0);
                    for (n, f) in Fields(f.bytes()) {
                        match n {
                            1 => name = f.str(),
                            2 => inner = Block::decode(f.bytes())?,
                            3 => mode = f.int(),
                            4 => min = f.int(),
                            5 => max = f.int(),
                            _ => {}
                        }
                    }
                    let nb = NestedBlock { nesting: nesting(mode)?, block: inner, min, max };
                    b.blocks.insert(name.into(), nb);
                }
                6 if f.int() != 0 => b.deprecated = b.deprecated.or(Some("".into())),
                7 if !f.bytes().is_empty() => b.deprecated = Some(f.str().into()),
                8 => b.computed = f.int() != 0,
                _ => {}
            }
        }
        Ok(b)
    }

    pub fn ty(&self) -> Type {
        let mut attrs = attrs_type(&self.attrs);
        for (k, b) in &self.blocks {
            attrs.insert(k.clone(), wrap(b.nesting, b.block.ty()));
        }
        Type::object(attrs)
    }

    /// The configuration as a provider receives it: a computed collection of
    /// blocks that was not written is null rather than empty.
    pub fn prepare_computed(&self, v: &Value) -> Value {
        fn any(b: &Block) -> bool {
            b.computed || b.blocks.values().any(|n| any(&n.block))
        }
        let Some(m) = v.entries() else { return v.clone() };
        if !any(self) {
            return v.clone();
        }
        let out = m.iter().map(|(k, v)| {
            let nv = match self.blocks.get(k) {
                Some(n) => {
                    let collection = !matches!(n.nesting, Nesting::Single | Nesting::Group);
                    let empty = v.entries().map_or_else(|| v.is_known() && v.seq().is_empty(), BTreeMap::is_empty);
                    if collection && n.block.computed && empty {
                        Value::null(v.ty.clone())
                    } else {
                        map_elems(n.nesting, v, &|e| n.block.prepare_computed(e))
                    }
                }
                None => v.clone(),
            };
            (k.clone(), nv)
        });
        Value { v: V::Map(Arc::new(out.collect())), ..v.clone() }
    }

    /// What a resource of a plugin on the old SDK returned, with the blocks it
    /// left null or unknown put into the shape the schema promises.
    pub fn normalize_legacy(&self, v: &Value) -> Value {
        fn dynamic(t: &Type) -> bool {
            match t {
                Type::Dyn => true,
                Type::List(e) | Type::Set(e) | Type::Map(e) => dynamic(e),
                Type::Tuple(t) => t.iter().any(dynamic),
                Type::Object(o) => o.attrs.values().any(dynamic),
                _ => false,
            }
        }
        if v.is_null() {
            return Value::null(self.ty());
        }
        let Some(m) = v.entries() else { return v.clone() };
        let mut out = m.clone();
        for (k, b) in &self.blocks {
            let Some(x) = m.get(k) else { continue };
            let ty = b.block.ty();
            if dynamic(&ty) {
                continue;
            }
            let each = |x: &Value| x.seq().iter().map(|e| b.block.normalize_legacy(e)).collect::<Vec<_>>();
            let new = match b.nesting {
                Nesting::Single | Nesting::Group if !x.is_known() => b.block.unknown_stub(),
                Nesting::Group if x.is_null() => b.block.empty(),
                Nesting::Single | Nesting::Group => b.block.normalize_legacy(x),
                Nesting::List if !x.is_known() => Value::list(ty, vec![b.block.unknown_stub()]),
                Nesting::List => Value::list(ty, each(x)),
                Nesting::Set if !x.is_known() => Value::set(ty, vec![b.block.unknown_stub()]),
                Nesting::Set => Value::set(ty, each(x)),
                Nesting::Map => x.clone(),
            };
            out.insert(k.clone(), new);
        }
        Value { v: V::Map(Arc::new(out)), ..v.clone() }
    }

    fn unknown_stub(&self) -> Value {
        let mut m: BTreeMap<Str, Value> = self.attrs.iter().map(|(k, a)| (k.clone(), Value::unknown(a.ty.clone()))).collect();
        for (k, b) in &self.blocks {
            let v = match b.nesting {
                Nesting::Single | Nesting::Group => b.block.unknown_stub(),
                Nesting::List => Value::list(b.block.ty(), vec![b.block.unknown_stub()]),
                Nesting::Set => Value::set(b.block.ty(), vec![b.block.unknown_stub()]),
                Nesting::Map => Value::map(b.block.ty(), BTreeMap::new()),
            };
            m.insert(k.clone(), v);
        }
        Value::object(m)
    }

    /// The value of a block whose configuration sets nothing.
    pub fn empty(&self) -> Value {
        let mut m: BTreeMap<Str, Value> =
            self.attrs.iter().map(|(k, a)| (k.clone(), Value::null(a.ty.clone()))).collect();
        for (k, b) in &self.blocks {
            m.insert(k.clone(), b.empty());
        }
        Value::object(m)
    }

    /// Marks every attribute the schema declares sensitive.
    pub fn mark_sensitive(&self, v: &Value) -> Value {
        let Some(m) = v.entries() else { return v.clone() };
        let out = m.iter().map(|(k, v)| {
            let nv = match (self.attrs.get(k), self.blocks.get(k)) {
                (Some(a), _) => mark_attr(a, v),
                (_, Some(b)) => map_elems(b.nesting, v, &|e| b.block.mark_sensitive(e)),
                _ => v.clone(),
            };
            (k.clone(), nv)
        });
        Value { v: V::Map(Arc::new(out.collect())), ..v.clone() }
    }

    /// Whether anything inside a block of this shape is deprecated.
    pub fn has_deprecation(&self) -> bool {
        self.attrs.values().any(|a| a.deprecated.is_some()) || self.blocks.values().any(|b| b.block.deprecated.is_some() || b.block.has_deprecation())
    }

    /// Takes away the marks `mark_sensitive` adds.
    pub fn unmark_sensitive(&self, v: &Value) -> Value {
        let Some(m) = v.entries() else { return v.clone() };
        let out = m.iter().map(|(k, v)| {
            let nv = match (self.attrs.get(k), self.blocks.get(k)) {
                (Some(a), _) if a.sensitive => Value { marks: v.marks & !crate::value::SENSITIVE, ..v.clone() },
                (_, Some(b)) => map_elems(b.nesting, v, &|e| b.block.unmark_sensitive(e)),
                _ => v.clone(),
            };
            (k.clone(), nv)
        });
        Value { v: V::Map(Arc::new(out.collect())), ..v.clone() }
    }
}

fn mark_attr(a: &Attr, v: &Value) -> Value {
    if a.sensitive {
        return v.clone().marked(crate::value::SENSITIVE);
    }
    match &a.nested {
        Some(n) => map_elems(n.nesting, v, &|e| match e.entries() {
            Some(m) => {
                let m = m.iter().map(|(k, v)| (k.clone(), n.attrs.get(k).map_or(v.clone(), |a| mark_attr(a, v))));
                Value { v: V::Map(Arc::new(m.collect())), ..e.clone() }
            }
            None => e.clone(),
        }),
        None => v.clone(),
    }
}

/// Applies `f` to each object in a nested structure.
fn map_elems(n: Nesting, v: &Value, f: &dyn Fn(&Value) -> Value) -> Value {
    match (&v.v, n) {
        (_, Nesting::Single | Nesting::Group) => f(v),
        (V::Seq(s), Nesting::Set) => {
            // Set elements cannot carry marks, so the set itself takes them.
            let ety = v.ty.elem().cloned().unwrap_or(Type::Dyn);
            Value::set(ety, s.iter().map(f).collect()).marked(v.marks)
        }
        (V::Seq(s), _) => Value { v: V::Seq(Arc::new(s.iter().map(f).collect())), ..v.clone() },
        (V::Map(m), _) => {
            Value { v: V::Map(Arc::new(m.iter().map(|(k, e)| (k.clone(), f(e))).collect())), ..v.clone() }
        }
        _ => v.clone(),
    }
}

impl NestedBlock {
    pub fn empty(&self) -> Value {
        let ty = self.block.ty();
        match self.nesting {
            Nesting::Single => Value::null(ty),
            Nesting::Group => self.block.empty(),
            Nesting::Set => Value::set(ty, Vec::new()),
            Nesting::List if ty.has_dyn() => Value::tuple(Vec::new()),
            Nesting::Map if ty.has_dyn() => Value::object(BTreeMap::new()),
            Nesting::List => Value::list(ty, Vec::new()),
            Nesting::Map => Value::map(ty, BTreeMap::new()),
        }
    }
}

// ---- Proposed new state ----

/// Something with attributes and possibly nested blocks.
#[derive(Clone, Copy)]
enum Shape<'a> {
    Block(&'a Block),
    Attrs(&'a BTreeMap<Str, Attr>),
}

impl<'a> Shape<'a> {
    fn attrs(self) -> &'a BTreeMap<Str, Attr> {
        match self {
            Shape::Block(b) => &b.attrs,
            Shape::Attrs(a) => a,
        }
    }
}

/// Merges configuration with the prior object: arguments come from the
/// configuration, and unset computed attributes keep their prior values.
pub fn proposed_new(schema: &Block, prior: &Value, config: &Value) -> Value {
    if config.is_null() && prior.is_null() {
        return prior.clone();
    }
    let empty;
    let prior = if prior.is_null() {
        empty = schema.empty();
        &empty
    } else {
        prior
    };
    if config.is_null() || !config.is_known() {
        return prior.clone();
    }
    let mut out = new_attrs(&schema.attrs, prior, config);
    for (k, b) in &schema.blocks {
        let null = || Value::null(b.block.ty());
        let (p, c) = (prior.attr(k).unwrap_or_else(null), config.attr(k).unwrap_or_else(null));
        let keep = !c.is_known() || (b.nesting == Nesting::Single && c.is_null());
        out.insert(k.clone(), if keep { c } else { nested(b.nesting, Shape::Block(&b.block), &p, &c) });
    }
    Value::object(out)
}

/// The object a data source is expected to return: configuration with every
/// unset computed attribute unknown.
pub fn planned_data(schema: &Block, config: &Value) -> Value {
    proposed_new(schema, &Value::unknown(schema.ty()), config)
}

fn new_attrs(attrs: &BTreeMap<Str, Attr>, prior: &Value, config: &Value) -> BTreeMap<Str, Value> {
    let mut out = BTreeMap::new();
    for (k, a) in attrs {
        let null = || Value::null(a.ty.clone());
        let (p, c) = (prior.attr(k).unwrap_or_else(null), config.attr(k).unwrap_or_else(null));
        let v = if a.computed && c.is_null() {
            if not_computable(a, &p) { c } else { p }
        } else if let Some(n) = &a.nested {
            let keep = !c.is_known() || (n.nesting == Nesting::Single && c.is_null());
            if keep { c } else { nested(n.nesting, Shape::Attrs(&n.attrs), &p, &c) }
        } else {
            c
        };
        out.insert(k.clone(), v);
    }
    out
}

fn new_object(shape: Shape, prior: &Value, config: &Value) -> Value {
    match shape {
        Shape::Block(b) => proposed_new(b, prior, config),
        Shape::Attrs(_) if config.is_null() => config.clone(),
        Shape::Attrs(a) => Value::object(new_attrs(a, prior, config)),
    }
}

fn nested(mode: Nesting, shape: Shape, prior: &Value, config: &Value) -> Value {
    if matches!(mode, Nesting::Single | Nesting::Group) {
        return new_object(shape, prior, config);
    }
    match &config.v {
        V::Seq(c) if mode == Nesting::Set && !c.is_empty() => {
            let ety = config.ty.elem().cloned().unwrap_or(Type::Dyn);
            let mut free: Vec<&Value> = prior.seq().iter().collect();
            let vals = c.iter().map(|ce| {
                // Elements have no identity, so look for a prior element that
                // this configuration could have produced.
                let p = match free.iter().position(|p| could_produce(shape, p, ce)) {
                    Some(i) => free.remove(i).clone(),
                    None => Value::null(ety.clone()),
                };
                new_object(shape, &p, ce)
            });
            let vals = vals.collect();
            Value::set(ety, vals)
        }
        V::Seq(c) if !c.is_empty() => {
            let vals: Vec<Value> = c
                .iter()
                .enumerate()
                .map(|(i, ce)| match prior.seq().get(i) {
                    Some(p) => new_object(shape, p, ce),
                    None if !prior.is_known() => new_object(shape, &Value::unknown(ce.ty.clone()), ce),
                    None => ce.clone(),
                })
                .collect();
            match config.ty.elem() {
                Some(t) => Value::list(t.clone(), vals),
                None => Value::tuple(vals),
            }
        }
        V::Map(c) if !c.is_empty() => {
            let vals: BTreeMap<Str, Value> = c
                .iter()
                .map(|(k, ce)| {
                    let missing =
                        || if prior.is_known() { Value::null(ce.ty.clone()) } else { Value::unknown(ce.ty.clone()) };
                    let p = prior.entries().and_then(|m| m.get(k)).cloned().unwrap_or_else(missing);
                    (k.clone(), new_object(shape, &p, ce))
                })
                .collect();
            match config.ty.elem() {
                Some(t) => Value::map(t.clone(), vals),
                None => Value::object(vals),
            }
        }
        _ => config.clone(),
    }
}

/// An optional+computed structural attribute whose prior value holds something
/// only configuration could have set must not survive its removal.
fn not_computable(a: &Attr, prior: &Value) -> bool {
    fn configured(attrs: &BTreeMap<Str, Attr>, v: &Value) -> bool {
        v.entries().into_iter().flatten().any(|(k, v)| {
            !v.is_null()
                && attrs.get(k).is_some_and(|a| {
                    !a.computed || a.nested.as_ref().is_some_and(|n| each(n.nesting, v).iter().any(|e| configured(&n.attrs, e)))
                })
        })
    }
    match &a.nested {
        Some(n) if a.optional => each(n.nesting, prior).iter().any(|e| configured(&n.attrs, e)),
        _ => false,
    }
}

fn each(n: Nesting, v: &Value) -> Vec<Value> {
    match (&v.v, n) {
        (_, Nesting::Single | Nesting::Group) => vec![v.clone()],
        (V::Seq(s), _) => s.to_vec(),
        (V::Map(m), _) => m.values().cloned().collect(),
        _ => Vec::new(),
    }
}

/// Whether `prior` is what this configuration element would have become once
/// the provider filled in its computed attributes.
fn could_produce(shape: Shape, prior: &Value, config: &Value) -> bool {
    if prior.raw_eq(config) {
        return true;
    }
    if matches!(config.ty, Type::Set(_)) {
        return false;
    }
    // Only what is in the prior value has to be accounted for.
    let Some(p) = prior.entries() else { return true };
    let Some(c) = config.entries() else { return p.is_empty() };
    p.iter().all(|(k, pv)| {
        let Some(cv) = c.get(k) else { return false };
        if pv.raw_eq(cv) {
            return true;
        }
        if matches!(cv.ty, Type::Set(_)) {
            return false;
        }
        let (mode, inner) = match (shape.attrs().get(k), shape) {
            (Some(Attr { nested: Some(n), .. }), _) => (n.nesting, Shape::Attrs(&n.attrs)),
            (Some(a), _) => return a.computed && cv.is_null(),
            (None, Shape::Block(b)) => match b.blocks.get(k) {
                Some(nb) => (nb.nesting, Shape::Block(&nb.block)),
                None => return false,
            },
            _ => return false,
        };
        match mode {
            Nesting::Single | Nesting::Group => could_produce(inner, pv, cv),
            _ => match (&pv.v, &cv.v) {
                (V::Seq(p), V::Seq(c)) => p.len() <= c.len() && p.iter().zip(c.iter()).all(|(p, c)| could_produce(inner, p, c)),
                (V::Map(p), V::Map(c)) => p.iter().all(|(k, p)| c.get(k).is_some_and(|c| could_produce(inner, p, c))),
                (V::Seq(p), _) => p.is_empty(),
                (V::Map(p), _) => p.is_empty(),
                _ => true,
            },
        }
    })
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use crate::wire::Msg;

    pub fn attr(name: &str, ty: &str, flags: &[u32]) -> Vec<u8> {
        flags.iter().fold(Msg::new().str(1, name).str(2, ty), |m, f| m.int(*f, 1)).0
    }

    fn schema() -> Block {
        let inner = Msg::new()
            .msg(2, &attr("name", "\"string\"", &[4]))
            .msg(2, &attr("id", "\"string\"", &[6]));
        let nb = Msg::new().str(1, "rule").msg(2, &inner.0).int(3, 3);
        let block = Msg::new()
            .msg(2, &attr("id", "\"string\"", &[6]))
            .msg(2, &attr("size", "\"number\"", &[5]))
            .msg(2, &attr("secret", "\"string\"", &[5, 7]))
            .msg(3, &nb.0);
        Block::decode_schema(&Msg::new().int(1, 2).msg(2, &block.0).0).unwrap()
    }

    #[test]
    fn both_protocol_versions_number_attributes_their_own_way() {
        let base = || Msg::new().str(1, "a").str(2, "\"string\"").int(5, 1).int(9, 1);
        for m in [base().int(10, 1).str(11, "Use b."), base().int(11, 1).str(12, "Use b.")] {
            let (_, a) = Attr::decode(&m.0).unwrap();
            assert!(a.write_only && a.nested.is_none() && a.ty == Type::Str);
            assert_eq!(a.deprecated.as_deref(), Some("Use b."));
        }
    }

    fn val(s: &Block, j: &str) -> Value {
        Value::from_json(&Json::parse(j).unwrap(), &s.ty()).unwrap()
    }

    #[test]
    fn decodes_schema_messages() {
        let s = schema();
        assert_eq!(s.version, 2);
        assert!(s.attrs["secret"].sensitive && s.attrs["id"].computed);
        assert_eq!(s.blocks["rule"].nesting, Nesting::Set);
        assert_eq!(s.empty().to_plain_json().compact(), r#"{"id":null,"rule":[],"secret":null,"size":null}"#);
    }

    #[test]
    fn computed_values_are_kept_and_set_elements_are_matched() {
        let s = schema();
        let prior = val(&s, r#"{"id":"i-1","size":1,"rule":[{"name":"a","id":"ra"},{"name":"b","id":"rb"}]}"#);
        let config = val(&s, r#"{"size":2,"rule":[{"name":"b"},{"name":"c"}]}"#);
        let got = proposed_new(&s, &prior, &config).to_plain_json().compact();
        assert_eq!(got, r#"{"id":"i-1","rule":[{"id":"rb","name":"b"},{"id":null,"name":"c"}],"secret":null,"size":2}"#);
    }

    #[test]
    fn sensitive_attributes_are_marked() {
        let s = schema();
        let v = s.mark_sensitive(&val(&s, r#"{"secret":"x","size":1}"#));
        assert_eq!(v.attr("secret").unwrap().marks, crate::value::SENSITIVE);
        assert_eq!(v.attr("size").unwrap().marks, 0);
    }
}
