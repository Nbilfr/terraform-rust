//! Type constraints as written in the configuration, with the default values
//! of optional attributes.

use crate::config::Static;
use crate::diag::{Diag, Diags};
use crate::eval;
use crate::hcl::{Ek, Expr, Range};
use crate::refs::word;
use crate::value::{go_quote, ObjType, Str, Type, Value, V};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// Values for attributes left out of an object, at every nesting level.
#[derive(Clone, Debug, Default)]
pub struct Defaults {
    attrs: BTreeMap<Str, Value>,
    kids: BTreeMap<Str, Defaults>,
}

impl Defaults {
    fn is_empty(&self) -> bool {
        self.attrs.is_empty() && self.kids.is_empty()
    }

    pub fn apply(&self, v: &Value) -> Value {
        if self.is_empty() || v.is_null() || !v.is_known() {
            return v.clone();
        }
        let sub = |k: &str, v: &Value| self.kids.get(k).map_or_else(|| v.clone(), |d| d.apply(v));
        let out = match &v.v {
            V::Seq(s) => Value::tuple(s.iter().enumerate().map(|(i, e)| {
                let key = i.to_string();
                sub(if self.kids.contains_key(key.as_str()) { &key } else { "" }, e)
            }).collect()),
            V::Map(m) if self.kids.contains_key("") => Value::object(m.iter().map(|(k, e)| (k.clone(), sub("", e))).collect()),
            V::Map(m) => {
                let mut m = m.as_ref().clone();
                for (k, d) in &self.attrs {
                    if m.get(k).is_none_or(|v| v.is_null()) {
                        m.insert(k.clone(), d.clone());
                    } else if d.never_null() {
                        // Whatever it turns out to be, null gets replaced.
                        m.entry(k.clone()).and_modify(|v| *v = v.clone().not_null());
                    }
                }
                Value::object(m.into_iter().map(|(k, e)| (k.clone(), sub(&k, &e))).collect())
            }
            _ => return v.clone(),
        };
        out.marked(v.marks)
    }

    fn within(key: &str, d: Defaults) -> Defaults {
        let mut out = Defaults::default();
        if !d.is_empty() {
            out.kids.insert(key.into(), d);
        }
        out
    }
}

/// Stands in a stack type constraint for `providerconfig(name)`.
pub const PROVIDER: &str = "\u{1}providerconfig:";

/// Reads a type constraint, stopping at the first problem.
pub fn type_constraint(e: &Expr) -> Result<(Type, Defaults), Diag> {
    let mut diags = Vec::new();
    let t = parse(e, &mut diags);
    match diags.into_iter().next() {
        Some(d) => Err(d),
        None => Ok(t),
    }
}

/// Reads a type constraint and reports everything that is wrong with it. What
/// cannot be understood accepts any type.
pub fn parse(e: &Expr, diags: &mut Diags) -> (Type, Defaults) {
    let any = (Type::Dyn, Defaults::default());
    let bad = |diags: &mut Diags, d: String, r: Range| diags.push(Diag::error("Invalid type specification", d).at(r));
    let needs = |name: &str| match name {
        "object" => "The object type constructor requires one argument specifying the attribute types and values as a map.".into(),
        "tuple" => "The tuple type constructor requires one argument specifying the element types as a list.".into(),
        _ => format!("The {name} type constructor requires one argument specifying the element type."),
    };
    if let Some(k) = word(e) {
        if let Some(addr) = k.strip_prefix(PROVIDER) {
            let provider = crate::registry::ProviderAddr::source(addr);
            return (provider.map_or(Type::Dyn, |a| crate::stack::validate::provider_type(&a)), Defaults::default());
        }
        let t = match &*k {
            "string" => Type::Str,
            "number" => Type::Num,
            "bool" => Type::Bool,
            "any" => Type::Dyn,
            "list" | "set" | "map" | "object" | "tuple" => {
                bad(diags, needs(&k), e.r);
                Type::Dyn
            }
            _ => {
                bad(diags, format!("The keyword {} is not a valid type specification.", go_quote(&k)), e.r);
                Type::Dyn
            }
        };
        return (t, Defaults::default());
    }
    let Ek::Call { name, name_r, args, .. } = &e.k else {
        bad(diags, "A type specification is either a primitive type keyword (bool, number, string) or a complex type constructor call, like list(string).".into(), e.r);
        return any;
    };
    let parens = Range { start: name_r.end, ..e.r };
    match &**name {
        "bool" | "string" | "number" => {
            bad(diags, format!("Primitive type keyword {} does not expect arguments.", go_quote(name)), parens);
            return any;
        }
        "any" => {
            bad(diags, format!("Type constraint keyword {} does not expect arguments.", go_quote(name)), parens);
            return any;
        }
        "list" | "set" | "map" | "object" | "tuple" if args.len() != 1 => {
            let r = args.get(1).map_or(parens, |a| a.r.to(args[args.len() - 1].r));
            bad(diags, needs(name), r);
            return any;
        }
        _ => {}
    }
    match (&**name, args.first().map(|a| &a.k)) {
        ("list" | "set" | "map", _) => {
            let (t, d) = parse(&args[0], diags);
            (match &**name { "list" => Type::list(t), "set" => Type::set(t), _ => Type::map(t) }, Defaults::within("", d))
        }
        ("tuple", Some(Ek::Tuple(items))) => {
            let (mut ts, mut defs) = (Vec::new(), Defaults::default());
            for (i, x) in items.iter().enumerate() {
                let (t, d) = parse(x, diags);
                ts.push(t);
                defs.kids.extend(Defaults::within(&i.to_string(), d).kids);
            }
            (Type::Tuple(ts.into()), defs)
        }
        ("object", Some(Ek::Object(items))) => {
            let (mut o, mut defs) = (ObjType { attrs: BTreeMap::new(), optional: BTreeSet::new() }, Defaults::default());
            for (k, x) in items {
                let Some(key) = word(k) else {
                    bad(diags, "Object constructor map keys must be attribute names.".into(), k.r);
                    continue;
                };
                if o.attrs.contains_key(&key) {
                    bad(diags, "Object constructor map keys must be unique.".into(), k.r);
                    continue;
                }
                attribute(key, x, &mut o, &mut defs, diags);
            }
            (Type::Object(Arc::new(o)), defs)
        }
        ("object", _) => {
            bad(diags, "Object type constructor requires a map whose keys are attribute names and whose values are the corresponding attribute types.".into(), args[0].r);
            any
        }
        ("tuple", _) => {
            bad(diags, "Tuple type constructor requires a list of element types.".into(), args[0].r);
            any
        }
        ("optional", _) => {
            bad(diags, "Keyword \"optional\" is valid only as a modifier for object type attributes.".into(), *name_r);
            any
        }
        _ => {
            bad(diags, format!("Keyword {} is not a valid type constructor.", go_quote(name)), e.r);
            any
        }
    }
}

/// One attribute of an object type, which may be optional.
fn attribute(key: Str, x: &Expr, o: &mut ObjType, defs: &mut Defaults, diags: &mut Diags) {
    let (mut inner, mut default) = (x, None);
    if let Ek::Call { name, name_r, args, .. } = &x.k {
        if &**name == "optional" {
            let parens = Range { start: name_r.end, ..x.r };
            let bad = |d: &str| Diag::error("Invalid type specification", d).at(parens);
            let Some(t) = args.first() else {
                return diags.push(bad("Optional attribute modifier requires the attribute type as its argument."));
            };
            inner = t;
            match &args[1..] {
                [] => drop(o.optional.insert(key.clone())),
                [d] => match eval::eval(d, &Static) {
                    Ok(v) => {
                        o.optional.insert(key.clone());
                        default = Some((v, d.r));
                    }
                    Err(e) => diags.push(e.into()),
                },
                _ => diags.push(bad("Optional attribute modifier expects at most two arguments: the attribute type, and a default value.")),
            }
        }
    }
    let (t, d) = parse(inner, diags);
    if let Some((v, r)) = default {
        match d.apply(&v).convert(&t) {
            Ok(v) => drop(defs.attrs.insert(key.clone(), v)),
            Err(m) => diags.push(Diag::error("Invalid default value for optional attribute", format!("This default value is not compatible with the attribute's type constraint: {m}.")).at(r)),
        }
    }
    defs.kids.extend(Defaults::within(&key, d).kids);
    o.attrs.insert(key, t);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hcl;
    use crate::json::Json;

    #[test]
    fn optional_defaults_apply_at_every_level() {
        let e = hcl::parse_expr(hcl::add_source("t", r#"map(object({ a = optional(string, "x"), b = optional(object({ c = optional(number, 3) }), {}) }))"#)).unwrap();
        let (ty, d) = type_constraint(&e).unwrap();
        let v = Value::from_plain_json(&Json::parse(r#"{"k":{},"l":{"a":"y","b":{"c":1}}}"#).unwrap());
        let got = d.apply(&v).convert(&ty).unwrap().to_plain_json().compact();
        assert_eq!(got, r#"{"k":{"a":"x","b":{"c":3}},"l":{"a":"y","b":{"c":1}}}"#);
    }

    #[test]
    fn every_problem_of_a_type_is_reported() {
        let e = hcl::parse_expr(hcl::add_source("t", "object({ a = optional(string, 1, 2), b = list, \"c\" = string, d = optional(number, \"x\"), d = any })")).unwrap();
        let mut diags = Vec::new();
        parse(&e, &mut diags);
        assert_eq!(diags.len(), 5);
    }
}
