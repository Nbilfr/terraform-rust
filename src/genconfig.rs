//! Writes configuration for objects that already exist.

use crate::diag::{Diag, Diags};
use crate::ephemeral::literal;
use crate::json::Json;
use crate::schema::{Attr, Block, Nesting};
use crate::value::{go_quote, Str, Type, Value};
use std::collections::BTreeMap;
use std::path::Path;

/// Reduces an object to what a configuration could have said about it, for
/// providers that do not do this themselves.
pub fn arguments(s: &Block, v: &Value) -> Value {
    let Some(m) = v.entries() else { return v.clone() };
    Value::object(m.iter().map(|(k, x)| {
        let hidden = &**k == "id" && s.attrs.get(k).is_some_and(|a| a.computed && a.optional);
        (k.clone(), if hidden { Value::null(x.ty.clone()) } else { member(&s.attrs, Some(s), k, x) })
    }).collect())
}

fn member(attrs: &BTreeMap<Str, Attr>, block: Option<&Block>, k: &Str, v: &Value) -> Value {
    let null = || Value::null(v.ty.clone());
    if v.is_null() {
        return v.clone();
    }
    if let Some(a) = attrs.get(k) {
        if a.deprecated.is_some() || (a.computed && !a.optional) || (a.optional && v.as_str() == Some("")) {
            return null();
        }
        return match &a.nested {
            Some(n) => elements(n.nesting, v, &|x| inner(&n.attrs, None, x)),
            None => v.clone(),
        };
    }
    match block.and_then(|b| b.blocks.get(k)) {
        Some(b) if b.block.deprecated.is_some() => null(),
        Some(b) => elements(b.nesting, v, &|x| inner(&b.block.attrs, Some(&b.block), x)),
        None => v.clone(),
    }
}

fn inner(attrs: &BTreeMap<Str, Attr>, block: Option<&Block>, v: &Value) -> Value {
    v.entries().map_or_else(|| v.clone(), |m| Value::object(m.iter().map(|(k, x)| (k.clone(), member(attrs, block, k, x))).collect()))
}

fn elements(n: Nesting, v: &Value, f: &dyn Fn(&Value) -> Value) -> Value {
    let all = |v: &[Value]| v.iter().map(f).collect::<Vec<_>>();
    match (n, &v.ty) {
        (Nesting::Single | Nesting::Group, _) => f(v),
        (_, Type::List(t)) => Value::list((**t).clone(), all(v.seq())),
        (_, Type::Set(t)) => Value::set((**t).clone(), all(v.seq())),
        (_, Type::Map(t)) => Value::map((**t).clone(), v.entries().into_iter().flatten().map(|(k, x)| (k.clone(), f(x))).collect()),
        // Collections holding values of any type are tuples or objects.
        (Nesting::Map, _) => Value::object(v.entries().into_iter().flatten().map(|(k, x)| (k.clone(), f(x))).collect()),
        _ => Value::tuple(all(v.seq())),
    }
}

/// A resource block with these arguments, formatted.
pub fn resource(ty: &str, name: &str, s: &Block, provider: Option<String>, config: &Value) -> String {
    let mut out = format!("resource {} {} {{\n", go_quote(ty), go_quote(name));
    if let Some(p) = provider {
        out += &format!("provider = {p}\n");
    }
    write_attrs(&mut out, &s.attrs, config);
    write_blocks(&mut out, s, config);
    out.push('}');
    crate::fmt::format(&out)
}

/// An import block that names an object by its identity.
pub fn import(to: &str, provider: &str, identity: &Value) -> String {
    let mut out = format!("import {{\nto = {to}\nprovider = {provider}\nidentity = {{\n");
    for (k, v) in identity.entries().into_iter().flatten() {
        out += &format!("{k} = {}\n", expression(v));
    }
    out += "}\n}";
    crate::fmt::format(&out)
}

/// Text that is JSON reads better decoded.
fn expression(v: &Value) -> String {
    let mut out = String::new();
    let decoded = v.as_str().and_then(|s| Json::parse(s).ok()).filter(|j| matches!(j, Json::Null | Json::Arr(_) | Json::Obj(_)));
    match decoded {
        Some(j) => {
            out += "jsonencode(";
            literal(&Value::from_plain_json(&j), &mut out);
            out.push(')');
        }
        None => literal(v, &mut out),
    }
    out
}

fn get(v: &Value, k: &str) -> Value {
    v.attr(k).unwrap_or(Value::null(Type::Dyn))
}

fn write_attrs(out: &mut String, attrs: &BTreeMap<Str, Attr>, v: &Value) {
    for (n, a) in attrs {
        let x = get(v, n);
        if a.deprecated.is_some() || (a.computed && x.is_null()) {
            continue;
        }
        *out += &format!("{n} = ");
        match (&a.nested, x.is_null()) {
            (Some(t), _) if a.sensitive => *out += if matches!(t.nesting, Nesting::List | Nesting::Set) { "[] # sensitive" } else { "{} # sensitive" },
            (None, _) if a.sensitive => *out += "null # sensitive",
            (Some(_), true) => *out += "null",
            (Some(t), _) => match t.nesting {
                Nesting::Single | Nesting::Group => {
                    *out += "{\n";
                    write_attrs(out, &t.attrs, &x);
                    out.push('}');
                }
                Nesting::List | Nesting::Set => {
                    *out += "[\n";
                    for e in x.seq() {
                        *out += "{\n";
                        write_attrs(out, &t.attrs, e);
                        *out += "},\n";
                    }
                    out.push(']');
                }
                Nesting::Map => {
                    *out += "{\n";
                    for (k, e) in x.entries().into_iter().flatten() {
                        if crate::hcl::valid_identifier(k) { *out += k } else { literal(&Value::str(k), out) }
                        *out += " = {\n";
                        write_attrs(out, &t.attrs, e);
                        *out += "}\n";
                    }
                    out.push('}');
                }
            },
            (None, _) => *out += &expression(&x),
        }
        out.push('\n');
    }
}

fn write_blocks(out: &mut String, s: &Block, v: &Value) {
    for (n, b) in &s.blocks {
        let x = get(v, n);
        if x.is_null() {
            continue;
        }
        let mut one = |head: String, e: &Value| {
            *out += &format!("{head} {{\n");
            write_attrs(out, &b.block.attrs, e);
            write_blocks(out, &b.block, e);
            *out += "}\n";
        };
        match b.nesting {
            Nesting::Single | Nesting::Group => one(n.to_string(), &x),
            Nesting::List | Nesting::Set => x.seq().iter().for_each(|e| one(n.to_string(), e)),
            Nesting::Map => x.entries().into_iter().flatten().for_each(|(k, e)| one(format!("{n} {}", go_quote(k)), e)),
        }
    }
}

/// Generated configuration only ever goes into a new file.
pub fn check_target(p: &str) -> Result<(), Diags> {
    if Path::new(p).exists() {
        return Err(Diag::error("Target generated file already exists", "Terraform can only write generated config into a new file. Either choose a different target location or move all existing configuration out of the target file, delete it and try again.").into());
    }
    Ok(())
}

/// Writes generated blocks, each with the ID it came from if there was one.
pub fn write(p: &str, items: &[(Option<String>, String)]) -> Result<(), Diags> {
    check_target(p)?;
    let mut text = String::from("# __generated__ by Terraform\n# Please review these resources and move them into your main configuration files.\n");
    for (id, body) in items {
        text += &id.as_ref().map_or("\n# __generated__ by Terraform\n".into(), |i| format!("\n# __generated__ by Terraform from {}\n", go_quote(i)));
        text += body;
        text.push('\n');
    }
    let made = std::fs::OpenOptions::new().write(true).create_new(true).open(p).and_then(|mut f| std::io::Write::write_all(&mut f, text.as_bytes()));
    made.map_err(|e| Diag::error("Failed to create target generated file", format!("Terraform did not have permission to create the generated file ({p}) in the target directory. Please modify permissions over the target directory, and try again.\n\n{e}")).into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::schema::NestedBlock;

    fn attr(ty: Type, flags: &str) -> Attr {
        let f = |c| flags.contains(c);
        Attr { ty, nested: None, required: f('r'), optional: f('o'), computed: f('c'), sensitive: f('s'), write_only: false, deprecated: f('d').then(|| "".into()) }
    }

    #[test]
    fn writes_only_what_a_configuration_may_set() {
        let item = Block { attrs: [("size".into(), attr(Type::Num, "o")), ("uid".into(), attr(Type::Str, "c"))].into(), ..Block::default() };
        let attrs = [("id", "oc"), ("arn", "c"), ("doc", "o"), ("old", "od"), ("pw", "os"), ("empty", "o")];
        let s = Block {
            attrs: attrs.iter().map(|(n, f)| (Str::from(*n), attr(Type::Str, f))).collect(),
            blocks: [("disk".into(), NestedBlock { nesting: Nesting::List, block: item, min: 0, max: 0 })].into(),
            ..Block::default()
        };
        let j = r#"{"id":"i","arn":"a","doc":"{\"k\":[1]}","old":"x","pw":"p","empty":"","disk":[{"size":1,"uid":"u"}]}"#;
        let v = Value::from_json(&Json::parse(j).unwrap(), &s.ty()).unwrap();
        let got = resource("t_x", "n", &s, None, &arguments(&s, &v));
        assert_eq!(got, "resource \"t_x\" \"n\" {\n  doc = jsonencode({\n    k = [1]\n  })\n  empty = null\n  pw    = null # sensitive\n  disk {\n    size = 1\n  }\n}");
    }
}
