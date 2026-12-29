//! Checks on what providers say objects will be, and what they then are.

use crate::schema::{Attr, Block, NestedAttrs, Nesting};
use crate::value::{go_quote, Type, Value, V, SENSITIVE};

/// One problem, at a place written the way it follows a resource address.
type Problems = Vec<(String, String)>;

/// What is wrong with a plan given what was configured and what was there.
pub fn plan_valid(s: &Block, prior: &Value, config: &Value, planned: &Value) -> Vec<(String, String)> {
    let mut out = Vec::new();
    valid_block(s, prior, config, planned, "", &mut out);
    out
}

/// What differs between a planned object and the one that came to be, other
/// than what was still unknown when it was planned.
pub fn compatible(s: &Block, planned: &Value, actual: &Value) -> Vec<(String, String)> {
    let mut out = Vec::new();
    compatible_block(s, planned, actual, "", &mut out);
    out
}

/// Whether a value is one that the planned one allows.
pub fn values_compatible(planned: &Value, actual: &Value) -> bool {
    let mut out = Vec::new();
    compatible_value(planned, actual, "", &mut out);
    out.is_empty()
}

fn at(path: &str, name: &str) -> String {
    format!("{path}.{name}")
}

fn index(path: &str, i: usize) -> String {
    format!("{path}[{i}]")
}

fn keyed(path: &str, key: &str) -> String {
    format!("{path}[{}]", go_quote(key))
}

/// A member of an object, null if the object is null or unknown.
fn member(v: &Value, name: &str, ty: &Type) -> Value {
    match v.entries().and_then(|m| m.get(name)) {
        Some(x) => x.clone(),
        None if !v.is_known() => Value::unknown(ty.clone()),
        None => Value::null(ty.clone()),
    }
}

fn element(v: &Value, i: usize, ty: &Type) -> Value {
    v.seq().get(i).cloned().unwrap_or_else(|| Value::null(ty.clone()))
}

fn nothing() -> Value {
    Value::null(Type::Dyn)
}

fn is_map(ty: &Type) -> bool {
    matches!(ty, Type::Map(_))
}

// ---- Validity of a plan ----

/// Reports the two ways presence can disagree. False when nothing further
/// needs looking at.
fn present(config: &Value, planned: &Value, path: &str, out: &mut Problems) -> bool {
    if planned.is_null() && !config.is_null() {
        out.push((path.into(), "planned for absence but config wants existence".into()));
        return false;
    }
    if config.is_null() && !planned.is_null() {
        out.push((path.into(), "planned for existence but config wants absence".into()));
        return false;
    }
    !planned.is_null()
}

fn valid_block(s: &Block, prior: &Value, config: &Value, planned: &Value, path: &str, out: &mut Problems) {
    if !present(config, planned, path, out) {
        return;
    }
    valid_attrs(&s.attrs, prior, config, planned, path, out);
    for (name, nb) in &s.blocks {
        let path = at(path, name);
        let ty = nb.block.ty();
        let planned = member(planned, name, &Type::Dyn);
        let config = member(config, name, &Type::Dyn);
        let prior = member(prior, name, &Type::Dyn);
        if nb.nesting != Nesting::Single && planned.is_null() {
            let mode = match nb.nesting {
                Nesting::List => "list",
                Nesting::Map => "map",
                Nesting::Set => "set",
                _ => "group",
            };
            out.push((path, format!("attribute representing a {mode} of nested blocks must be empty to indicate no blocks, not null")));
            continue;
        }
        if planned.raw_eq(&config) {
            continue;
        }
        if !config.is_known() {
            out.push((path, format!("planned value {} for unknown dynamic block", spelled(&planned))));
            continue;
        }
        if config.is_null() && nb.block.computed {
            continue;
        }
        if !planned.is_known() {
            let what = if nb.block.computed { "configured" } else { "non-computed" };
            out.push((path, format!("planned unknown value for {what} block")));
            continue;
        }
        const UNKNOWN_ELEMENT: &str = "element representing nested block must not be unknown itself; set nested attribute values to unknown instead";
        match nb.nesting {
            Nesting::Single | Nesting::Group => valid_block(&nb.block, &prior, &config, &planned, &path, out),
            Nesting::List => {
                let (n, m) = (planned.seq().len(), config.seq().len());
                if n != m {
                    out.push((path, format!("block count in plan ({n}) disagrees with count in config ({m})")));
                    continue;
                }
                for (i, p) in planned.seq().iter().enumerate() {
                    let path = index(&path, i);
                    if !p.is_known() {
                        out.push((path, UNKNOWN_ELEMENT.into()));
                        continue;
                    }
                    valid_block(&nb.block, &element(&prior, i, &ty), &element(&config, i, &ty), p, &path, out);
                }
            }
            Nesting::Map => {
                let empty = Default::default();
                let (p, c) = (planned.entries().unwrap_or(&empty), config.entries().unwrap_or(&empty));
                let map = is_map(&planned.ty);
                if map && p.len() != c.len() {
                    out.push((path, format!("block count in plan ({}) disagrees with count in config ({})", p.len(), c.len())));
                    continue;
                }
                for (k, x) in p {
                    let inside = if map { keyed(&path, k) } else { at(&path, k) };
                    let Some(configured) = c.get(k) else {
                        out.push((if map { inside } else { path.clone() }, format!("block key {} from plan is not present in config", go_quote(k))));
                        continue;
                    };
                    if !x.is_known() {
                        out.push((inside, UNKNOWN_ELEMENT.into()));
                        continue;
                    }
                    let before = prior.entries().and_then(|m| m.get(k)).cloned().unwrap_or_else(nothing);
                    valid_block(&nb.block, &before, configured, x, &inside, out);
                }
                for k in c.keys().filter(|k| !p.contains_key(*k)) {
                    out.push((path.clone(), format!("block key {} from config is not present in plan", go_quote(k))));
                }
            }
            Nesting::Set => {
                for _ in planned.seq().iter().filter(|x| !x.is_known()) {
                    out.push((format!("{path}[...]"), UNKNOWN_ELEMENT.into()));
                }
            }
        }
    }
}

fn valid_attrs(attrs: &std::collections::BTreeMap<crate::value::Str, Attr>, prior: &Value, config: &Value, planned: &Value, path: &str, out: &mut Problems) {
    for (name, a) in attrs {
        let (prior, config, planned) = (member(prior, name, &a.ty), member(config, name, &a.ty), member(planned, name, &a.ty));
        valid_value(a, &prior, &config, &planned, &at(path, name), out);
    }
}

fn valid_value(a: &Attr, prior: &Value, config: &Value, planned: &Value, path: &str, out: &mut Problems) {
    if planned.raw_eq(config) {
        return;
    }
    if planned.raw_eq(prior) && !prior.is_null() && !config.is_null() {
        return;
    }
    let mut say = |why: String| out.push((path.to_string(), why));
    if a.write_only {
        if !planned.is_null() {
            say("planned value for write-only attribute is not null".into());
        }
        return;
    }
    if a.computed && (!a.optional || config.is_null()) {
        return;
    }
    if config.is_null() && !planned.is_null() {
        return say(match a.sensitive {
            true => "sensitive planned value for a non-computed attribute".into(),
            false => format!("planned value {} for a non-computed attribute", spelled(planned)),
        });
    }
    if let Some(n) = &a.nested {
        return valid_object(n, prior, config, planned, path, out);
    }
    say(match (prior.is_null(), a.sensitive) {
        (true, true) => "sensitive planned value does not match config value".into(),
        (true, false) => format!("planned value {} does not match config value {}", spelled(planned), spelled(config)),
        (false, true) => "sensitive planned value does not match config value nor prior value".into(),
        (false, false) => format!("planned value {} does not match config value {} nor prior value {}", spelled(planned), spelled(config), spelled(prior)),
    });
}

fn valid_object(s: &NestedAttrs, prior: &Value, config: &Value, planned: &Value, path: &str, out: &mut Problems) {
    if planned.is_null() && !config.is_null() {
        return out.push((path.into(), "planned for absence but config wants existence".into()));
    }
    if config.is_null() && !planned.is_null() {
        return out.push((path.into(), "planned for existence but config wants absence".into()));
    }
    if !config.is_null() && !planned.is_known() {
        return out.push((path.into(), "planned unknown for configured value".into()));
    }
    if planned.is_null() {
        return;
    }
    let count = |out: &mut Problems, n: usize, m: usize| {
        out.push((path.into(), format!("count in plan (cty.NumberIntVal({n})) disagrees with count in config (cty.NumberIntVal({m}))")));
    };
    match s.nesting {
        Nesting::Single | Nesting::Group => valid_attrs(&s.attrs, prior, config, planned, path, out),
        Nesting::List => {
            if !planned.is_known() && !config.is_known() {
                return;
            }
            let (n, m) = (planned.seq().len(), config.seq().len());
            if n != m {
                return count(out, n, m);
            }
            for (i, x) in planned.seq().iter().enumerate() {
                let before = prior.seq().get(i).cloned().unwrap_or_else(nothing);
                valid_attrs(&s.attrs, &before, &element(config, i, &Type::Dyn), x, &index(path, i), out);
            }
        }
        Nesting::Map => {
            if !planned.is_known() && !config.is_known() {
                return;
            }
            let empty = Default::default();
            let (p, c) = (planned.entries().unwrap_or(&empty), config.entries().unwrap_or(&empty));
            if p.len() != c.len() {
                return count(out, p.len(), c.len());
            }
            for (k, x) in p {
                let Some(configured) = c.get(k) else {
                    out.push((path.into(), format!("map key {} from plan is not present in config", go_quote(k))));
                    continue;
                };
                let before = prior.entries().and_then(|m| m.get(k)).cloned().unwrap_or_else(nothing);
                valid_attrs(&s.attrs, &before, configured, x, &at(path, k), out);
            }
            for k in c.keys().filter(|k| !p.contains_key(*k)) {
                out.push((path.into(), format!("map key {} from config is not present in plan", go_quote(k))));
            }
        }
        Nesting::Set => {
            // Unknown elements may yet turn out to be equal to one another.
            if !planned.length().may_be(&config.length()) {
                count(out, planned.seq().len(), config.seq().len());
            }
        }
    }
}

// ---- Consistency of a result ----

fn compatible_block(s: &Block, planned: &Value, actual: &Value, path: &str, out: &mut Problems) {
    let root = if path.is_empty() { "Root object " } else { "" };
    if planned.is_null() && !actual.is_null() {
        return out.push((path.into(), format!("{root}was absent, but now present")));
    }
    if actual.is_null() && !planned.is_null() {
        return out.push((path.into(), format!("{root}was present, but now absent")));
    }
    if planned.is_null() {
        return;
    }
    for (name, a) in &s.attrs {
        let (p, x) = (member(planned, name, &a.ty), member(actual, name, &a.ty));
        let path = at(path, name);
        let secret = a.sensitive || (p.deep_marks() | x.deep_marks()) & SENSITIVE != 0;
        let mut found = Vec::new();
        compatible_value(&p.unmark_deep(), &x.unmark_deep(), &path, &mut found);
        match secret {
            true if !found.is_empty() => out.push((path, "inconsistent values for sensitive attribute".into())),
            true => {}
            false => out.extend(found),
        }
    }
    for (name, nb) in &s.blocks {
        let ty = nb.block.ty();
        let (p, x) = (member(planned, name, &Type::Dyn), member(actual, name, &Type::Dyn));
        let path = at(path, name);
        if nb.block.computed {
            if x.is_null() && nb.nesting != Nesting::Single {
                return out.push((path, "null block value after apply".into()));
            }
            if !p.is_known() {
                return compatible_value(&p, &x, "", out);
            }
        }
        match nb.nesting {
            Nesting::Single | Nesting::Group => {
                if p.is_known() || !x.is_null() {
                    compatible_block(&nb.block, &p, &x, &path, out);
                }
            }
            _ if !p.is_known() || !x.is_known() || p.is_null() || x.is_null() => {}
            Nesting::List => {
                let (n, m) = (p.seq().len(), x.seq().len());
                if n != m {
                    out.push((path, format!("block count changed from {n} to {m}")));
                    continue;
                }
                for (i, v) in p.seq().iter().enumerate() {
                    compatible_block(&nb.block, v, &element(&x, i, &ty), &index(&path, i), out);
                }
            }
            Nesting::Map => {
                let empty = Default::default();
                let (before, after) = (p.entries().unwrap_or(&empty), x.entries().unwrap_or(&empty));
                if is_map(&p.ty) {
                    if before.len() != after.len() {
                        out.push((path, format!("block count changed from {} to {}", before.len(), after.len())));
                        continue;
                    }
                    for (k, v) in before {
                        if let Some(now) = after.get(k) {
                            compatible_block(&nb.block, v, now, &keyed(&path, k), out);
                        }
                    }
                    continue;
                }
                for (k, v) in before {
                    match after.get(k) {
                        Some(now) => compatible_block(&nb.block, v, now, &at(&path, k), out),
                        None => out.push((path.clone(), format!("block key {} has vanished", go_quote(k)))),
                    }
                }
                for k in after.keys().filter(|k| !before.contains_key(*k)) {
                    out.push((path.clone(), format!("new block key {} has appeared", go_quote(k))));
                }
            }
            Nesting::Set => {
                correlate(p.seq(), x.seq(), &path, out, |a, b| {
                    let mut found = Vec::new();
                    compatible_block(&nb.block, a, b, &path, &mut found);
                    found.is_empty()
                });
                let (n, m) = (p.seq().len(), x.seq().len());
                if n < m {
                    out.push((path, format!("block set length changed from {n} to {m}")));
                }
            }
        }
    }
}

/// Each planned element must match some actual one, and the other way round.
fn correlate(planned: &[Value], actual: &[Value], path: &str, out: &mut Problems, same: impl Fn(&Value, &Value) -> bool) {
    let (mut a, mut b) = (vec![false; planned.len()], vec![false; actual.len()]);
    for (i, x) in planned.iter().enumerate() {
        for (j, y) in actual.iter().enumerate() {
            if !(a[i] && b[j]) && same(x, y) {
                a[i] = true;
                b[j] = true;
            }
        }
    }
    let before = out.len();
    for (x, _) in planned.iter().zip(&a).filter(|(_, found)| !**found) {
        out.push((path.into(), format!("planned set element {} does not correlate with any element in actual", spelled(x))));
    }
    if out.len() > before {
        return;
    }
    for (x, _) in actual.iter().zip(&b).filter(|(_, found)| !**found) {
        out.push((path.into(), format!("actual set element {} does not correlate with any element in plan", spelled(x))));
    }
}

fn compatible_value(planned: &Value, actual: &Value, path: &str, out: &mut Problems) {
    if planned.ty == Type::Dyn {
        return;
    }
    if !crate::refine::conforms(&actual.ty, &planned.ty) {
        return out.push((path.into(), format!("wrong final value type: {}", crate::value::mismatch(&actual.ty, &planned.ty))));
    }
    let mut say = |why: String| out.push((path.to_string(), why));
    if !planned.is_known() {
        if !planned.may_be(actual) {
            say(format!("final value {} does not conform to planning placeholder {}", spelled(actual), spelled(planned)));
        }
        return;
    }
    if actual.is_null() {
        if !planned.is_null() {
            say(format!("was {}, but now null", spelled(planned)));
        }
        return;
    }
    if planned.is_null() {
        return say(format!("was null, but now {}", spelled(actual)));
    }
    if !actual.is_known() {
        return say("was known, but now unknown".into());
    }
    match &planned.ty {
        Type::Bool | Type::Num | Type::Str => {
            if !planned.raw_eq(actual) {
                say(format!("was {}, but now {}", spelled(planned), spelled(actual)));
            }
        }
        Type::List(_) | Type::Tuple(_) => {
            let (p, x) = (planned.seq(), actual.seq());
            for (i, v) in p.iter().enumerate() {
                match x.get(i) {
                    Some(now) => compatible_value(v, now, &index(path, i), out),
                    None => out.push((path.into(), format!("element {i} has vanished"))),
                }
            }
            for i in p.len()..x.len() {
                out.push((path.into(), format!("new element {i} has appeared")));
            }
        }
        Type::Map(_) => {
            let empty = Default::default();
            let (p, x) = (planned.entries().unwrap_or(&empty), actual.entries().unwrap_or(&empty));
            for (k, v) in p {
                match x.get(k) {
                    Some(now) => compatible_value(v, now, &keyed(path, k), out),
                    None => out.push((path.into(), format!("element {} has vanished", go_quote(k)))),
                }
            }
            for k in x.keys().filter(|k| !p.contains_key(*k)) {
                out.push((path.into(), format!("new element {} has appeared", go_quote(k))));
            }
        }
        Type::Object(o) => {
            for (k, t) in &o.attrs {
                compatible_value(&member(planned, k, t), &member(actual, k, t), &at(path, k), out);
            }
        }
        Type::Set(_) => {
            correlate(planned.seq(), actual.seq(), path, out, |a, b| {
                let mut found = Vec::new();
                compatible_value(a, b, path, &mut found);
                found.is_empty()
            });
            let (n, m) = (planned.seq().len(), actual.seq().len());
            if n < m {
                out.push((path.into(), format!("length changed from {n} to {m}")));
            }
        }
        Type::Dyn => {}
    }
}

// ---- Values as these reports write them ----

fn spelled_type(t: &Type) -> String {
    match t {
        Type::Dyn => "cty.DynamicPseudoType".into(),
        Type::Bool => "cty.Bool".into(),
        Type::Num => "cty.Number".into(),
        Type::Str => "cty.String".into(),
        Type::List(e) => format!("cty.List({})", spelled_type(e)),
        Type::Set(e) => format!("cty.Set({})", spelled_type(e)),
        Type::Map(e) => format!("cty.Map({})", spelled_type(e)),
        Type::Tuple(t) => format!("cty.Tuple([]cty.Type{{{}}})", t.iter().map(spelled_type).collect::<Vec<_>>().join(", ")),
        Type::Object(o) if o.attrs.is_empty() => "cty.EmptyObject".into(),
        Type::Object(o) => format!("cty.Object(map[string]cty.Type{{{}}})", o.attrs.iter().map(|(k, t)| format!("{}:{}", go_quote(k), spelled_type(t))).collect::<Vec<_>>().join(", ")),
    }
}

/// A value the way the original prints one.
pub fn spelled(v: &Value) -> String {
    let list = |s: &[Value]| s.iter().map(spelled).collect::<Vec<_>>().join(", ");
    match &v.v {
        V::Null => format!("cty.NullVal({})", spelled_type(&v.ty)),
        V::Unknown(_) if v.ty == Type::Dyn => "cty.DynamicVal".into(),
        V::Unknown(_) => format!("cty.UnknownVal({})", spelled_type(&v.ty)),
        V::Bool(true) => "cty.True".into(),
        V::Bool(false) => "cty.False".into(),
        V::Num(_) => {
            let n = v.to_plain_json().compact();
            let kind = if n.contains(['.', 'e']) { "Float" } else { "Int" };
            format!("cty.Number{kind}Val({n})")
        }
        V::Str(s) => format!("cty.StringVal({})", go_quote(s)),
        V::Seq(s) => match &v.ty {
            Type::Tuple(_) if s.is_empty() => "cty.EmptyTupleVal".into(),
            Type::Tuple(_) => format!("cty.TupleVal([]cty.Value{{{}}})", list(s)),
            Type::Set(e) if s.is_empty() => format!("cty.SetValEmpty({})", spelled_type(e)),
            Type::Set(_) => format!("cty.SetVal([]cty.Value{{{}}})", list(s)),
            Type::List(e) if s.is_empty() => format!("cty.ListValEmpty({})", spelled_type(e)),
            _ => format!("cty.ListVal([]cty.Value{{{}}})", list(s)),
        },
        V::Map(m) => {
            let body = m.iter().map(|(k, x)| format!("{}:{}", go_quote(k), spelled(x))).collect::<Vec<_>>().join(", ");
            match &v.ty {
                Type::Map(e) if m.is_empty() => format!("cty.MapValEmpty({})", spelled_type(e)),
                Type::Map(_) => format!("cty.MapVal(map[string]cty.Value{{{body}}})"),
                _ if m.is_empty() => "cty.EmptyObjectVal".into(),
                _ => format!("cty.ObjectVal(map[string]cty.Value{{{body}}})"),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn schema() -> Block {
        let attr = |computed| Attr { ty: Type::Str, nested: None, required: false, optional: true, computed, sensitive: false, write_only: false, deprecated: None };
        Block { attrs: [("a".into(), attr(false)), ("b".into(), attr(true))].into_iter().collect(), ..Block::default() }
    }

    fn object(a: Value, b: Value) -> Value {
        Value::object([("a".into(), a), ("b".into(), b)].into_iter().collect())
    }

    #[test]
    fn plans_may_only_fill_in_what_is_computed() {
        let (none, unknown) = (Value::null(Type::Str), Value::unknown(Type::Str));
        let config = object(Value::str("x"), none.clone());
        let prior = Value::null(schema().ty());
        assert!(plan_valid(&schema(), &prior, &config, &object(Value::str("x"), unknown)).is_empty());
        let changed = plan_valid(&schema(), &prior, &config, &object(Value::str("y"), none));
        assert_eq!(changed, [(".a".to_string(), "planned value cty.StringVal(\"y\") does not match config value cty.StringVal(\"x\")".to_string())]);
    }

    #[test]
    fn results_keep_what_the_plan_knew() {
        let planned = object(Value::str("x"), Value::unknown(Type::Str));
        assert!(compatible(&schema(), &planned, &object(Value::str("x"), Value::str("z"))).is_empty());
        let lost = compatible(&schema(), &planned, &object(Value::null(Type::Str), Value::str("z")));
        assert_eq!(lost, [(".a".to_string(), "was cty.StringVal(\"x\"), but now null".to_string())]);
    }
}
