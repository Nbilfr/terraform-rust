//! Turns configuration bodies into values shaped by a schema.

use crate::core::{explain, facts};
use crate::diag::{Diag, Diags};
use crate::eval::{self, Scope};
use crate::hcl::{Body, Ek, Expr, Range, Step};
use crate::render::{PStep, Path};
use crate::schema::{Attr, Block, Nesting};
use crate::value::{go_quote, Str, Type, Value};
use std::collections::BTreeMap;

pub type Vars = Vec<(Str, Value)>;

/// The closest known name to a mistyped one.
pub fn suggest<'a>(got: &str, names: impl Iterator<Item = &'a str>) -> String {
    let best = names.map(|n| (distance(got, n), n)).filter(|(d, _)| *d < 3).min();
    best.map_or(String::new(), |(_, n)| format!(" Did you mean {}?", go_quote(n)))
}

pub fn distance(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for (i, x) in a.chars().enumerate() {
        let mut prev = std::mem::replace(&mut row[0], i + 1);
        for (j, y) in b.iter().enumerate() {
            let cost = (prev + (x != *y) as usize).min(row[j] + 1).min(row[j + 1] + 1);
            prev = std::mem::replace(&mut row[j + 1], cost);
        }
    }
    row[b.len()]
}

/// Reads a block. Without details of an error, it was reported already.
pub fn decode(body: &Body, s: &Block, header: Range, scope: &dyn Scope, vars: &Vars) -> Result<Value, Diags> {
    if !scope.check(body, s) {
        return Err(Diags::new());
    }
    shape(body, s, header, scope, vars)
}

fn shape(body: &Body, s: &Block, header: Range, scope: &dyn Scope, vars: &Vars) -> Result<Value, Diags> {
    let mut diags = Diags::new();
    let mut out: BTreeMap<Str, Value> = BTreeMap::new();
    for a in &body.attrs {
        if let Some(sa) = s.attrs.get(&a.name) {
            match eval::eval_with(&a.expr, scope, vars.clone()) {
                Ok(v) => match v.convert(&sa.constraint()) {
                    Ok(v) => {
                        let v = scope.passed(v, &a.expr);
                        out.insert(a.name.clone(), v);
                    }
                    Err(m) => {
                        // Iterators of dynamic blocks are not among the facts here.
                        let mut iterates = false;
                        a.expr.refs(&mut |root, _, _| iterates |= vars.iter().any(|v| v.0 == *root));
                        let known = if iterates { Vec::new() } else { facts(&a.expr, scope, vars, None) };
                        diags.push(Diag::error("Incorrect attribute value type", format!("Inappropriate value for attribute {}: {m}.", go_quote(&a.name))).at(a.expr.r).with(known));
                    }
                },
                Err(_) => diags.extend(eval::failures(&a.expr, scope, vars).into_iter().map(|e| explain(e, &a.expr, scope, vars))),
            }
        } else if let Some(b) = s.blocks.get(&a.name) {
            // JSON syntax cannot distinguish blocks from arguments.
            match eval::eval_with(&a.expr, scope, vars.clone()).map_err(|e| explain(e, &a.expr, scope, vars)).and_then(|v| {
                let want = match b.nesting {
                    Nesting::Single | Nesting::Group => optional(&b.block.ty()),
                    Nesting::List => Type::list(optional(&b.block.ty())),
                    Nesting::Set => Type::set(optional(&b.block.ty())),
                    Nesting::Map => Type::map(optional(&b.block.ty())),
                };
                let v = match (&want, v.entries()) {
                    (Type::List(_) | Type::Set(_), Some(_)) => Value::tuple(vec![v.clone()]),
                    _ => v,
                };
                v.convert(&want).map_err(|m| Diag::error("Unsupported argument", format!("Inappropriate value for block {}: {m}.", go_quote(&a.name))).at(a.expr.r).with(facts(&a.expr, scope, vars, None)))
            }) {
                Ok(v) => {
                    out.insert(a.name.clone(), v);
                }
                Err(d) => diags.push(d),
            }
        } else {
            let names = s.attrs.keys().chain(s.blocks.keys()).map(|k| &**k);
            diags.push(Diag::error("Unsupported argument", format!("An argument named {} is not expected here.{}", go_quote(&a.name), suggest(&a.name, names))).at(a.name_r));
        }
    }
    for (k, a) in &s.attrs {
        if let Some(v) = (!modern(s)).then(|| as_blocks(body, k, a, header, scope, vars, &mut diags)).flatten() {
            out.insert(k.clone(), v);
        }
        if a.required && !out.contains_key(k) && !body.attrs.iter().any(|x| x.name == *k) {
            diags.push(Diag::error("Missing required argument", format!("The argument {} is required, but no definition was found.", go_quote(k))).at(header));
        }
        out.entry(k.clone()).or_insert_with(|| Value::null(a.ty.clone()));
    }
    for (k, nb) in &s.blocks {
        if out.contains_key(k) {
            continue;
        }
        let ty = nb.block.ty();
        let mut items: Vec<(Option<Str>, Value)> = Vec::new();
        let (mut unknown, mut n) = (false, 0);
        for (b, label, vars, undecided) in expand(body, k, nb.nesting == Nesting::Map, scope, vars, &mut diags) {
            if undecided {
                unknown = true;
                continue;
            }
            n += 1;
            match shape(b, &nb.block, header_of(b, header), scope, &vars) {
                Ok(v) => items.push((label, v)),
                Err(e) => diags.extend(e),
            }
        }
        if !unknown {
            if n < nb.min {
                diags.push(if matches!(nb.nesting, Nesting::Single | Nesting::Group) || nb.max == 1 {
                    Diag::error(format!("Missing {k} block"), format!("A {k} block is required."))
                } else {
                    Diag::error(format!("Insufficient {k} blocks"), format!("At least {} {} blocks are required.", nb.min, go_quote(k)))
                }.at(header));
            }
            let max = if matches!(nb.nesting, Nesting::Single | Nesting::Group) { 1 } else { nb.max };
            if max > 0 && n > max {
                let at = body.blocks.iter().filter(|b| b.ty == *k).nth(max as usize).map_or(header, |b| b.header());
                diags.push(Diag::error(format!("Too many {k} blocks"), format!("No more than {max} {} blocks are allowed", go_quote(k))).at(at));
            }
        }
        let vals = |items: Vec<(Option<Str>, Value)>| items.into_iter().map(|(_, v)| v).collect::<Vec<_>>();
        let v = match nb.nesting {
            _ if unknown => Value::unknown(match nb.nesting {
                Nesting::Single | Nesting::Group => ty,
                Nesting::List | Nesting::Map if ty.has_dyn() => Type::Dyn,
                Nesting::List => Type::list(ty),
                Nesting::Set => Type::set(ty),
                Nesting::Map => Type::map(ty),
            }),
            Nesting::Single | Nesting::Group => items.pop().map_or_else(|| nb.empty(), |(_, v)| v),
            Nesting::List if ty.has_dyn() => Value::tuple(vals(items)),
            Nesting::List => Value::list(ty, vals(items)),
            Nesting::Set => Value::set(ty, vals(items)),
            Nesting::Map => {
                let m: BTreeMap<Str, Value> = items.into_iter().map(|(l, v)| (l.unwrap_or("".into()), v)).collect();
                if ty.has_dyn() { Value::object(m) } else { Value::map(ty, m) }
            }
        };
        out.insert(k.clone(), v);
    }
    // Arguments that may also be written as blocks.
    let repeatable: Vec<&Str> = if modern(s) {
        Vec::new()
    } else {
        s.attrs.iter().filter(|(k, a)| object_elem(&a.ty).is_some() && !body.attrs.iter().any(|x| x.name == **k)).map(|(k, _)| k).collect()
    };
    for b in &body.blocks {
        let dynamic = &*b.ty == "dynamic" && !s.blocks.contains_key("dynamic");
        if dynamic && b.labels.is_empty() {
            diags.push(Diag::error("Missing type for dynamic", "All dynamic blocks must have 1 labels (type).").at(brace(b.header())));
            continue;
        }
        let name = if dynamic { &b.labels[0].0 } else { &b.ty };
        let nested = s.blocks.get(name);
        if nested.is_none() && !repeatable.contains(&name) {
            // Generated blocks are refused without a suggestion.
            let hint = if dynamic {
                String::new()
            } else if s.attrs.contains_key(name) {
                format!(" Did you mean to define argument {}? If so, use the equals sign to assign it a value.", go_quote(name))
            } else {
                suggest(name, s.blocks.keys().chain(repeatable.iter().copied()).map(|k| &**k))
            };
            diags.push(Diag::error("Unsupported block type", format!("Blocks of type {} are not expected here.{hint}", go_quote(name))).at(b.ty_r));
            continue;
        }
        if dynamic {
            continue;
        }
        let want = usize::from(nested.is_some_and(|n| n.nesting == Nesting::Map));
        if b.labels.len() > want {
            let detail = if want == 0 { format!("No labels are expected for {name} blocks.") } else { format!("Only 1 labels (key) are expected for {name} blocks.") };
            diags.push(Diag::error(format!("Extraneous label for {name}"), detail).at(b.labels[want].1));
        } else if b.labels.len() < want {
            diags.push(Diag::error(format!("Missing key for {name}"), format!("All {name} blocks must have 1 labels (key).")).at(brace(b.header())));
        }
    }
    if crate::diag::has_errors(&diags) { Err(diags) } else { Ok(Value::object(out)) }
}

/// The same object type with every attribute optional.
fn optional(t: &Type) -> Type {
    match t {
        Type::Object(o) => {
            let mut o = (**o).clone();
            o.optional = o.attrs.keys().cloned().collect();
            Type::Object(o.into())
        }
        t => t.clone(),
    }
}

fn header_of(b: &Body, fallback: Range) -> Range {
    b.attrs.first().map_or(fallback, |a| a.name_r)
}

fn object_elem(t: &Type) -> Option<&Type> {
    match t {
        Type::List(e) | Type::Set(e) if matches!(**e, Type::Object(_)) => Some(e),
        _ => None,
    }
}

/// Whether a schema uses something the legacy plugin SDK could not express,
/// in which case block syntax is never taken for an argument.
pub fn modern(s: &Block) -> bool {
    let attr = |a: &Attr| {
        a.nested.is_some()
            || match &a.ty {
                Type::Tuple(_) | Type::Object(_) => true,
                Type::Map(e) if matches!(**e, Type::Object(_)) => true,
                Type::List(e) | Type::Set(e) | Type::Map(e) => match &**e {
                    Type::List(x) | Type::Set(x) | Type::Map(x) => !matches!(**x, Type::Str | Type::Num | Type::Bool),
                    _ => false,
                },
                _ => false,
            }
    };
    s.attrs.values().any(attr) || s.blocks.values().any(|n| modern(&n.block))
}

/// Some older resource types accept block syntax for list-of-object arguments.
fn as_blocks(body: &Body, name: &Str, a: &Attr, header: Range, scope: &dyn Scope, vars: &Vars, diags: &mut Diags) -> Option<Value> {
    let Type::Object(o) = object_elem(&a.ty)? else { return None };
    if body.attrs.iter().any(|x| x.name == *name) {
        return None;
    }
    let attrs = o.attrs.iter().map(|(k, t)| {
        (k.clone(), Attr { ty: t.clone(), nested: None, required: false, optional: true, computed: false, sensitive: false, write_only: false, deprecated: None })
    });
    let inner = Block { attrs: attrs.collect(), ..Block::default() };
    let mut items = Vec::new();
    let mut found = false;
    for (b, _, vars, undecided) in expand(body, name, false, scope, vars, diags) {
        found = true;
        if undecided {
            // Whatever is written in such a block is not known yet.
            let written = |k: &Str| b.attrs.iter().any(|x| x.name == *k) || b.blocks.iter().any(|x| x.ty == *k);
            let item = inner.attrs.iter().map(|(k, a)| (k.clone(), if written(k) { Value::unknown(a.ty.clone()) } else { Value::null(a.ty.clone()) }));
            items.push(Value::object(item.collect()));
            continue;
        }
        match shape(b, &inner, header, scope, &vars) {
            Ok(v) => items.push(v),
            Err(e) => diags.extend(e),
        }
    }
    found.then(|| Value::tuple(items).convert(&a.ty).ok()).flatten()
}

/// A block's body, label and variables, and whether how many there are is
/// still unknown.
type Expanded<'b> = (&'b Body, Option<Str>, Vars, bool);

/// Blocks of one type, including those generated by `dynamic` blocks.
fn expand<'b>(body: &'b Body, name: &Str, labeled: bool, scope: &dyn Scope, vars: &Vars, diags: &mut Diags) -> Vec<Expanded<'b>> {
    let mut out = Vec::new();
    for b in &body.blocks {
        if b.ty == *name {
            if b.labels.len() == usize::from(labeled) {
                out.push((&b.body, b.labels.first().map(|l| l.0.clone()), vars.clone(), false));
            }
            continue;
        }
        if &*b.ty != "dynamic" || b.labels.first().is_none_or(|l| l.0 != *name) {
            continue;
        }
        let mut fail = |s: &str, d: String, r: Range| diags.push(Diag::error(s, d).at(r));
        let mut sound = true;
        for a in &b.body.attrs {
            if !(matches!(&*a.name, "for_each" | "iterator") || labeled && &*a.name == "labels") {
                fail("Unsupported argument", format!("An argument named {} is not expected here.", go_quote(&a.name)), a.name_r);
                sound = false;
            }
        }
        for c in b.body.blocks.iter().filter(|c| &*c.ty != "content") {
            fail("Unsupported block type", format!("Blocks of type {} are not expected here.", go_quote(&c.ty)), c.ty_r);
            sound = false;
        }
        for required in ["for_each", "labels"] {
            if (required == "for_each" || labeled) && b.body.attr(required).is_none() {
                fail("Missing required argument", format!("The argument {} is required, but no definition was found.", go_quote(required)), b.header());
                sound = false;
            }
        }
        let Some(each) = b.body.attr("for_each").filter(|_| sound) else { continue };
        let mut contents = b.body.blocks.iter().filter(|c| &*c.ty == "content");
        let (content, extra) = (contents.next(), contents.next());
        let Some(content) = content else {
            fail("Missing dynamic content block", "A dynamic block must have a nested block of type \"content\" to describe the body of each generated block.".into(), b.header());
            continue;
        };
        if let Some(extra) = extra {
            fail("Extraneous dynamic content block", "Only one nested content block is allowed for each dynamic block.".into(), extra.header());
            continue;
        }
        let iter = b.body.attr("iterator").and_then(|a| a.expr.keyword().cloned()).unwrap_or(name.clone());
        let coll = match eval::eval_with(&each.expr, scope, vars.clone()) {
            Ok(v) => v,
            Err(e) => {
                diags.push(e.into());
                continue;
            }
        };
        if !coll.is_known() {
            out.push((&content.body, None, vars.clone(), true));
            continue;
        }
        let Some(items) = eval::iterate(&coll) else {
            let why = if coll.is_null() { "Cannot use a null value in for_each.".into() } else { format!("Cannot use a {} value in for_each. An iterable collection is required.", coll.ty.friendly()) };
            fail("Invalid dynamic for_each value", why, each.expr.r);
            continue;
        };
        for (k, v) in items {
            let mut vars = vars.clone();
            let item = [("key".into(), k), ("value".into(), v.marked(coll.marks))];
            vars.push((iter.clone(), Value::object(item.into_iter().collect())));
            let label = match b.body.attr("labels").map(|a| (eval::eval_with(&a.expr, scope, vars.clone()), a.expr.r)) {
                Some((Ok(v), _)) => v.seq().first().and_then(|v| v.as_str()).map(Str::from),
                Some((Err(e), _)) => {
                    diags.push(e.into());
                    None
                }
                None => None,
            };
            out.push((&content.body, label, vars, false));
        }
    }
    out
}

/// Visits every expression, along with iterator names bound around it.
pub fn exprs<'b>(body: &'b Body, bound: &mut Vec<Str>, f: &mut dyn FnMut(&'b Expr, &[Str])) {
    for a in &body.attrs {
        f(&a.expr, bound);
    }
    for b in &body.blocks {
        if &*b.ty != "dynamic" {
            exprs(&b.body, bound, f);
            continue;
        }
        for a in b.body.attrs.iter().filter(|a| &*a.name != "iterator" && &*a.name != "labels") {
            f(&a.expr, bound);
        }
        let iter = b.body.attr("iterator").and_then(|a| a.expr.keyword().cloned()).or(b.labels.first().map(|l| l.0.clone()));
        let n = bound.len();
        bound.extend(iter);
        if let Some(a) = b.body.attr("labels") {
            f(&a.expr, bound);
        }
        for c in &b.body.blocks {
            exprs(&c.body, bound, f);
        }
        bound.truncate(n);
    }
}

/// Where in the configuration a provider's complaint about a path belongs.
pub fn locate(body: &Body, header: Range, path: &Path) -> Range {
    let (mut body, mut at) = (body, header);
    let mut steps = path.iter().peekable();
    while let Some(PStep::Attr(n)) = steps.next() {
        if let Some(a) = body.attr(n) {
            return inside(&a.expr, &mut steps);
        }
        let i = match steps.peek() {
            Some(PStep::Index(k)) => k.as_num().and_then(|n| n.to_i64()).unwrap_or(0) as usize,
            _ => 0,
        };
        if matches!(steps.peek(), Some(PStep::Index(_))) {
            steps.next();
        }
        match body.blocks.iter().filter(|b| b.ty == *n).nth(i) {
            Some(b) => (body, at) = (&b.body, b.header()),
            None => break,
        }
    }
    brace(at)
}

/// The opening brace after a block header, where the body as a whole begins.
pub fn brace(r: Range) -> Range {
    let at = crate::hcl::source(r.file).and_then(|s| {
        let rest = s.text.get(r.end as usize..)?;
        let skip = rest.len() - rest.trim_start_matches([' ', '\t']).len();
        rest[skip..].starts_with('{').then_some(r.end + skip as u32)
    });
    at.map_or(r, |at| Range { start: at, end: at + 1, ..r })
}

fn inside<'p>(e: &Expr, steps: &mut impl Iterator<Item = &'p PStep>) -> Range {
    let next = match (&e.k, steps.next()) {
        (Ek::Object(items), Some(s)) => {
            let want = match s {
                PStep::Attr(n) => Some(&**n),
                PStep::Index(k) => k.as_str(),
            };
            items.iter().find(|(k, _)| match (&k.k, k.keyword()) {
                (_, Some(w)) => Some(&**w) == want,
                (Ek::Lit(v), _) => v.as_str() == want,
                _ => false,
            }).map(|(_, v)| v)
        }
        (Ek::Tuple(items), Some(PStep::Index(k))) => k.as_num().and_then(|n| n.to_i64()).and_then(|i| items.get(i as usize)),
        _ => None,
    };
    next.map_or(e.r, |e| inside(e, steps))
}

/// Attribute steps of a reference, stopping at the first index.
pub fn names(steps: &[Step]) -> Vec<&Str> {
    steps.iter().map_while(|s| match s {
        Step::Attr(n, _) => Some(n),
        _ => None,
    }).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::Static;
    use crate::hcl;
    use crate::schema::tests::attr;
    use crate::wire::Msg;

    fn schema() -> Block {
        let inner = Msg::new().msg(2, &attr("p", "\"number\"", &[4]));
        let nb = Msg::new().str(1, "rule").msg(2, &inner.0).int(3, 2).int(5, 2);
        let b = Msg::new().msg(2, &attr("name", "\"string\"", &[4])).msg(2, &attr("id", "\"string\"", &[6])).msg(3, &nb.0);
        Block::decode_schema(&Msg::new().msg(2, &b.0).0).unwrap()
    }

    fn run(t: &str) -> Result<String, String> {
        let b = hcl::parse_body(hcl::add_source("t", t)).unwrap();
        decode(&b, &schema(), b.end, &Static, &Vec::new()).map(|v| v.to_plain_json().compact()).map_err(|d| d.iter().map(|d| d.summary.clone()).collect::<Vec<_>>().join(";"))
    }

    #[test]
    fn blocks_and_dynamic_blocks_decode_together() {
        let got = run("name = 5\nrule {\n p = 1\n}\ndynamic \"rule\" {\n for_each = [7]\n content {\n p = rule.value + rule.key\n }\n}\n").unwrap();
        assert_eq!(got, r#"{"id":null,"name":"5","rule":[{"p":1},{"p":7}]}"#);
    }

    #[test]
    fn schema_violations_are_reported() {
        assert_eq!(run("").unwrap_err(), "Missing required argument");
        assert_eq!(run("name=\"a\"\nnme=1").unwrap_err(), "Unsupported argument");
        assert_eq!(run("name=\"a\"\nrul {\n}").unwrap_err(), "Unsupported block type");
        assert_eq!(run("name=\"a\"\nrule {\np=1\n}\nrule {\np=1\n}\nrule {\np=1\n}").unwrap_err(), "Too many rule blocks");
        assert_eq!(run("name=[]").unwrap_err(), "Incorrect attribute value type");
        assert_eq!(suggest("nmae", ["name", "other"].into_iter()), " Did you mean \"name\"?");
    }
}
