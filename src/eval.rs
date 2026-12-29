//! Expression evaluation with unknown values and sensitivity marks.

use crate::hcl::{Ek, Expr, ForExpr, Op, Range, Step, SynErr};
use crate::json::Json;
use crate::num::Num;
use crate::refine::Bound;
use crate::value::{go_quote, unify, Marks, Str, Type, Value, V};
use std::collections::BTreeMap;

pub type Res<T> = Result<T, SynErr>;

/// Supplies whatever lives outside an expression: named values and functions.
pub trait Scope {
    /// Resolves a reference, returning how many of `steps` it consumed.
    fn resolve(&self, root: &Str, steps: &[Step], r: Range) -> Res<(Value, usize)>;
    fn call(&self, name: &str, args: &[Value]) -> Result<Value, FnErr>;
    /// False inside a template, where no further template may be rendered.
    fn renders(&self) -> bool {
        true
    }
    /// The full name of a provider function written without its namespace.
    fn namespaced(&self, _: &str) -> Option<String> {
        None
    }
    /// Told of each expression whose value goes to a provider.
    fn passed(&self, v: Value, _: &Expr) -> Value {
        v
    }
    /// Whether the references in a block can be followed at all.
    fn check(&self, _: &crate::hcl::Body, _: &crate::schema::Block) -> bool {
        true
    }
}

#[derive(Debug)]
pub struct FnErr {
    /// Index of the offending argument, when one is to blame.
    pub arg: Option<usize>,
    pub msg: String,
    pub unknown_function: bool,
    /// The function may not be called where it was, whatever its arguments.
    pub refused: bool,
}

impl FnErr {
    pub fn new(msg: impl Into<String>) -> FnErr {
        FnErr { arg: None, msg: msg.into(), unknown_function: false, refused: false }
    }

    pub fn arg(i: usize, msg: impl Into<String>) -> FnErr {
        FnErr { arg: Some(i), msg: msg.into(), unknown_function: false, refused: false }
    }
}

pub struct Ctx<'a> {
    scope: &'a dyn Scope,
    /// Iteration variables, innermost last.
    vars: Vec<(Str, Value)>,
    splat: Vec<Value>,
}

fn null_operand<T>(r: Range) -> Res<T> {
    err("Operation failed", "Error during operation: argument must not be null.", r)
}

fn err<T>(summary: &str, detail: impl Into<String>, range: Range) -> Res<T> {
    Err(SynErr { summary: summary.into(), detail: detail.into(), range })
}

pub fn eval(e: &Expr, scope: &dyn Scope) -> Res<Value> {
    Ctx { scope, vars: Vec::new(), splat: Vec::new() }.eval(e)
}

pub fn eval_with(e: &Expr, scope: &dyn Scope, vars: Vec<(Str, Value)>) -> Res<Value> {
    Ctx { scope, vars, splat: Vec::new() }.eval(e)
}

/// Everything that keeps an expression from having a value. Parts that do not
/// depend on each other fail separately.
pub fn failures(e: &Expr, scope: &dyn Scope, vars: &[(Str, Value)]) -> Vec<SynErr> {
    let parts: Vec<&Expr> = match &e.k {
        Ek::Tuple(es) | Ek::Template(es) => es.iter().collect(),
        Ek::Object(items) => items.iter().flat_map(|(k, v)| [k, v].into_iter().skip(k.keyword().is_some() as usize)).collect(),
        Ek::Call { name, args, .. } if !matches!(name.strip_prefix("core::").unwrap_or(name), "try" | "can" | "convert") => args.iter().collect(),
        Ek::Bin(op, a, b) if !matches!(op, Op::And | Op::Or) => vec![a, b],
        Ek::Index(a, b) => vec![a, b],
        Ek::Paren(x) | Ek::Wrap(x) | Ek::Not(x) | Ek::Neg(x) | Ek::Join(x) | Ek::Rel(x, _) => vec![x],
        _ => Vec::new(),
    };
    let mut out: Vec<SynErr> = parts.into_iter().flat_map(|p| failures(p, scope, vars)).collect();
    if out.is_empty() {
        out.extend(eval_with(e, scope, vars.to_vec()).err());
    }
    out
}

impl Ctx<'_> {
    pub fn eval(&mut self, e: &Expr) -> Res<Value> {
        match &e.k {
            Ek::Lit(v) => Ok(v.clone()),
            Ek::Paren(e) | Ek::Wrap(e) => self.eval(e),
            Ek::SplatItem => Ok(self.splat.last().cloned().unwrap_or(Value::null(Type::Dyn))),
            Ek::Ref(root, steps) => {
                let local = self.vars.iter().rev().find(|(n, _)| n == root).map(|(_, v)| v.clone());
                let (v, used) = match local {
                    Some(v) => (v, 0),
                    None => self.scope.resolve(root, steps, e.r)?,
                };
                walk(v, &steps[used..], e.r)
            }
            Ek::Rel(src, steps) => {
                let v = self.eval(src)?;
                walk(v, steps, e.r)
            }
            Ek::Index(c, k) => {
                let (c, key) = (self.eval(c)?, self.eval(k)?);
                index(&c, &key, k.r)
            }
            Ek::Template(parts) => self.template(parts),
            Ek::Join(f) => {
                let v = self.eval(f)?;
                if !v.is_known() {
                    return Ok(Value::unknown(Type::Str).marked(v.marks));
                }
                let (mut out, mut marks) = (String::new(), v.marks);
                for p in v.seq() {
                    if p.is_null() {
                        return err("Invalid template interpolation value", "An iteration result is null. Cannot include a null value in a string template.", e.r);
                    }
                    let s = match p.convert(&Type::Str) {
                        Ok(s) => s,
                        Err(m) => return err("Invalid template interpolation value", format!("Cannot include one of the interpolation results into the string template: {m}."), e.r),
                    };
                    marks |= s.marks;
                    match s.as_str() {
                        Some(s) => out.push_str(s),
                        None => return Ok(Value::unknown(Type::Str).marked(marks)),
                    }
                }
                Ok(Value::str(out).marked(marks))
            }
            Ek::Tuple(items) => {
                Ok(Value::tuple(items.iter().map(|i| self.eval(i)).collect::<Res<_>>()?))
            }
            Ek::Object(items) => self.object(items),
            Ek::For(f) => self.for_expr(f, e.r),
            Ek::Splat { src, each, .. } => self.splat(src, each),
            Ek::Not(x) => {
                let v = self.operand(x, &Type::Bool, "unary")?;
                if v.is_null() {
                    return null_operand(e.r);
                }
                Ok(match v.as_bool() {
                    Some(b) => Value::bool(!b),
                    None => Value::unknown(Type::Bool).not_null(),
                }
                .marked(v.marks))
            }
            Ek::Neg(x) => {
                let v = self.operand(x, &Type::Num, "unary")?;
                if v.is_null() {
                    return null_operand(e.r);
                }
                Ok(match v.as_num() {
                    Some(n) => Value::num(n.neg()),
                    None => Value::unknown(Type::Num).not_null(),
                }
                .marked(v.marks))
            }
            Ek::Bin(op, a, b) => self.binary(*op, a, b, e.r),
            Ek::Cond(c, a, b) => self.cond(c, a, b, e.r),
            Ek::Call { name, name_r, args, expand } => self.call(name, *name_r, args, *expand, e.r),
        }
    }

    /// An operand converted to the type its operator wants. Null gets through,
    /// for the operation itself to refuse.
    fn operand(&mut self, e: &Expr, ty: &Type, side: &str) -> Res<Value> {
        let v = self.eval(e)?;
        match v.convert(ty) {
            Ok(v) => Ok(v),
            Err(m) => err("Invalid operand", format!("Unsuitable value for {side} operand: {m}."), e.r),
        }
    }

    fn binary(&mut self, op: Op, a: &Expr, b: &Expr, r: Range) -> Res<Value> {
        if matches!(op, Op::And | Op::Or) {
            let stop = op == Op::Or;
            let x = self.operand(a, &Type::Bool, "left")?;
            if x.as_bool() == Some(stop) {
                // What the other side fails to evaluate no longer matters, but
                // a value of the wrong type still does.
                if let Ok(y) = self.eval(b) {
                    if let Err(m) = y.convert(&Type::Bool) {
                        return err("Invalid operand", format!("Unsuitable value for right operand: {m}."), b.r);
                    }
                }
                return Ok(x);
            }
            let y = self.operand(b, &Type::Bool, "right")?;
            if y.as_bool() == Some(stop) {
                return Ok(Value::bool(stop).marked(x.marks | y.marks));
            }
            if x.is_null() || y.is_null() {
                return null_operand(r);
            }
            let out = match (x.as_bool(), y.as_bool()) {
                (Some(_), Some(_)) => Value::bool(!stop),
                _ => Value::unknown(Type::Bool).not_null(),
            };
            return Ok(out.marked(x.marks | y.marks));
        }
        if matches!(op, Op::Eq | Op::Ne) {
            let (x, y) = (self.eval(a)?, self.eval(b)?);
            // Nothing inside a value matters once the other side is null.
            let marks = if x.is_null() != y.is_null() { x.marks | y.marks } else { x.deep_marks() | y.deep_marks() };
            // Different primitive types compare unequal rather than converting.
            let out = match x.equals(&y) {
                Some(eq) => Value::bool(eq == (op == Op::Eq)),
                None => Value::unknown(Type::Bool).not_null(),
            };
            return Ok(out.marked(marks));
        }
        let (x, y) = (self.operand(a, &Type::Num, "left")?, self.operand(b, &Type::Num, "right")?);
        if x.is_null() || y.is_null() {
            return null_operand(r);
        }
        let marks = x.marks | y.marks;
        let compare = matches!(op, Op::Lt | Op::Gt | Op::Le | Op::Ge);
        let (Some(m), Some(n)) = (x.as_num(), y.as_num()) else {
            if !compare {
                return Ok(Value::unknown(Type::Num).not_null().marked(marks));
            }
            let less = if matches!(op, Op::Lt | Op::Le) { x.less(&y) } else { y.less(&x) };
            let sure = match less {
                // Not beyond it, but perhaps right at it.
                Some(false) | None if matches!(op, Op::Le | Op::Ge) => match (less, x.equals(&y)) {
                    (_, Some(true)) => Some(true),
                    (Some(false), Some(false)) => Some(false),
                    _ => None,
                },
                l => l,
            };
            return Ok(sure.map_or_else(|| Value::unknown(Type::Bool).not_null(), Value::bool).marked(marks));
        };
        let failed = |why: &str| err("Operation failed", format!("Error during operation: {why}."), r);
        let num = |n: Option<Num>| match n {
            Some(n) => Ok(Value::num(n)),
            None => failed("can't divide zero by zero or infinity by infinity"),
        };
        if m.is_inf() && n.is_inf() {
            let same = m.signum() == n.signum();
            if op == Op::Add && !same {
                return failed("can't add opposite infinities");
            }
            if op == Op::Sub && same {
                return failed("can't subtract infinity from itself");
            }
        }
        let out = match op {
            Op::Lt => Value::bool(m < n),
            Op::Gt => Value::bool(m > n),
            Op::Le => Value::bool(m <= n),
            Op::Ge => Value::bool(m >= n),
            Op::Add => Value::num(m.add(n)),
            Op::Sub => Value::num(m.sub(n)),
            Op::Mul => Value::num(m.mul(n)),
            Op::Div => num(m.div(n))?,
            _ => num(m.rem(n))?,
        };
        Ok(out.marked(marks))
    }

    fn cond(&mut self, c: &Expr, a: &Expr, b: &Expr, r: Range) -> Res<Value> {
        // Both arms are evaluated for their types, but only the chosen arm's
        // errors matter.
        let (x, y) = (self.eval(a), self.eval(b));
        let open = |v: &Res<Value>| v.as_ref().map_or(Value::unknown(Type::Dyn), Value::clone);
        let (xv, yv) = (open(&x), open(&y));
        let bare_null = |v: &Value| v.is_null() && v.ty == Type::Dyn && v.marks == 0;
        let ty = if bare_null(&xv) {
            Some(yv.ty.clone())
        } else if bare_null(&yv) {
            Some(xv.ty.clone())
        } else if xv.ty == Type::Dyn || yv.ty == Type::Dyn {
            Some(Type::Dyn)
        } else {
            unify(&[xv.ty.clone(), yv.ty.clone()])
        };
        let Some(ty) = ty else {
            return err(
                "Inconsistent conditional result types",
                format!("The true and false result expressions must have consistent types. {}", mismatch(&xv.ty, &yv.ty)),
                r,
            );
        };
        let cv = self.eval(c)?;
        if cv.is_null() {
            return err("Null condition", "The condition value is null. Conditions must either be true or false.", c.r);
        }
        let marks = cv.marks | xv.marks | yv.marks;
        if !cv.is_known() {
            return Ok(either(&xv, &yv, ty).marked(marks));
        }
        let Some(chosen) = cv.convert(&Type::Bool).ok().and_then(|v| v.as_bool()) else {
            return err("Incorrect condition type", "The condition expression must be of type bool.", c.r);
        };
        let (pick, at, side) = if chosen { (x?, a.r, "true") } else { (y?, b.r, "false") };
        match pick.convert(&ty) {
            Ok(v) => Ok(v.marked(marks)),
            Err(m) => err("Inconsistent conditional result types", format!("The {side} result value has the wrong type: {m}."), at),
        }
    }

    fn template(&mut self, parts: &[Expr]) -> Res<Value> {
        let (mut out, mut marks, mut unknown) = (String::new(), Marks::default(), false);
        for p in parts {
            let v = self.eval(p)?;
            if v.is_null() {
                return err("Invalid template interpolation value", "The expression result is null. Cannot include a null value in a string template.", p.r);
            }
            marks |= v.marks;
            if !v.is_known() {
                unknown = true;
                continue;
            }
            match v.convert(&Type::Str) {
                Ok(v) if !unknown => out.push_str(v.as_str().unwrap_or("")),
                Ok(_) => {}
                Err(m) => return err("Invalid template interpolation value", format!("Cannot include the given value in a string template: {m}."), p.r),
            }
        }
        if !unknown {
            return Ok(Value::str(out).marked(marks));
        }
        // What comes before the first unknown part is certain already.
        let cut = (0..=out.len().min(128)).rev().find(|i| out.is_char_boundary(*i)).unwrap_or(0);
        Ok(Value::unknown(Type::Str).refine(|r| drop(r.not_null().prefix(&out[..cut]))).marked(marks))
    }

    fn key(&mut self, v: &Value, r: Range, summary: &str) -> Res<Option<Str>> {
        if v.is_null() {
            return err(summary, "Can't use a null value as a key.", r);
        }
        match v.convert(&Type::Str) {
            Ok(v) => Ok(v.as_str().map(Into::into)),
            Err(m) => err(summary, format!("Can't use this value as a key: {m}."), r),
        }
    }

    fn object(&mut self, items: &[(Expr, Expr)]) -> Res<Value> {
        let (mut out, mut marks, mut known) = (BTreeMap::new(), Marks::default(), true);
        for (k, v) in items {
            let kv = match k.keyword() {
                Some(word) => Value::str(word),
                None => self.eval(k)?,
            };
            let v = self.eval(v)?;
            marks |= kv.marks;
            if kv.is_null() {
                return err("Null value as key", "Can't use a null value as a key.", k.r);
            }
            match self.key(&kv, k.r, "Incorrect key type")? {
                Some(k) => {
                    out.insert(k, v);
                }
                None => known = false,
            }
        }
        Ok(if known { Value::object(out) } else { Value::unknown(Type::Dyn) }.marked(marks))
    }

    fn for_expr(&mut self, f: &ForExpr, r: Range) -> Res<Value> {
        let coll = self.eval(&f.coll)?;
        if coll.is_null() {
            return err("Iteration over null value", "A null value cannot be used as the collection in a 'for' expression.", f.coll.r);
        }
        let mut marks = coll.marks;
        if !coll.is_known() {
            return Ok(Value::unknown(Type::Dyn).marked(marks));
        }
        let Some(items) = iterate(&coll) else {
            return err("Iteration over non-iterable value", format!("A value of type {} cannot be used as the collection in a 'for' expression.", coll.ty.friendly()), f.coll.r);
        };
        let depth = self.vars.len();
        let mut known = true;
        let mut seq = Vec::new();
        let mut obj: BTreeMap<Str, Value> = BTreeMap::new();
        let mut groups: BTreeMap<Str, Vec<Value>> = BTreeMap::new();
        for (k, v) in items {
            if let Some(name) = &f.key_var {
                self.vars.push((name.clone(), k));
            }
            self.vars.push((f.val_var.clone(), v));
            let keep = match &f.cond {
                None => true,
                Some(c) => {
                    let cv = self.eval(c)?;
                    marks |= cv.marks;
                    if cv.is_null() {
                        return err("Condition is null", "The value of the 'if' clause must not be null.", c.r);
                    }
                    match cv.convert(&Type::Bool) {
                        Err(m) => return err("Invalid 'for' condition", format!("The 'if' clause value is invalid: {m}."), c.r),
                        Ok(b) => b.as_bool().unwrap_or_else(|| {
                            known = false;
                            false
                        }),
                    }
                }
            };
            if keep {
                let val = self.eval(&f.val)?;
                match &f.key {
                    None => seq.push(val),
                    Some(ke) => {
                        let kv = self.eval(ke)?;
                        marks |= kv.marks;
                        match self.key(&kv, ke.r, "Invalid object key")? {
                            None => known = false,
                            Some(k) if f.group => groups.entry(k).or_default().push(val),
                            Some(k) => {
                                if obj.contains_key(&k) {
                                    return err("Duplicate object key", format!("Two different items produced the key {:?} in this 'for' expression. If duplicates are expected, use the ellipsis (...) after the value expression to enable grouping by key.", &*k), ke.r);
                                }
                                obj.insert(k, val);
                            }
                        }
                    }
                }
            }
            self.vars.truncate(depth);
        }
        let _ = r;
        let out = if !known {
            Value::unknown(Type::Dyn)
        } else if f.key.is_none() {
            Value::tuple(seq)
        } else if f.group {
            Value::object(groups.into_iter().map(|(k, v)| (k, Value::tuple(v))).collect())
        } else {
            Value::object(obj)
        };
        Ok(out.marked(marks))
    }

    fn splat(&mut self, src: &Expr, each: &Expr) -> Res<Value> {
        let v = self.eval(src)?;
        let is_seq = matches!(v.ty, Type::List(_) | Type::Set(_) | Type::Tuple(_));
        if v.is_null() {
            if is_seq {
                return err("Splat of null value", "Splat expressions (with the * symbol) cannot be applied to null sequences.", src.r);
            }
            // A null single value behaves as an empty sequence.
            return Ok(Value::tuple(Vec::new()).marked(v.marks));
        }
        if v.ty == Type::Dyn {
            return Ok(Value::unknown(Type::Dyn).marked(v.marks));
        }
        // A single value that may yet be null has either no elements or one.
        let undecided = !is_seq && !v.never_null();
        let marks = v.marks;
        let v = if is_seq { v } else { Value::tuple(vec![v]) };
        if !v.is_known() {
            let ty = match &v.ty {
                Type::Tuple(ts) => Type::Tuple(std::sync::Arc::new(ts.iter().map(|t| Ok(self.with_item(Value::unknown(t.clone()), each)?.ty)).collect::<Res<_>>()?)),
                t => Type::list(self.with_item(Value::unknown(t.elem().cloned().unwrap_or(Type::Dyn)), each)?.ty),
            };
            let len = v.range().len;
            return Ok(Value::unknown(ty).refine(|r| drop(r.not_null().length(len.0, len.1))).marked(marks));
        }
        let out = v.seq().iter().map(|x| self.with_item(x.clone(), each)).collect::<Res<Vec<_>>>()?;
        if undecided {
            return Ok(Value::unknown(Type::Dyn).marked(marks));
        }
        let (Type::List(t) | Type::Set(t)) = &v.ty else { return Ok(Value::tuple(out).marked(marks)) };
        // Lists and sets yield a list, because every element has one type.
        let ety = match out.first() {
            None => self.with_item(Value::unknown((**t).clone()), each)?.ty,
            Some(first) => first.ty.clone(),
        };
        if out.iter().any(|o| o.ty != ety) {
            return err("Invalid nested splat expressions", "The second level of splat expression produced elements of different types, so it isn't possible to construct a valid list to represent the top-level result.\n\nConsider using a for expression instead, to produce a tuple-typed result which can therefore have non-homogenous element types.", each.r);
        }
        Ok(Value::list(ety, out).marked(marks))
    }

    fn with_item(&mut self, item: Value, each: &Expr) -> Res<Value> {
        self.splat.push(item);
        let r = self.eval(each);
        self.splat.pop();
        r
    }

    fn call(&mut self, name: &Str, name_r: Range, args: &[Expr], expand: bool, r: Range) -> Res<Value> {
        match name.strip_prefix("core::").unwrap_or(name) {
            "try" => {
                let mut msgs = String::new();
                for a in args {
                    match self.eval(a) {
                        // An unknown might still turn out to be an error later.
                        Ok(v) if !v.wholly_known() => return Ok(Value::unknown(Type::Dyn).marked(v.deep_marks())),
                        Ok(v) => return Ok(v),
                        Err(e) => {
                            // A quoted literal is placed by what is inside the quotes.
                            let mut at = e.range;
                            if crate::hcl::source(at.file).is_some_and(|s| s.text.get(at.start as usize..at.end as usize).is_some_and(|t| t.len() > 1 && t.starts_with('"') && t.ends_with('"'))) {
                                (at.start, at.end) = (at.start + 1, at.end - 1);
                            }
                            msgs.push_str(&format!("\n- {} (at {})\n  {}", e.summary, crate::core::place(at), e.detail));
                        }
                    }
                }
                let why = if args.is_empty() {
                    "at least one argument is required".to_string()
                } else {
                    format!("no expression succeeded:{msgs}\n\nAt least one expression must produce a successful result")
                };
                return err("Error in function call", format!("Call to function \"try\" failed: {why}."), r);
            }
            "can" if args.len() == 1 => {
                return Ok(match self.eval(&args[0]) {
                    Ok(v) if !v.wholly_known() => Value::unknown(Type::Bool),
                    v => Value::bool(v.is_ok()),
                })
            }
            "convert" if args.len() == 2 && !expand => {
                // The second argument is a type, not a value.
                let (ty, defaults) = crate::config::type_constraint(&args[1]).map_err(|d| SynErr { summary: d.summary, detail: d.detail, range: d.range.unwrap_or(args[1].r) })?;
                let v = self.eval(&args[0])?;
                return defaults.apply(&v).convert(&ty).or_else(|e| err("Invalid function argument", format!("Invalid value for \"value\" parameter: {e}."), args[0].r));
            }
            _ => {}
        }
        let mut vals = Vec::with_capacity(args.len());
        for a in args {
            vals.push(self.eval(a)?);
        }
        // `templatestring` renders text retrieved from elsewhere, so the shape of its
        // first argument is checked along with the value of the second.
        if matches!(&**name, "templatestring" | "core::templatestring") && !expand && self.scope.renders() && args.len() == 2 && vals[1].is_known() && !vals[1].is_null() {
            if let Some(why) = template_source(&args[0]) {
                return err("Invalid function argument", format!("Invalid value for \"template\" parameter: invalid template expression: {why}."), args[0].r);
            }
        }
        let sig = || crate::diag::signature(name);
        let named = |p: &Json| go_quote(p.get("name").and_then(Json::as_str).unwrap_or("arg"));
        if expand {
            let last = vals.pop().unwrap_or(Value::null(Type::Dyn));
            let last_r = args.last().map_or(r, |a| a.r);
            if last.is_null() {
                return err("Invalid expanding argument value", "The expanding argument (indicated by ...) must not be null.", last_r);
            }
            if !last.is_known() {
                return Ok(Value::unknown(Type::Dyn).marked(last.marks));
            }
            if !matches!(last.ty, Type::List(_) | Type::Set(_) | Type::Tuple(_)) {
                return err("Invalid expanding argument value", "The expanding argument (indicated by ...) must be of a tuple, list, or set type.", last_r);
            }
            vals.extend(last.seq().iter().map(|v| v.clone().marked(last.marks)));
        }
        self.scope.call(name, &vals).or_else(|e| {
            if e.unknown_function {
                let hint = (!name.contains("::")).then(|| self.scope.namespaced(name)).flatten().map_or_else(String::new, |full| format!(" Did you mean {}?", go_quote(&full)));
                let what = if name.contains("::") { "Unknown provider function" } else { "Call to unknown function" };
                let msg = match name.rsplit_once("::") {
                    Some((space, _)) if space.split("::").next() != Some("provider") => format!("The function namespace {} is not valid. Provider function calls must use the \"provider::\" namespace prefix.", go_quote(space.split("::").next().unwrap_or(space))),
                    None => {
                        let own = ["try", "can", "convert", "templatefile", "templatestring"];
                        e.msg + &crate::decode::suggest(name, crate::funcs::names().chain(own)) + &hint
                    }
                    _ => e.msg,
                };
                return err(what, msg, name_r);
            }
            // The names of parameters are looked up only once something is wrong.
            let miscounted = e.msg.starts_with("not enough function arguments") || e.msg.starts_with("too many function arguments");
            if let Some(s) = sig().filter(|_| miscounted) {
                let params = s.get("parameters").map(Json::as_arr).unwrap_or(&[]);
                if let Some(p) = params.get(vals.len()) {
                    let least = if s.get("variadic_parameter").is_some() { " at least" } else { "" };
                    let close = Range { start: r.end.saturating_sub(1), ..r };
                    return err("Not enough function arguments", format!("Function {} expects{least} {} argument(s). Missing value for {}.", go_quote(name), params.len(), named(p)), close);
                }
                let at = args.get(params.len()).or(args.last()).map_or(r, |a| a.r);
                return err("Too many function arguments", format!("Function {} expects only {} argument(s).", go_quote(name), params.len()), at);
            }
            match e.arg {
                Some(i) => {
                    let at = args.get(i).or(args.last()).map_or(r, |a| a.r);
                    let of = sig().and_then(|s| s.get("parameters").and_then(|p| p.as_arr().get(i).map(named)).or_else(|| s.get("variadic_parameter").map(named)));
                    err("Invalid function argument", match of {
                        // A nested diagnostic keeps its own full stop.
                        Some(p) if e.msg.starts_with("invalid template: ") || e.msg.starts_with("failed to read file: ") => format!("Invalid value for {p} parameter: {}.", e.msg),
                        Some(p) if !e.msg.starts_with("Invalid value for") => format!("Invalid value for {p} parameter: {}.", e.msg.trim_end_matches('.')),
                        _ => e.msg,
                    }, at)
                }
                None => {
                    // Refused before its arguments mattered: point at the name alone.
                    let at = if e.refused { Range { start: name_r.start, end: name_r.end + 1, ..name_r } } else { r };
                    err("Error in function call", format!("Call to function \"{name}\" failed: {}.", e.msg), at)
                }
            }
        })
    }
}

/// Why an expression cannot be what `templatestring` takes its template from.
fn template_source(e: &Expr) -> Option<&'static str> {
    fn referred(e: &Expr) -> bool {
        match &e.k {
            Ek::Ref(..) => true,
            Ek::Rel(of, _) | Ek::Index(of, _) => referred(of),
            Ek::Splat { src, .. } => referred(src),
            _ => false,
        }
    }
    match &e.k {
        Ek::Wrap(_) => Some("templatestring is only for rendering templates retrieved dynamically from elsewhere; to treat the inner expression as template syntax, write the reference expression directly without any template interpolation syntax"),
        Ek::Lit(v) if v.ty == Type::Str => Some("templatestring is only for rendering templates retrieved dynamically from elsewhere, and so does not support providing a literal template; consider using a template string expression instead"),
        Ek::Template(_) => Some("templatestring is only for rendering templates retrieved dynamically from elsewhere; to render an inline template, consider using a plain template string expression"),
        _ if referred(e) => None,
        _ => Some("must be a direct reference to a single string from elsewhere, containing valid Terraform template syntax"),
    }
}

/// What is known of a choice between two values before it is made.
fn either(x: &Value, y: &Value, ty: Type) -> Value {
    if x.is_null() && y.is_null() {
        return Value::null(ty);
    }
    let (p, q) = (x.range(), y.range());
    let same = x.ty == y.ty;
    Value::unknown(ty).refine(|r| {
        if p.sure() && q.sure() {
            r.not_null();
        }
        if same && x.ty == Type::Num {
            // The looser bound of the two, if both have one.
            let pick = |a: Bound, b: Bound, low: bool| {
                let ((m, i), (n, j)) = (a?, b?);
                Some(if m == n { (m, i || j) } else if (m < n) == low { (m, i) } else { (n, j) })
            };
            r.lower(pick(p.min, q.min, true)).upper(pick(p.max, q.max, false));
        } else if same && x.ty.elem().is_some() {
            r.length(p.len.0.min(q.len.0), p.len.1.max(q.len.1));
        }
    })
}

fn mismatch(a: &Type, b: &Type) -> String {
    match (a, b) {
        (Type::Object(x), Type::Object(y)) => {
            for k in x.attrs.keys() {
                if !y.attrs.contains_key(k) {
                    return format!("The 'true' value includes object attribute {:?}, which is absent in the 'false' value.", &**k);
                }
            }
            for k in y.attrs.keys() {
                if !x.attrs.contains_key(k) {
                    return format!("The 'false' value includes object attribute {:?}, which is absent in the 'true' value.", &**k);
                }
            }
            "At least one object attribute has a different type.".into()
        }
        (Type::Tuple(x), Type::Tuple(y)) if x.len() != y.len() => format!(
            "The 'true' tuple has length {}, but the 'false' tuple has length {}.",
            x.len(),
            y.len()
        ),
        _ => format!("The 'true' value is {}, but the 'false' value is {}.", a.friendly(), b.friendly()),
    }
}

/// Key/value pairs of any collection, or `None` if it cannot be iterated.
pub fn iterate(v: &Value) -> Option<Vec<(Value, Value)>> {
    match (&v.v, &v.ty) {
        (V::Seq(s), Type::Set(_)) => Some(s.iter().map(|e| (e.clone(), e.clone())).collect()),
        (V::Seq(s), _) => {
            Some(s.iter().enumerate().map(|(i, e)| (Value::int(i as i64), e.clone())).collect())
        }
        (V::Map(m), _) => Some(m.iter().map(|(k, e)| (Value::str(k), e.clone())).collect()),
        _ => None,
    }
}

pub fn walk(mut v: Value, steps: &[Step], r: Range) -> Res<Value> {
    for s in steps {
        v = match s {
            Step::Attr(name, ar) => attr(&v, name, *ar)?,
            Step::Index(key, ir) => index(&v, key, if ir.end > 0 { *ir } else { r })?,
        };
    }
    Ok(v)
}

fn attr(v: &Value, name: &Str, r: Range) -> Res<Value> {
    if v.is_null() {
        return err("Attempt to get attribute from null value", "This value is null, so it does not have any attributes.", r);
    }
    match &v.ty {
        Type::Dyn => Ok(Value::unknown(Type::Dyn).marked(v.marks)),
        Type::Object(_) => match v.attr(name) {
            Some(a) => Ok(a),
            None => err("Unsupported attribute", format!("This object does not have an attribute named {:?}.", &**name), r),
        },
        Type::Map(t) => match &v.v {
            V::Map(m) => match m.get(name) {
                Some(a) => Ok(a.clone().marked(v.marks)),
                None => err("Missing map element", format!("This map does not have an element with the key {:?}.", &**name), r),
            },
            _ => Ok(Value::unknown((**t).clone()).marked(v.marks)),
        },
        t => {
            let hint = match t {
                Type::List(e) if matches!(**e, Type::Object(_)) => " Did you mean to access an attribute of an individual element of the list? If so, specify which element using square brackets.".to_string(),
                Type::List(_) | Type::Set(_) | Type::Tuple(_) => format!("\n\nDid you mean to access attribute {:?} for a particular element of the {}, or across all elements of the {}?", &**name, kind(t), kind(t)),
                _ => String::new(),
            };
            let detail = if t.is_primitive() {
                format!("Can't access attributes on a primitive-typed value ({}).", t.friendly())
            } else {
                format!("This value does not have any attributes.{hint}")
            };
            err("Unsupported attribute", detail, r)
        }
    }
}

fn kind(t: &Type) -> &'static str {
    match t {
        Type::Set(_) => "set",
        Type::Tuple(_) => "tuple",
        _ => "list",
    }
}

pub fn index(c: &Value, key: &Value, r: Range) -> Res<Value> {
    let marks = c.marks | key.marks;
    let bad = |d: String| err("Invalid index", d, r);
    if c.is_null() {
        return err("Attempt to index null value", "This value is null, so it does not have any indices.", r);
    }
    if key.is_null() {
        return bad("Can't use a null value as an indexing key.".into());
    }
    if c.ty == Type::Dyn {
        return Ok(Value::unknown(Type::Dyn).marked(marks));
    }
    let missing = |d: &str| bad(format!("The given key does not identify an element in this collection value{d}."));
    match &c.ty {
        Type::List(_) | Type::Tuple(_) => {
            let k = match key.convert(&Type::Num) {
                Ok(k) => k,
                Err(m) => return bad(format!("The given key does not identify an element in this collection value: {m}.")),
            };
            let elem_ty = c.ty.elem().cloned().unwrap_or(Type::Dyn);
            let Some(n) = k.as_num() else {
                return Ok(Value::unknown(elem_ty).marked(marks));
            };
            if n.signum() < 0 {
                return missing(": a negative number is not a valid index for a sequence");
            }
            if !n.is_int() {
                return missing(": indexing a sequence requires a whole number, but the given index has a fractional part");
            }
            if !c.is_known() {
                let ty = match (&c.ty, n.to_i64()) {
                    (Type::Tuple(ts), Some(i)) => ts.get(i as usize).cloned().unwrap_or(Type::Dyn),
                    _ => elem_ty,
                };
                return Ok(Value::unknown(ty).marked(marks));
            }
            match n.to_i64().and_then(|i| c.seq().get(i as usize)) {
                Some(v) => Ok(v.clone().marked(marks)),
                None if c.seq().is_empty() => missing(": the collection has no elements"),
                None => missing(": the given index is greater than or equal to the length of the collection"),
            }
        }
        Type::Map(_) | Type::Object(_) => {
            let k = match key.convert(&Type::Str) {
                Ok(k) => k,
                Err(m) => return bad(format!("The given key does not identify an element in this collection value: {m}.")),
            };
            let Some(name) = k.as_str() else {
                return Ok(Value::unknown(c.ty.elem().cloned().unwrap_or(Type::Dyn)).marked(marks));
            };
            match &c.v {
                V::Map(m) => match m.get(name) {
                    Some(v) => Ok(v.clone().marked(marks)),
                    None => missing(""),
                },
                _ => match (&c.ty, c.attr(name)) {
                    (Type::Object(_), Some(v)) => Ok(v.marked(marks)),
                    (Type::Object(_), None) => missing(""),
                    _ => Ok(Value::unknown(c.ty.elem().cloned().unwrap_or(Type::Dyn)).marked(marks)),
                },
            }
        }
        Type::Set(_) => bad("Elements of a set are identified only by their value and don't have any separate index or key to select with, so it's only possible to perform operations across all elements of the set.".into()),
        _ => bad("This value does not have any indices.".into()),
    }
}

/// The type of an expression that could not be worked out, which is only
/// certain for operators.
pub fn operation_type(e: &Expr) -> Type {
    match &e.k {
        Ek::Paren(x) | Ek::Wrap(x) => operation_type(x),
        Ek::Neg(_) | Ek::Bin(Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Mod, ..) => Type::Num,
        Ek::Not(_) | Ek::Bin(..) => Type::Bool,
        _ => Type::Dyn,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hcl::{add_source, parse_expr};
    use crate::json::Json;
    use crate::value::SENSITIVE;

    struct S;

    impl Scope for S {
        fn resolve(&self, root: &Str, _: &[Step], r: Range) -> Res<(Value, usize)> {
            let j = |s: &str| Value::from_plain_json(&Json::parse(s).unwrap());
            Ok((
                match &**root {
                    "o" => j(r#"{"a":1,"l":[{"x":1},{"x":2}],"n":null}"#),
                    "unk" => Value::unknown(Type::Str),
                    "sec" => Value::str("s").marked(SENSITIVE),
                    _ => return err("Reference to undeclared", "", r),
                },
                0,
            ))
        }

        fn call(&self, _: &str, _: &[Value]) -> Result<Value, FnErr> {
            Err(FnErr::new("nope"))
        }
    }

    fn ev(s: &str) -> Res<Value> {
        eval(&parse_expr(add_source("e", s)).unwrap(), &S)
    }

    fn js(s: &str) -> String {
        ev(s).unwrap_or_else(|e| panic!("{s}: {} {}", e.summary, e.detail)).to_plain_json().compact()
    }

    #[test]
    fn evaluates_operators_and_collections() {
        for (src, want) in [
            ("1 + 2 * 3 - 4 / 2", "5"),
            ("0.1 + 0.2 == 0.3", "true"),
            ("\"1\" == 1", "false"),
            ("!false && 2 >= 2", "true"),
            ("true ? 1 : \"a\"", "\"1\""),
            ("false ? o.missing : 2", "2"),
            ("[for i, v in [\"a\", \"b\"] : \"${i}${v}\" if i > 0]", "[\"1b\"]"),
            ("{for v in [\"a\", \"b\", \"a\"] : v => 1...}", "{\"a\":[1,1],\"b\":[1]}"),
            ("o.l[*].x", "[1,2]"),
            ("o.l.*.x", "[1,2]"),
            ("o.n[*]", "[]"),
            ("o[\"a\"]", "1"),
            ("{(\"k\") = 1, j : 2}", "{\"j\":2,\"k\":1}"),
            ("\"%{ for x in [1, 2] }${x},%{ endfor }\"", "\"1,2,\""),
            ("\"%{ if o.a == 1 }y%{ else }n%{ endif }\"", "\"y\""),
            ("try(o.zz, 5)", "5"),
            ("can(o.zz)", "false"),
        ] {
            assert_eq!(js(src), want, "{src}");
        }
    }

    #[test]
    fn unknown_and_sensitive_values_propagate() {
        assert!(!ev("\"x${unk}\"").unwrap().is_known());
        assert_eq!(js("false && unk == \"a\""), "false");
        assert_eq!(ev("\"x${sec}\"").unwrap().marks, SENSITIVE);
        assert_eq!(ev("sec == \"s\"").unwrap().marks, SENSITIVE);
        assert_eq!(ev("[sec]").unwrap().marks, 0);
    }

    #[test]
    fn reports_errors_with_terraform_wording() {
        for (src, want) in [
            ("0 / 0", "Operation failed"),
            ("o.zz", "Unsupported attribute"),
            ("o.n.x", "Attempt to get attribute from null value"),
            ("o.l[5]", "Invalid index"),
            ("null ? 1 : 2", "Null condition"),
            ("\"x${o.n}\"", "Invalid template interpolation value"),
            ("{for v in [1, 1] : v => v}", "Duplicate object key"),
            ("-\"a\"", "Invalid operand"),
        ] {
            assert_eq!(ev(src).unwrap_err().summary, want, "{src}");
        }
    }
}
