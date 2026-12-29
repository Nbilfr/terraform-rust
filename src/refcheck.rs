//! Checks references against the configuration and the schemas, without
//! looking at any values.

use crate::core::{lock, silent, At, Phase};
use crate::diag::{Diag, Diags};
use crate::eval::{walk, Scope};
use crate::hcl::{Body, Expr, Range, Step};
use crate::refs::{self, Mode, Reference, Subject};
use crate::schema::{Block, Nesting};
use crate::value::{go_quote, Str, Value};
use crate::config::ResKey;
use std::sync::Arc;

/// An expression, with the names of iterators it can use.
pub type Bound<'a> = (&'a Expr, Vec<Str>);

/// The expressions in a body that a schema gives a meaning to.
pub fn gather<'a>(body: &'a Body, s: &Block, bound: &[Str], out: &mut Vec<Bound<'a>>) {
    let known = |n: &Str| s.attrs.contains_key(n) || s.blocks.contains_key(n);
    out.extend(body.attrs.iter().filter(|a| known(&a.name)).map(|a| (&a.expr, bound.to_vec())));
    for b in &body.blocks {
        let label = b.labels.first().map(|l| l.0.clone());
        let dynamic = &*b.ty == "dynamic" && !s.blocks.contains_key("dynamic");
        let name = if dynamic { label.unwrap_or_default() } else { b.ty.clone() };
        let everything = Block::default();
        let inner = match s.blocks.get(&name) {
            Some(b) => &b.block,
            // Arguments that can be written as blocks.
            None if s.attrs.contains_key(&name) => &everything,
            None => continue,
        };
        let mut add = |body: &'a Body, bound: &[Str]| {
            if std::ptr::eq(inner, &everything) {
                out.extend(body.attrs.iter().map(|a| (&a.expr, bound.to_vec())));
            } else {
                gather(body, inner, bound, out);
            }
        };
        if !dynamic {
            add(&b.body, bound);
            continue;
        }
        let iter = b.body.attr("iterator").and_then(|a| a.expr.keyword().cloned()).unwrap_or(name.clone());
        let more: Vec<Str> = bound.iter().cloned().chain([iter]).collect();
        b.body.blocks.iter().filter(|c| &*c.ty == "content").for_each(|c| add(&c.body, &more));
        out.extend(b.body.attr("for_each").map(|a| (&a.expr, bound.to_vec())));
        out.extend(b.body.attr("labels").map(|a| (&a.expr, more)));
    }
}

/// Follows a reference into an object of a schema.
pub fn follow(s: &Block, steps: &[Step]) -> Result<(), Diag> {
    let err = |s: &str, d: String, r: Range| Err(Diag::error(s, d).at(r));
    let (name, at, rest) = match steps {
        [] => return Ok(()),
        [Step::Attr(n, at), rest @ ..] => (n, *at, rest),
        [Step::Index(k, at), ..] => {
            let d = match k.as_str().filter(|k| crate::hcl::valid_identifier(k)) {
                Some(k) => format!("Only attribute access is allowed here. Did you mean to access attribute {} using the dot operator?", go_quote(k)),
                None => "Only attribute access is allowed here, using the dot operator.".into(),
            };
            return err("Invalid index operation", d, *at);
        }
    };
    if let Some(a) = s.attrs.get(name) {
        return walk(Value::unknown(a.ty.clone()), rest, at).map(drop).map_err(Diag::from);
    }
    let Some(b) = s.blocks.get(name) else {
        let hint = crate::decode::suggest(name, s.attrs.keys().chain(s.blocks.keys()).map(|k| &**k));
        return err("Unsupported attribute", format!("This object has no argument, nested block, or exported attribute named {}.{hint}", go_quote(name)), at);
    };
    let place = |s: &Step| match s {
        Step::Attr(_, r) | Step::Index(_, r) => *r,
    };
    match (b.nesting, rest) {
        (Nesting::Single | Nesting::Group, _) => follow(&b.block, rest),
        (_, []) => Ok(()),
        (Nesting::Set, [x, ..]) => err("Cannot index a set value", format!("Block type {} is represented by a set of objects, and set elements do not have addressable keys. To find elements matching specific criteria, use a \"for\" expression with an \"if\" clause.", go_quote(name)), place(x)),
        (Nesting::List, [x @ Step::Attr(..), ..]) => err("Invalid operation", format!("Block type {} is represented by a list of objects, so it must be indexed using a numeric key, like .{name}[0].", go_quote(name)), place(x)),
        (_, [_, more @ ..]) => follow(&b.block, more),
    }
}

impl At<'_> {
    /// Whether every reference leads somewhere. Those that do not are all
    /// reported at once, so there is no point in evaluating anything then.
    pub fn sound(&self, exprs: &[Bound]) -> bool {
        // Validation comes first, so later phases have nothing new to find.
        if self.core.phase() != Phase::Validate || self.test {
            return true;
        }
        let (mut diags, mut found) = (Diags::new(), Vec::new());
        for (e, bound) in exprs {
            e.refs(&mut |root, steps, r| {
                if bound.contains(root) {
                    return;
                }
                match refs::parse(root, steps, r) {
                    Err(d) => diags.push(d),
                    Ok(None) => {}
                    Ok(Some(x)) => {
                        self.names(&x, root, steps, &mut diags);
                        found.push((root, steps, x.r));
                    }
                }
            });
        }
        let mut good = diags.is_empty();
        if good {
            for (root, steps, r) in found {
                if let Err(e) = self.resolve(root, steps, r) {
                    good = false;
                    diags.push(e.into());
                }
            }
        }
        for (i, d) in diags.iter().enumerate() {
            if !diags[..i].contains(d) {
                self.core.report(d.clone());
            }
        }
        good
    }

    fn names(&self, x: &Reference, root: &Str, steps: &[Step], diags: &mut Diags) {
        let (core, md) = (self.core, &self.core.cfg.modules[self.m]);
        let undeclared = |diags: &mut Diags| diags.extend(self.resolve(root, steps, x.r).err().map(Diag::from));
        let (mode, ty, name) = match &x.to {
            Subject::This if self.this.is_none() => return undeclared(diags),
            Subject::Module(n) if !md.calls.contains_key(n) => return undeclared(diags),
            Subject::Object(mode, ty, name) => (*mode, ty, name),
            _ => return,
        };
        let key = ResKey { data: mode == Mode::Data, ty: ty.clone(), name: name.clone() };
        if matches!(mode, Mode::Data | Mode::Managed) && lock(&core.broken).contains(&(self.m, key.clone())) {
            return diags.push(silent(x.r).into());
        }
        let eph = (ty.clone(), name.clone());
        let res = match mode {
            Mode::Ephemeral => md.ephemerals.get(&eph),
            Mode::List => return,
            _ => md.resources.get(&key),
        };
        let Some(res) = res else { return undeclared(diags) };
        let shown = format!("{}{ty}.{name}", mode.prefix());
        let mut err = |s: &str, d: String| diags.push(Diag::error(s, d).at(x.r));
        match (x.key.is_some(), &res.count, &res.for_each) {
            (true, None, None) => err("Unexpected resource instance key", format!("Because {shown} does not have \"count\" or \"for_each\" set, references to it must not include an index key. Remove the bracketed index to refer to the single instance of this resource.")),
            (false, count, each) if !x.rest.is_empty() => {
                for (what, by, _) in [("count", "count.index", count), ("for_each", "each.key", each)].iter().filter(|x| x.2.is_some()) {
                    err("Missing resource instance key", format!("Because {shown} has \"{what}\" set, its attributes must be accessed on specific instances.\n\nFor example, to correlate with indices of a referring resource, use:\n    {shown}[{by}]"));
                }
            }
            _ => {}
        }
        if let Some(c) = md.checks.iter().find(|c| mode == Mode::Data && c.data.as_ref() == Some(&key)) {
            if self.within != Some(&*c.name) {
                err("Reference to scoped resource", format!("The referenced data resource {} {} is not available from this context.", go_quote(ty), go_quote(name)));
            }
        }
        let of = match mode {
            Mode::Ephemeral => crate::ephemeral::eph_provider(&core.cfg, self.m, &eph),
            _ => crate::graph::resource_provider(&core.cfg, self.m, &key),
        };
        let Ok(p) = core.provider(&of) else { return };
        let schema: Option<Arc<Block>> = if mode == Mode::Ephemeral { p.section(8, ty) } else { p.schema(&(key.data, ty.clone())) };
        let Some(schema) = schema else {
            let article = if mode == Mode::Ephemeral { "An" } else { "A" };
            return err("Invalid resource type", format!("{article} {} resource type {} is not supported by provider {}.", mode.word(), go_quote(ty), go_quote(&of.addr.to_string())));
        };
        if matches!(x.rest.first(), Some(Step::Attr(n, _)) if &**n == "count") {
            return err("Invalid resource count attribute", format!("The special \"count\" attribute is no longer supported after Terraform v0.12. Instead, use length({shown}) to count resource instances."));
        }
        diags.extend(follow(&schema, x.rest).err());
    }

    /// Checks an entry of `depends_on`, which must name a whole object.
    pub fn dependency(&self, e: &Expr) {
        const BAD: &str = "Invalid depends_on reference";
        let Some((root, steps)) = refs::names(e) else { return };
        match refs::parse(&root, &steps, e.r) {
            Err(d) => self.core.report(d),
            Ok(Some(Reference { to: Subject::Action(..), .. })) => self.core.report(Diag::error(BAD, "Actions can not be referenced in depends_on. Use depends_on on the resource that triggers the action instead.").at(e.r)),
            Ok(Some(x)) if !x.rest.is_empty() => {
                let r = Range { start: (x.r.end).min(e.r.end), ..e.r };
                self.core.report(Diag::error(BAD, "References in depends_on must be to a whole object (resource, etc), not to an attribute of an object.").at(r))
            }
            _ => drop(self.sound(&[(e, Vec::new())])),
        }
    }
}
