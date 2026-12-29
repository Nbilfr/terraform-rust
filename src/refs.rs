//! What static references and addresses name, checked without evaluating
//! anything.

use crate::diag::Diag;
use crate::hcl::{Ek, Expr, Range, Step};
use crate::state::Key;
use crate::value::{go_quote, Str, Type, Value};

pub const STATIC: &str = "A single static variable reference is required: only attribute access and indexing with constant keys. No calculations, function calls, template expressions, etc are allowed here.";

/// The four kinds of blocks that describe an object of a provider.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Managed,
    Data,
    Ephemeral,
    List,
}

impl Mode {
    pub fn word(self) -> &'static str {
        match self {
            Mode::Managed => "managed",
            Mode::Data => "data",
            Mode::Ephemeral => "ephemeral",
            Mode::List => "list",
        }
    }

    /// What an address of this kind starts with.
    pub fn prefix(self) -> &'static str {
        match self {
            Mode::Managed => "",
            Mode::Data => "data.",
            Mode::Ephemeral => "ephemeral.",
            Mode::List => "list.",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Subject {
    /// A named part of `count`, `each`, `path`, `terraform`, `var` or `local`.
    Part(&'static str, Str),
    This,
    Caller,
    Module(Str),
    Object(Mode, Str, Str),
    Action(Str, Str),
}

/// A reference split into what it names and what is read from that.
#[derive(Clone, Debug)]
pub struct Reference<'a> {
    pub to: Subject,
    /// The instance key, for things that can have several instances.
    pub key: Option<&'a Value>,
    pub rest: &'a [Step],
    /// The part of the source up to `rest`.
    pub r: Range,
}

/// The names an expression consists of if it is a plain reference. Words with
/// a meaning of their own count as names here.
pub fn names(e: &Expr) -> Option<(Str, Vec<Step>)> {
    match &e.k {
        Ek::Ref(n, s) => Some((n.clone(), s.clone())),
        Ek::Lit(v) if v.is_null() => Some(("null".into(), Vec::new())),
        Ek::Lit(v) => v.as_bool().map(|b| (if b { "true" } else { "false" }.into(), Vec::new())),
        Ek::Rel(b, s) => {
            let (n, mut all) = names(b)?;
            all.extend(s.iter().cloned());
            Some((n, all))
        }
        _ => None,
    }
}

/// A lone word, as used for settings with a fixed set of choices.
pub fn word(e: &Expr) -> Option<Str> {
    names(e).filter(|(_, s)| s.is_empty()).map(|(n, _)| n)
}

/// Where the first name of a reference stands.
pub fn root_range(name: &str, r: Range) -> Range {
    Range { end: r.end.min(r.start + name.len() as u32), ..r }
}

fn step_range(s: &Step) -> Range {
    match s {
        Step::Attr(_, r) | Step::Index(_, r) => *r,
    }
}

fn key(v: &Value) -> Result<Key, String> {
    if let Some(s) = v.as_str() {
        return Ok(Key::Str(s.into()));
    }
    match v.as_num() {
        Some(n) => n.to_i64().map(Key::Int).ok_or_else(|| "value must be a whole number, between -9223372036854775808 and 9223372036854775807 inclusive".into()),
        None => Err("either a string or an integer is required".into()),
    }
}

/// Finds out what a reference names. Words that are types rather than
/// references name nothing.
pub fn parse<'a>(root: &Str, steps: &'a [Step], r: Range) -> Result<Option<Reference<'a>>, Diag> {
    let first = root_range(root, r);
    let bad = |d: String, r: Range| Err(Diag::error("Invalid reference", d).at(r));
    let part = |what: &'static str| match steps.first() {
        None => bad(format!("The {} object cannot be accessed directly. Instead, access one of its attributes.", go_quote(root)), first),
        Some(Step::Attr(n, at)) => Ok(Some(Reference { to: Subject::Part(what, n.clone()), key: None, rest: &steps[1..], r: first.to(*at) })),
        Some(Step::Index(_, at)) => bad(format!("The {} object does not support this operation.", go_quote(root)), *at),
    };
    let object = |mode: Mode| {
        if steps.len() < 2 {
            let what = match mode {
                Mode::Managed => "resource type and the resource name",
                Mode::Data => "data source type and the resource name",
                Mode::Ephemeral => "ephemeral resource type and the resource name",
                Mode::List => "list resource type and the list resource name",
            };
            return bad(format!("The {} object must be followed by two attribute names: the {what}.", go_quote(root)), r);
        }
        match &steps[0] {
            Step::Attr(ty, _) => resource(mode, ty, &steps[1..], first),
            Step::Index(_, at) if mode == Mode::List => bad("The left operand does not support this operation.".into(), *at),
            Step::Index(_, at) => bad(format!("The {} object does not support this operation.", go_quote(root)), *at),
        }
    };
    match &**root {
        "count" => part("count"),
        "each" => part("each"),
        "path" => part("path"),
        "terraform" => part("terraform"),
        "var" => part("var"),
        "local" => part("local"),
        "self" => Ok(Some(Reference { to: Subject::This, key: None, rest: steps, r: first })),
        "caller" => Ok(Some(Reference { to: Subject::Caller, key: None, rest: steps, r: first })),
        "data" => object(Mode::Data),
        "resource" => object(Mode::Managed),
        "ephemeral" => object(Mode::Ephemeral),
        "list" => object(Mode::List),
        "module" => {
            let Some(Reference { to: Subject::Part(_, name), rest, r, .. }) = part("module")? else { return Ok(None) };
            let to = Subject::Module(name);
            let (k, rest, r) = match rest {
                [Step::Index(v, at), more @ ..] => {
                    if let Err(m) = key(v) {
                        return Err(Diag::error("Invalid index key", format!("Invalid index for module instance: {m}.")).at(*at));
                    }
                    (Some(v), more, r.to(*at))
                }
                _ => (None, rest, r),
            };
            match rest.first() {
                Some(Step::Index(_, at)) => bad("Module instance objects do not support this operation.".into(), *at),
                Some(Step::Attr(_, at)) => Ok(Some(Reference { to, key: k, rest, r: r.to(*at) })),
                None => Ok(Some(Reference { to, key: k, rest, r })),
            }
        }
        "template" | "lazy" | "arg" => Err(Diag::error("Reserved symbol name", format!("The symbol name {} is reserved for use in a future Terraform version. If you are using a provider that already uses this as a resource type name, add the prefix \"resource.\" to force interpretation as a resource type name.", go_quote(root))).at(first)),
        "action" => {
            if steps.len() < 2 {
                return bad("The \"action\" object must be followed by two attribute names: the action type and the action name.".into(), r);
            }
            let (Step::Attr(ty, _), Step::Attr(name, at)) = (&steps[0], &steps[1]) else {
                return match &steps[0] {
                    Step::Index(_, at) => bad("The left operand does not support this operation.".into(), *at),
                    _ => bad("A reference to an action must be followed by at least one attribute access, specifying the action name.".into(), step_range(&steps[1])),
                };
            };
            let (k, rest, r) = match &steps[2..] {
                [Step::Index(v, at), more @ ..] => {
                    if let (true, Err(m)) = (v.is_known(), key(v)) {
                        return Err(Diag::error("Invalid index key", format!("Invalid index for action instance: {m}.")).at(*at));
                    }
                    (Some(v), more, first.to(*at))
                }
                more => (None, more, first.to(*at)),
            };
            match rest.first() {
                Some(s) => Err(Diag::error("Unexpected attribute in action reference", "Actions have no referenceable attributes.").at(step_range(s))),
                None => Ok(Some(Reference { to: Subject::Action(ty.clone(), name.clone()), key: k, rest, r })),
            }
        }
        "string" | "number" | "bool" | "any" if steps.is_empty() => Ok(None),
        _ => resource(Mode::Managed, root, steps, first),
    }
}

fn resource<'a>(mode: Mode, ty: &Str, steps: &'a [Step], first: Range) -> Result<Option<Reference<'a>>, Diag> {
    let bad = |d: String, r: Range| Err(Diag::error("Invalid reference", d).at(r));
    let (name, at) = match steps.first() {
        Some(Step::Attr(n, at)) => (n, *at),
        Some(Step::Index(_, at)) => {
            let what = match mode {
                Mode::Data => "a data source",
                Mode::Ephemeral => "an ephemeral resource type",
                _ => "a resource type",
            };
            return bad(format!("A reference to {what} must be followed by at least one attribute access, specifying the resource name."), *at);
        }
        None => return bad("A reference to a resource type must be followed by at least one attribute access, specifying the resource name.".into(), first),
    };
    let to = Subject::Object(mode, ty.clone(), name.clone());
    match &steps[1..] {
        [Step::Index(v, k), more @ ..] => match key(v) {
            Err(m) => Err(Diag::error("Invalid index key", format!("Invalid index for resource instance: {m}.")).at(*k)),
            Ok(_) => Ok(Some(Reference { to, key: Some(v), rest: more, r: first.to(*k) })),
        },
        more => Ok(Some(Reference { to, key: None, rest: more, r: first.to(at) })),
    }
}

/// Every distinct reference in an expression, and what is wrong with others.
pub fn all(e: &Expr, f: &mut dyn FnMut(Result<Reference, Diag>)) {
    e.refs(&mut |root, steps, r| match parse(root, steps, r) {
        Ok(Some(x)) => f(Ok(x)),
        Ok(None) => {}
        Err(d) => f(Err(d)),
    });
}

/// The object an address leads to.
#[derive(Clone, Debug, PartialEq)]
pub struct Address {
    pub module: Vec<(Str, Key)>,
    pub res: Option<(Mode, Str, Str, Key)>,
}

impl std::fmt::Display for Address {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let show = |k: &Key| match k {
            Key::None => String::new(),
            Key::Int(i) => format!("[{i}]"),
            Key::Str(s) => format!("[{}]", go_quote(s)),
        };
        let mut parts: Vec<String> = self.module.iter().map(|(n, k)| format!("module.{n}{}", show(k))).collect();
        parts.extend(self.res.as_ref().map(|(m, t, n, k)| format!("{}{t}.{n}{}", m.prefix(), show(k))));
        f.write_str(&parts.join("."))
    }
}

/// Reads the modules that an address starts with, giving also how many steps
/// follow them, the root among them.
pub fn module_prefix(root: &Str, steps: &[Step], r: Range) -> Result<(Vec<(Str, Key)>, usize), Diag> {
    prefix(root, steps, r, false)
}

fn prefix(root: &Str, steps: &[Step], r: Range, plain: bool) -> Result<(Vec<(Str, Key)>, usize), Diag> {
    let err = |s: &str, d: String, r: Range| Err(Diag::error(s, d).at(r));
    let head = Step::Attr(root.clone(), root_range(root, r));
    let all: Vec<&Step> = std::iter::once(&head).chain(steps).collect();
    let mut rest = &all[..];
    let mut module = Vec::new();
    loop {
        match rest {
            [Step::Index(_, at), ..] => return err("Invalid address operator", "Module address prefix must be followed by dot and then a name.".into(), *at),
            [Step::Attr(n, at), more @ ..] if &**n == "module" => {
                let Some(Step::Attr(name, _)) = more.first() else {
                    return err("Invalid address operator", "Prefix \"module.\" must be followed by a module name.".into(), more.first().map_or(*at, |s| step_range(s)));
                };
                rest = &more[1..];
                let mut k = Key::None;
                if let Some(Step::Index(v, at)) = rest.first() {
                    if plain {
                        return err("Module instance keys not allowed", "Module address must be a module (e.g. \"module.foo\"), not a module instance (e.g. \"module.foo[1]\").".into(), *at);
                    }
                    k = match key(v) {
                        Ok(k) => k,
                        Err(_) if v.as_num().is_none() => return err("Invalid address operator", "Invalid module key: must be either a string or an integer.".into(), *at),
                        Err(m) => return err("Invalid address operator", format!("Invalid module index: {m}."), *at),
                    };
                    rest = &rest[1..];
                }
                module.push((name.clone(), k));
            }
            _ => return Ok((module, rest.len())),
        }
    }
}

/// Reads the address of a module or resource. With `plain`, neither may name
/// one of several instances.
pub fn address(root: &Str, steps: &[Step], r: Range, plain: bool) -> Result<Address, Diag> {
    let err = |s: &str, d: String, r: Range| Err(Diag::error(s, d).at(r));
    let (module, left) = prefix(root, steps, r, plain)?;
    let head = Step::Attr(root.clone(), root_range(root, r));
    let all: Vec<&Step> = std::iter::once(&head).chain(steps).collect();
    let mut rest = &all[all.len() - left..];
    if rest.is_empty() {
        return Ok(Address { module, res: None });
    }
    let whole = step_range(rest[0]).to(step_range(rest[rest.len() - 1]));
    let mut mode = Mode::Managed;
    if let Step::Attr(n, _) = rest[0] {
        let skip = match &**n {
            "data" => Some(Mode::Data),
            "ephemeral" if !plain => Some(Mode::Ephemeral),
            "list" if !plain => Some(Mode::List),
            "resource" if !plain => Some(Mode::Managed),
            "count" | "each" | "local" | "path" | "self" | "terraform" | "var" | "template" | "lazy" | "arg" if !plain => {
                return err("Invalid address", format!("The keyword {} is reserved and cannot be used to target a resource address. If you are targeting a resource type that uses a reserved keyword, please prefix your address with \"resource.\".", go_quote(n)), whole);
            }
            _ => None,
        };
        if let Some(m) = skip {
            mode = m;
            rest = &rest[1..];
        }
    }
    let [ty, name, more @ ..] = rest else {
        return err("Invalid address", "Resource specification must include a resource type and name.".into(), whole);
    };
    let Step::Attr(ty, _) = ty else {
        let what = match mode {
            Mode::Managed => "A resource type name",
            Mode::Data => "A data source name",
            Mode::Ephemeral => "An ephemeral resource type name",
            Mode::List => "A list resource type name",
        };
        return err("Invalid address", format!("{what} is required."), step_range(ty));
    };
    let Step::Attr(name, _) = name else { return err("Invalid address", "A resource name is required.".into(), step_range(name)) };
    let k = match more {
        [] => Key::None,
        [s, ..] if plain => return err("Resource instance keys not allowed", "Resource address must be a resource (e.g. \"test_instance.foo\"), not a resource instance (e.g. \"test_instance.foo[1]\").".into(), step_range(s)),
        [Step::Index(v, at)] => match key(v) {
            Ok(k) => k,
            Err(m) => return err("Invalid address", format!("Invalid resource instance key: {m}."), *at),
        },
        [s] => return err("Invalid address", "Resource instance key must be given in square brackets.".into(), step_range(s)),
        [_, s, ..] => return err("Invalid address", "Unexpected extra operators after address.".into(), step_range(s)),
    };
    Ok(Address { module, res: Some((mode, ty.clone(), name.clone(), k)) })
}

/// Whether the type of an instance key can be used at all, for places that
/// compute it.
pub fn is_key(t: &Type) -> bool {
    matches!(t, Type::Str | Type::Num | Type::Dyn)
}
