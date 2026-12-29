//! What must hold for a snapshot of the current state format to be usable:
//! first the shape of the JSON document, then what is written in it.

use crate::config::ResKey;
use crate::diag::Diag;
use crate::hcl::{self, Step};
use crate::json::Json;
use crate::refs;
use crate::state::{Addr, Key};
use crate::value::{go_quote, Str, Type, Value};
use base64::Engine;
use std::collections::HashSet;

enum Shape {
    Text,
    Number,
    Flag,
    Bytes,
    /// Kept as it is, or read later.
    Any,
    List(&'static Shape),
    Map(&'static Shape),
    Fields(&'static [(&'static str, Shape)]),
}

use Shape::{Any, Bytes, Fields, Flag, List, Map, Number, Text};

const FILE: Shape = Fields(&[
    ("version", Any),
    ("terraform_version", Text),
    ("serial", Number),
    ("lineage", Text),
    ("outputs", Map(&Fields(&[("value", Any), ("type", Any), ("sensitive", Flag)]))),
    ("resources", List(&Fields(&[
        ("module", Text),
        ("mode", Text),
        ("type", Text),
        ("name", Text),
        ("each", Text),
        ("provider", Text),
        ("instances", List(&Fields(&[
            ("index_key", Any),
            ("status", Text),
            ("deposed", Text),
            ("schema_version", Number),
            ("attributes", Any),
            ("attributes_flat", Map(&Text)),
            ("sensitive_attributes", Any),
            ("identity_schema_version", Number),
            ("identity", Any),
            ("private", Bytes),
            ("dependencies", List(&Text)),
            ("create_before_destroy", Flag),
        ]))),
    ]))),
    ("check_results", List(&Fields(&[
        ("object_kind", Text),
        ("config_addr", Text),
        ("status", Text),
        ("objects", List(&Fields(&[("object_addr", Text), ("status", Text), ("failure_messages", List(&Text))]))),
    ]))),
]);

/// The first part of a document that is not what it should be.
fn misshapen(j: &Json, want: &Shape, path: &str) -> Option<String> {
    let wrong = |what: &str| {
        Some(match path {
            "" => "The state file does not conform to the expected JSON data structure.".to_string(),
            p => format!("The state file field {} has invalid value {what}", go_quote(p)),
        })
    };
    let kind = match j {
        Json::Null => return None,
        Json::Str(_) => "string",
        Json::Bool(_) => "bool",
        Json::Arr(_) => "array",
        Json::Obj(_) => "object",
        _ => "number",
    };
    match (want, j) {
        (Any, _) | (Text, Json::Str(_)) | (Flag, Json::Bool(_)) => None,
        (Bytes, Json::Str(s)) => {
            let at = base64::engine::general_purpose::STANDARD.decode(s).err().map(|e| match e {
                base64::DecodeError::InvalidByte(at, _) | base64::DecodeError::InvalidLastSymbol(at, _) => at,
                _ => s.len(),
            })?;
            Some(format!("The state file does not conform to the expected JSON data structure: illegal base64 data at input byte {at}."))
        }
        (Number, _) if kind == "number" => match j.compact() {
            n if n.parse::<u64>().is_ok() => None,
            n => wrong(&format!("number {n}")),
        },
        (List(each), Json::Arr(all)) => all.iter().find_map(|j| misshapen(j, each, path)),
        (Map(each), Json::Obj(all)) => all.iter().find_map(|(_, j)| misshapen(j, each, path)),
        (Fields(known), Json::Obj(all)) => all.iter().find_map(|(k, j)| {
            let (name, shape) = known.iter().find(|(n, _)| n == k)?;
            misshapen(j, shape, &if path.is_empty() { name.to_string() } else { format!("{path}.{name}") })
        }),
        _ => wrong(kind),
    }
}

/// A diagnostic as text.
fn said(d: Diag) -> String {
    if d.detail.is_empty() { d.summary } else { format!("{}: {}", d.summary, d.detail) }
}

fn steps(s: &str) -> Result<(Str, Vec<Step>), Diag> {
    hcl::parse_address(hcl::add_source("", s)).map_err(Diag::from)
}

fn module(s: &str) -> Result<Vec<(Str, Key)>, Diag> {
    let (root, more) = steps(s)?;
    let (path, left) = refs::module_prefix(&root, &more, hcl::Range::default())?;
    match left {
        0 => Ok(path),
        n if n == more.len() + 1 => Err(Diag::error("Invalid module instance address", "A module instance address must begin with \"module.\".")),
        _ => Err(Diag::error("Invalid module instance address", "The module instance address is followed by additional invalid content.")),
    }
}

/// Reads the address of a provider configuration in either notation, giving
/// it back in the current one if it was in the one from before providers had
/// namespaces.
pub fn provider(s: &str) -> Result<Option<String>, Diag> {
    let bad = |d: &str| Diag::error("Invalid provider configuration address", d);
    let (root, more) = steps(s)?;
    let (path, left) = refs::module_prefix(&root, &more, hcl::Range::default())?;
    if path.iter().any(|(_, k)| *k != Key::None) {
        return Err(bad("Provider address cannot contain module indexes"));
    }
    let word = if left > more.len() { Some(&root) } else { more.get(more.len() - left).and_then(|s| if let Step::Attr(n, _) = s { Some(n) } else { None }) };
    if left < 2 || word.is_none_or(|w| &**w != "provider") {
        return Err(bad("Provider address must begin with \"provider.\", followed by a provider type name."));
    }
    let rest = &more[more.len() + 1 - left..];
    // One of several instances of a configuration has its key at the end.
    let rest = match rest {
        [first, second, Step::Index(k, _)] if k.as_str().is_some() => &[first.clone(), second.clone()],
        _ => rest,
    };
    if rest.len() > 2 {
        return Err(bad("Extraneous operators after provider configuration alias."));
    }
    let alias = match rest.get(1) {
        None => String::new(),
        Some(Step::Attr(n, _)) => format!(".{n}"),
        Some(_) => return Err(bad("Provider type name must be followed by a configuration alias name.")),
    };
    match &rest[0] {
        Step::Index(k, _) => match k.as_str() {
            Some(s) => crate::registry::ProviderAddr::source(s).map(|_| None).map_err(|(s, d)| Diag::error(s, d)),
            None => Err(bad("The prefix \"provider.\" must be followed by a provider type name.")),
        },
        Step::Attr(n, _) => {
            let home = if &**n == "terraform" { "terraform.io/builtin" } else { "registry.terraform.io/-" };
            let at: String = path.iter().map(|(m, _)| format!("module.{m}.")).collect();
            Ok(Some(format!("{at}provider[{}]{alias}", go_quote(&format!("{home}/{n}")))))
        }
    }
}

/// The address of a resource, which is not one of its instances.
fn resource(s: &str) -> Result<(), Diag> {
    let (root, more) = steps(s)?;
    match refs::address(&root, &more, hcl::Range::default(), false)?.res {
        None => Err(Diag::error("Invalid address", "A resource address is required here. The module path must be followed by a resource specification.")),
        Some((_, _, _, Key::None)) => Ok(()),
        Some(_) => Err(Diag::error("Invalid address", "A resource address is required. This instance key identifies a specific resource instance, which is not expected here.")),
    }
}

/// The address of something that has check results, if its kind is known.
/// Returns whether it names an instance.
fn checkable(kind: &str, s: &str) -> Result<bool, Diag> {
    let bad = |d: String| Diag::error("Invalid checkable address", d);
    let (root, more) = steps(s)?;
    let (path, left) = refs::module_prefix(&root, &more, hcl::Range::default())?;
    let keyed = path.iter().any(|(_, k)| *k != Key::None);
    let all: Vec<Step> = std::iter::once(Step::Attr(root.clone(), hcl::Range::default())).chain(more.iter().cloned()).collect();
    let rest = &all[all.len() - left..];
    let Some(Step::Attr(word, _)) = rest.first() else {
        return Err(bad("Module path must be followed by either a resource instance address or an output value address.".into()));
    };
    let (keyword, title, what) = match kind {
        "resource" => return Ok(keyed || refs::address(&root, &more, hcl::Range::default(), false)?.res.is_some_and(|r| r.3 != Key::None)),
        "output" => ("output", "Output", "output value"),
        "check" => ("check", "Check", "check block"),
        _ => ("var", "Var", "variable value"),
    };
    if rest.len() != 2 || !matches!(rest[1], Step::Attr(..)) {
        return Err(bad(format!("{title} address must have only one attribute part after the keyword '{keyword}', giving the name of the {what}.")));
    }
    if &**word != keyword {
        return Err(bad(format!("{title} address must follow the module address with the keyword '{keyword}'.")));
    }
    Ok(keyed)
}

fn path(j: &Json) -> Result<(), String> {
    for step in j.as_arr() {
        let v = step.get("value").unwrap_or(&Json::Null);
        match step.get("type").and_then(Json::as_str).unwrap_or("") {
            "index" => {
                Value::from_json(v, &Type::Dyn).map_err(|e| format!("Error unmarshaling path step: Failed to unmarshal index step key: {e}"))?;
            }
            "get_attr" => match v {
                Json::Str(_) | Json::Null => {}
                v => return Err(format!("Error unmarshaling path step: Failed to unmarshal get attr step name: json: cannot unmarshal {} into Go value of type string", match v { Json::Arr(_) => "array", Json::Obj(_) => "object", Json::Bool(_) => "bool", _ => "number" })),
            },
            t => return Err(format!("Unsupported path step: Unsupported path step type {}", go_quote(t))),
        }
    }
    Ok(())
}

/// Everything that makes a document unusable as a state.
pub fn problems(j: &Json) -> Vec<String> {
    if let Some(why) = misshapen(j, &FILE, "") {
        return vec![format!("Invalid state file format: {why}")];
    }
    let text = |j: &Json, k: &str| j.get(k).and_then(Json::as_str).unwrap_or("").to_string();
    let list = |j: &Json, k: &str| j.get(k).map(|a| a.as_arr().to_vec()).unwrap_or_default();
    let mut out = Vec::new();
    let version = text(j, "terraform_version");
    if !version.is_empty() && crate::version::Version::parse(&version).is_none() {
        out.push(format!("Invalid Terraform version string: State file claims to have been written by Terraform version {}, which is not a valid version string.", go_quote(&version)));
    }
    let mut seen = HashSet::new();
    for r in list(j, "resources") {
        let (mode, ty, name) = (text(&r, "mode"), text(&r, "type"), text(&r, "name"));
        if mode != "managed" && mode != "data" {
            out.push(format!("Invalid resource mode in state: State contains a resource with mode {} ({} {}) which is not supported.", go_quote(&mode), go_quote(&ty), go_quote(&name)));
            continue;
        }
        let at = match text(&r, "module") {
            m if m.is_empty() => Vec::new(),
            m => match module(&m) {
                Ok(m) => m,
                Err(d) => {
                    out.push(said(d));
                    continue;
                }
            },
        };
        if let Err(d) = provider(&text(&r, "provider")) {
            out.push(said(d));
            continue;
        }
        let res = ResKey { data: mode == "data", ty: ty.as_str().into(), name: name.as_str().into() };
        let whole = Addr { module: at.clone(), res: res.clone(), key: Key::None };
        for i in list(&r, "instances") {
            let key = match i.get("index_key") {
                None | Some(Json::Null) => Key::None,
                Some(Json::Str(s)) => Key::Str(s.as_str().into()),
                Some(k @ (Json::Bool(_) | Json::Arr(_) | Json::Obj(_))) => {
                    let shown = match k {
                        Json::Bool(b) => b.to_string(),
                        k => k.compact(),
                    };
                    out.push(format!("Invalid resource instance metadata in state: Resource {whole} has an instance with the invalid instance key {shown}."));
                    continue;
                }
                // Any other number is cut down to a whole one.
                Some(n) => Key::Int(n.as_i64().unwrap_or_else(|| n.compact().parse::<f64>().unwrap_or(0.0) as i64)),
            };
            let a = Addr { key, ..whole.clone() };
            let bad: Vec<String> = list(&i, "sensitive_attributes").iter().filter_map(|p| path(p).err()).collect();
            if !bad.is_empty() {
                out.extend(bad);
                continue;
            }
            let status = text(&i, "status");
            if !matches!(&*status, "" | "tainted") {
                out.push(format!("Invalid resource instance metadata in state: Instance {a} has invalid status {}.", go_quote(&status)));
                continue;
            }
            out.extend(list(&i, "dependencies").iter().filter_map(|d| resource(d.as_str().unwrap_or("")).err()).map(said));
            let deposed = text(&i, "deposed");
            if !deposed.is_empty() && deposed.len() != 8 {
                out.push(format!("Invalid resource instance metadata in state: Instance {a} has an object with deposed key {}, which is not correctly formatted.", go_quote(&deposed)));
            } else if !seen.insert((a.clone(), deposed.clone())) {
                out.push(match &*deposed {
                    "" => format!("Duplicate resource instance in state: Instance {a} appears multiple times in the state file."),
                    d => format!("Duplicate resource instance in state: Instance {a} deposed object {} appears multiple times in the state file.", go_quote(d)),
                });
            }
        }
    }
    for (name, o) in j.get("outputs").map(Json::as_obj).unwrap_or(&[]) {
        let null = Json::Null;
        match o.get("type").map_or_else(|| Err("EOF".to_string()), Type::from_json) {
            Err(e) => out.push(format!("Invalid output value type in state: The state file has an invalid type specification for output {}: {e}.", go_quote(name))),
            Ok(ty) => if let Err(e) = Value::from_json(o.get("value").unwrap_or(&null), &ty) {
                out.push(format!("Invalid output value saved in state: The state file has an invalid value for output {}: {e}.", go_quote(name)));
            },
        }
    }
    for c in list(j, "check_results") {
        let kind = text(&c, "object_kind");
        // Kinds that only later versions know do no harm.
        if !matches!(&*kind, "resource" | "output" | "check" | "var") {
            continue;
        }
        let at = text(&c, "config_addr");
        match checkable(&kind, &at) {
            Err(d) => out.push(said(d)),
            Ok(true) => out.push(format!("invalid checkable config address {at}")),
            Ok(false) => out.extend(list(&c, "objects").iter().filter_map(|o| checkable(&kind, &text(o, "object_addr")).err()).map(said)),
        }
    }
    out
}

/// Whether `e` is about what a state file says, rather than about reading it.
pub fn is_problem(summary: &str) -> bool {
    matches!(
        summary,
        "Unsupported state file format" | "State format upgrade failed" | "Invalid state file format" | "Invalid Terraform version string" | "Invalid resource mode in state"
            | "Invalid module instance address" | "Invalid address" | "Index value required" | "Invalid address operator" | "Invalid provider configuration address" | "Invalid resource instance metadata in state"
            | "Duplicate resource instance in state" | "Invalid output value type in state" | "Invalid output value saved in state" | "Unsupported path step"
            | "Error unmarshaling path step" | "Invalid checkable address"
    )
}

