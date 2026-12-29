//! The records that stack plans and stack states are made of, as protocol
//! buffers: `tfstackdata1`, `tfplan` and the RPC's own messages.

use super::addr::Key;
use crate::render::{PStep, Path as VPath};
use crate::state::{Addr, Obj};
use crate::value::{Type, Value, SENSITIVE};
use crate::wire::{field, Fields, Msg};
use std::collections::{BTreeMap, BTreeSet};

/// A chain of embedded stack instances below the main stack.
pub type StackInst = Vec<(String, Key)>;

pub fn stack_prefix(s: &[(String, Key)]) -> String {
    s.iter().map(|(n, k)| format!("stack.{n}{k}")).collect::<Vec<_>>().join(".")
}

fn join(prefix: String, item: String) -> String {
    if prefix.is_empty() { item } else { format!("{prefix}.{item}") }
}

/// A component, however many instances it has.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Comp {
    pub stack: StackInst,
    pub name: String,
}

impl std::fmt::Display for Comp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&join(stack_prefix(&self.stack), format!("component.{}", self.name)))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Instance {
    pub comp: Comp,
    pub key: Key,
}

impl std::fmt::Display for Instance {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}{}", self.comp, self.key)
    }
}

impl Instance {
    /// The address without any instance keys.
    pub fn config(&self) -> String {
        let mut out: Vec<String> = self.comp.stack.iter().map(|(n, _)| format!("stack.{n}")).collect();
        out.push(format!("component.{}", self.comp.name));
        out.join(".")
    }

    pub fn parse(s: &str) -> Option<Instance> {
        let mut steps = Vec::new();
        let mut rest = s;
        loop {
            let (kind, after) = rest.split_once('.')?;
            let end = after.find(['.', '[']).unwrap_or(after.len());
            let name = &after[..end];
            if !crate::hcl::valid_identifier(name) {
                return None;
            }
            rest = &after[end..];
            let mut key = Key::None;
            if let Some(r) = rest.strip_prefix('[') {
                let (k, used) = if let Some(q) = r.strip_prefix('"') {
                    let mut esc = false;
                    let close = q.find(|c| {
                        let hit = c == '"' && !esc;
                        esc = c == '\\' && !esc;
                        hit
                    })?;
                    let text = crate::json::Json::parse(&r[..close + 2]).ok()?;
                    (Key::Str(text.as_str()?.to_string()), close + 2)
                } else if r.starts_with("*]") {
                    (Key::Wildcard, 1)
                } else {
                    let close = r.find(']')?;
                    (r[..close].parse().ok().map(Key::Int)?, close)
                };
                key = k;
                rest = r[used..].strip_prefix(']')?;
            }
            match kind {
                "stack" => {
                    steps.push((name.to_string(), key));
                    rest = rest.strip_prefix('.')?;
                }
                "component" if rest.is_empty() => return Some(Instance { comp: Comp { stack: steps, name: name.into() }, key }),
                _ => return None,
            }
        }
    }
}

pub fn any(name: &str, body: &[u8]) -> Vec<u8> {
    Msg::new().str(1, &format!("type.googleapis.com/{name}")).bytes(2, body).0
}

/// A `tfplan.DynamicValue` of a value without marks.
pub fn plan_value(v: &Value, ty: &Type) -> Vec<u8> {
    Msg::new().bytes(1, &crate::wire::pack(&v.unmark_deep(), ty)).0
}

/// A `tfplan.Path`.
pub fn plan_path(p: &VPath) -> Vec<u8> {
    p.iter().fold(Msg::new(), |m, step| {
        let s = match step {
            PStep::Attr(n) => Msg::new().str(1, n),
            PStep::Index(k) => Msg::new().msg(2, &plan_value(k, &k.ty)),
        };
        m.msg(1, &s.0)
    })
    .0
}

pub fn read_plan_path(b: &[u8]) -> Option<VPath> {
    Fields(b)
        .filter(|(n, _)| *n == 1)
        .map(|(_, f)| {
            let step = f.bytes();
            if let Some(n) = field(step, 1) {
                return Some(PStep::Attr(n.str().into()));
            }
            let raw = field(field(step, 2)?.bytes(), 1)?.bytes();
            let key = crate::wire::unpack(raw, &Type::Num).or_else(|_| crate::wire::unpack(raw, &Type::Str)).ok()?;
            Some(PStep::Index(key))
        })
        .collect()
}

/// A `terraform1.stacks.AttributePath`.
pub fn rpc_path(p: &VPath) -> Vec<u8> {
    p.iter().fold(Msg::new(), |m, step| {
        let s = match step {
            PStep::Attr(n) => Msg::new().str(1, n),
            PStep::Index(k) => match k.as_str() {
                Some(s) => Msg::new().msg(2, s.as_bytes()),
                None => {
                    let mut s = Msg::new();
                    s.0.push(3 << 3);
                    let mut n = k.as_num().and_then(crate::num::Num::to_i64).unwrap_or(0) as u64;
                    while n >= 0x80 {
                        s.0.push(n as u8 | 0x80);
                        n >>= 7;
                    }
                    s.0.push(n as u8);
                    s
                }
            },
        };
        m.msg(1, &s.0)
    })
    .0
}

/// A `terraform1.stacks.DynamicValue`.
pub fn rpc_value(v: &Value, ty: &Type) -> Vec<u8> {
    crate::state::marked_paths(v).iter().fold(Msg::new().bytes(1, &crate::wire::pack(&v.unmark_deep(), ty)), |m, p| m.msg(2, &rpc_path(p))).0
}

/// A `tfstackdata1.DynamicValue`.
pub fn record_value(v: &Value, ty: &Type) -> Vec<u8> {
    crate::state::marked_paths(v).iter().fold(Msg::new().msg(1, &plan_value(v, ty)), |m, p| m.msg(2, &plan_path(p))).0
}

pub fn read_record_value(b: &[u8]) -> Result<Value, String> {
    let raw = field(b, 1).and_then(|v| field(v.bytes(), 1)).map_or(&[][..], |f| f.bytes());
    let mut v = crate::wire::unpack(raw, &Type::Dyn)?;
    for (_, p) in Fields(b).filter(|(n, _)| *n == 2) {
        let path = read_plan_path(p.bytes()).ok_or("invalid sensitive value path")?;
        v = crate::state::update_path(&v, &path, &|x| x.clone().marked(SENSITIVE));
    }
    Ok(v)
}

/// A `StateResourceInstanceObjectV1`.
pub fn record_object(o: &Obj, provider: &str) -> Vec<u8> {
    let mut m = Msg::new().bytes(1, o.attrs.as_ref().map(|a| a.compact()).unwrap_or_default().as_bytes());
    for p in &o.sensitive {
        m = m.msg(2, &plan_path(p));
    }
    m = m.int(3, o.schema_version).int(4, if o.tainted { 2 } else { 1 });
    for d in &o.deps {
        m = m.str(5, d);
    }
    m.int(6, i64::from(o.cbd)).str(7, provider).bytes(8, &o.private).0
}

pub fn read_object(b: &[u8]) -> Result<(Obj, String), String> {
    let text = |n: u32| field(b, n).map_or("", |f| f.str());
    let int = |n: u32| field(b, n).map_or(0, |f| f.int());
    let mut o = Obj { schema_version: int(3), cbd: int(6) != 0, private: field(b, 8).map_or(Vec::new(), |f| f.bytes().to_vec()), ..Obj::default() };
    o.attrs = field(b, 1).map(|f| crate::json::Json::parse(f.str()).map_err(|_| "invalid attributes".to_string())).transpose()?;
    o.tainted = match int(4) {
        1 => false,
        2 => true,
        _ => return Err("unsupported status UNKNOWN".into()),
    };
    for (n, f) in Fields(b) {
        match n {
            2 => o.sensitive.push(read_plan_path(f.bytes()).ok_or("invalid sensitive value path")?),
            5 => o.deps.push(f.str().to_string()),
            _ => {}
        }
    }
    Ok((o, text(7).to_string()))
}

#[derive(Default, Clone)]
pub struct ComponentState {
    pub dependencies: BTreeSet<Comp>,
    pub dependents: BTreeSet<Comp>,
    pub outputs: BTreeMap<String, Value>,
    pub inputs: BTreeMap<String, Value>,
    /// By address and deposed key, with the provider configuration of each.
    pub objects: BTreeMap<(Addr, Option<String>), (Obj, String)>,
}

/// What a previous apply left behind.
#[derive(Default, Clone)]
pub struct StackState {
    pub components: BTreeMap<Instance, ComponentState>,
    pub outputs: BTreeMap<String, Value>,
    pub inputs: BTreeMap<String, Value>,
    /// The records as given, each an encoded `Any`.
    pub raw: BTreeMap<String, Vec<u8>>,
}

/// The fields of a state key, which are separated by commas outside quotes.
fn key_fields(s: &str) -> Vec<&str> {
    let (mut out, mut from, mut quoted, mut esc) = (Vec::new(), 0, false, false);
    for (i, c) in s.char_indices() {
        if c == ',' && !quoted {
            out.push(&s[from..i]);
            from = i + 1;
            continue;
        }
        if c == '\\' {
            esc = true;
            continue;
        }
        if c == '"' && !esc {
            quoted = !quoted;
        }
        esc = false;
    }
    out.push(&s[from..]);
    out
}

impl StackState {
    pub fn has_stack(&self, s: &[(String, Key)]) -> bool {
        s.is_empty() || self.components.keys().any(|c| c.comp.stack.starts_with(s))
    }

    /// Adds one record; `any` is an encoded `google.protobuf.Any`.
    pub fn add(&mut self, key: &str, any: &[u8]) -> Result<(), String> {
        let go = crate::value::go_quote;
        if self.raw.insert(key.to_string(), any.to_vec()).is_some() {
            return Err(format!("duplicate raw state object key {}", go(key)));
        }
        let bad = |why: String| format!("invalid tracking key {} in state: {why}", go(key));
        if key.len() < 4 {
            return Err(bad("too short to be a valid state key".into()));
        }
        let (kind, rest) = key.split_at_checked(4).ok_or_else(|| bad(format!("invalid key type prefix {}", go(key))))?;
        if !matches!(kind, "RSRC" | "CMPT" | "OTPT" | "VRBL") {
            if !kind.chars().all(|c| c.is_ascii_alphabetic()) {
                return Err(bad(format!("invalid key type prefix {}", go(kind))));
            }
            return match kind.starts_with(|c: char| c.is_ascii_uppercase()) {
                true => Err(format!("state was created by a newer version of Terraform Core (unrecognized tracking key {})", go(key))),
                false => Ok(()),
            };
        }
        let url = field(any, 1).map_or("", |f| f.str());
        let body = field(any, 2).map_or(&[][..], |f| f.bytes());
        let is = |name: &str| url.rsplit('/').next() == Some(name);
        let fields = key_fields(rest);
        let unsupported = |of: &str| format!("unsupported message type {} for {of} state", url.rsplit('/').next().unwrap_or(""));
        match (kind, &fields[..]) {
            ("CMPT", [a]) => {
                let at = Instance::parse(a).ok_or_else(|| bad(format!("component instance key has invalid component instance address {}", go(a))))?;
                if !is("tfstackdata1.StateComponentInstanceV1") {
                    return Err(unsupported(a));
                }
                let c = self.components.entry(at).or_default();
                for (n, f) in Fields(body) {
                    let entry = |f: &[u8]| -> Result<(String, Value), String> {
                        let name = field(f, 1).map_or("", |f| f.str()).to_string();
                        let v = read_record_value(field(f, 2).map_or(&[], |f| f.bytes())).map_err(|e| format!("decoding value {} for {a}: {e}", go(&name)))?;
                        Ok((name, v))
                    };
                    match n {
                        1 => drop(c.outputs.extend([entry(f.bytes())?])),
                        2 => drop(c.inputs.extend([entry(f.bytes())?])),
                        3 | 4 => {
                            let dep = Instance::parse(f.str()).ok_or_else(|| format!("invalid required component address {} for {a}", go(f.str())))?;
                            if n == 3 { c.dependencies.insert(dep.comp) } else { c.dependents.insert(dep.comp) };
                        }
                        _ => {}
                    }
                }
            }
            ("RSRC", [a, r, deposed]) => {
                let at = Instance::parse(a).ok_or_else(|| bad(format!("resource instance object key has invalid component instance address {}", go(a))))?;
                let res = crate::state::Target::read_instance(r, "").map_err(|_| bad(format!("resource instance object key has invalid resource instance address {}", go(r))))?;
                let full = format!("{a}.{r}");
                if !is("tfstackdata1.StateResourceInstanceObjectV1") {
                    return Err(format!("unsupported message type {} for state of {full}", url.rsplit('/').next().unwrap_or("")));
                }
                let object = read_object(body).map_err(|e| format!("invalid stored state object for {full}: {e}"))?;
                let deposed = (*deposed != "cur").then(|| deposed.to_string());
                self.components.entry(at).or_default().objects.insert((res, deposed), object);
            }
            ("OTPT" | "VRBL", [a]) => {
                let variable = kind == "VRBL";
                let name = a.strip_prefix(if variable { "var." } else { "output." }).filter(|n| crate::hcl::valid_identifier(n));
                let what = if variable { "variable" } else { "output" };
                let name = name.ok_or_else(|| bad(format!("{what} key has invalid {what} address {}", go(a))))?;
                let v = if variable && is("google.protobuf.Empty") {
                    Value::null(Type::Dyn)
                } else if is("tfstackdata1.DynamicValue") {
                    read_record_value(body).map_err(|e| format!("failed to decode {a}: {e}"))?
                } else {
                    return Err(unsupported(a));
                };
                if variable { &mut self.inputs } else { &mut self.outputs }.insert(name.to_string(), v);
            }
            _ => return Err(bad("unsupported extra field in state key".into())),
        }
        Ok(())
    }
}
