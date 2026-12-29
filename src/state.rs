//! Resource addresses, state snapshots (format version 4) and their storage.

use crate::config::{ResKey, VERSION};
use crate::json::Json;
use crate::num::Num;
use crate::render::{PStep, Path as VPath};
use crate::value::{go_quote, Str, Type, Value};
use base64::Engine;
use std::collections::BTreeMap;
use std::fmt;
use std::fs;
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

// ---- Addresses ----

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Key {
    None,
    Int(i64),
    Str(Str),
}

impl Key {
    pub fn value(&self) -> Option<Value> {
        match self {
            Key::None => None,
            Key::Int(i) => Some(Value::int(*i)),
            Key::Str(s) => Some(Value::str(s)),
        }
    }
}

/// The key of instances that are not known yet, written `[*]`.
pub const UNKNOWN_KEY: &str = "\u{1}*";

impl fmt::Display for Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Key::None => Ok(()),
            Key::Int(i) => write!(f, "[{i}]"),
            Key::Str(s) if &**s == UNKNOWN_KEY => f.write_str("[*]"),
            Key::Str(s) => write!(f, "[{}]", go_quote(s)),
        }
    }
}

pub type ModPath = Vec<(Str, Key)>;

pub fn mod_str(p: &[(Str, Key)]) -> String {
    p.iter().map(|(n, k)| format!("module.{n}{k}")).collect::<Vec<_>>().join(".")
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Addr {
    pub module: ModPath,
    pub res: ResKey,
    pub key: Key,
}

impl fmt::Display for Addr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let m = mod_str(&self.module);
        write!(f, "{m}{}{}{}", if m.is_empty() { "" } else { "." }, self.res, self.key)
    }
}

impl Addr {
    /// Whether this stands for instances that are not known yet.
    pub fn is_open(&self) -> bool {
        let open = |k: &Key| matches!(k, Key::Str(s) if &**s == UNKNOWN_KEY);
        open(&self.key) || self.module.iter().any(|(_, k)| open(k))
    }

    /// The configuration-level address, without any instance keys.
    pub fn config_str(&self) -> String {
        let mut out = String::new();
        for (n, _) in &self.module {
            out += &format!("module.{n}.");
        }
        out + &self.res.to_string()
    }
}

/// A parsed address, which may cover a whole module or resource.
#[derive(Clone, Debug, PartialEq)]
pub struct Target {
    pub module: ModPath,
    pub res: Option<(ResKey, Option<Key>)>,
    /// Whether the last module step named one specific instance.
    pub module_keyed: bool,
}

/// Stands for `*` inside a parsed name: a letter, so the address still reads
/// as an identifier.
pub const WILD: char = '\u{a66e}';

/// Puts the stand-in where `*` is written in a name. Index brackets are left
/// alone.
pub fn mark_wild(s: &str) -> String {
    let (mut depth, mut quoted, mut escaped) = (0, false, false);
    s.chars().map(|c| {
        match c {
            _ if escaped => escaped = false,
            '\\' if quoted => escaped = true,
            '"' => quoted = !quoted,
            '[' if !quoted => depth += 1,
            ']' if !quoted => depth -= 1,
            '*' if !quoted && depth == 0 => return WILD,
            _ => {}
        }
        c
    }).collect()
}

/// Whether `name` fits `pattern`, in which the stand-in matches any run of
/// characters.
pub fn like(pattern: &str, name: &str) -> bool {
    let mut parts = pattern.split(WILD);
    let first = parts.next().unwrap_or("");
    let Some(mut rest) = name.strip_prefix(first) else { return false };
    let mut parts = parts.peekable();
    if parts.peek().is_none() {
        return rest.is_empty();
    }
    while let Some(part) = parts.next() {
        if parts.peek().is_none() {
            return rest.ends_with(part);
        }
        match rest.find(part) {
            Some(at) => rest = &rest[at + part.len()..],
            None => return false,
        }
    }
    true
}

impl Target {
    /// Whether the resource named here (with any `*`) is `r`.
    pub fn names(&self, r: &ResKey) -> bool {
        self.res.as_ref().is_some_and(|(p, _)| p.data == r.data && like(&p.ty, &r.ty) && like(&p.name, &r.name))
    }

    pub fn parse(s: &str) -> Result<Target, String> {
        let mut toks: Vec<(String, Key)> = Vec::new();
        let mut rest = s.trim();
        let bad = || format!("Invalid address {}: a resource or module address is required, such as \"aws_instance.example\" or \"module.example\".", go_quote(s));
        loop {
            let n = rest.find(['.', '[']).unwrap_or(rest.len());
            let name = &rest[..n];
            if !crate::hcl::valid_identifier(name) {
                return Err(bad());
            }
            rest = &rest[n..];
            let mut key = Key::None;
            if let Some(r) = rest.strip_prefix('[') {
                let end = if r.starts_with('"') {
                    let mut esc = false;
                    1 + r[1..].find(|c| { let q = c == '"' && !esc; esc = c == '\\' && !esc; q }).ok_or_else(bad)? + 1
                } else {
                    r.find(']').ok_or_else(bad)?
                };
                key = match Json::parse(&r[..end]).map_err(|_| bad())? {
                    Json::Str(s) => Key::Str(s.as_str().into()),
                    j => Key::Int(j.as_i64().filter(|i| *i >= 0).ok_or_else(bad)?),
                };
                rest = r[end..].strip_prefix(']').ok_or_else(bad)?;
            }
            toks.push((name.into(), key));
            match rest.strip_prefix('.') {
                Some(r) => rest = r,
                None if rest.is_empty() => break,
                None => return Err(bad()),
            }
        }
        let mut t = Target { module: Vec::new(), res: None, module_keyed: false };
        let mut i = 0;
        while i + 1 < toks.len() && toks[i].0 == "module" && toks[i].1 == Key::None {
            t.module_keyed = toks[i + 1].1 != Key::None;
            t.module.push((toks[i + 1].0.as_str().into(), toks[i + 1].1.clone()));
            i += 2;
        }
        let data = toks.get(i).is_some_and(|t| t.0 == "data");
        i += data as usize;
        match &toks[i..] {
            [] if !data && !t.module.is_empty() => {}
            [(ty, Key::None), (name, key)] => {
                let res = ResKey { data, ty: ty.as_str().into(), name: name.as_str().into() };
                t.res = Some((res, Some(key.clone()).filter(|k| *k != Key::None)));
            }
            _ => return Err(bad()),
        }
        Ok(t)
    }

    /// Reads an address that somebody typed, saying exactly what is wrong
    /// with it. `file` is the name to show for it, if it is to be shown.
    pub fn read(s: &str, file: &str) -> Result<Target, crate::diag::Diag> {
        use crate::refs::Mode;
        let id = crate::hcl::add_source(file, s);
        let place = |mut d: crate::diag::Diag| {
            if file.is_empty() {
                d.range = Some(crate::hcl::Range { file: crate::hcl::add_source("", ""), start: 0, end: 0 });
            }
            d
        };
        let (root, steps) = crate::hcl::parse_address(id).map_err(|e| place(e.into()))?;
        let whole = crate::hcl::Range { file: id, start: 0, end: s.len() as u32 };
        let a = crate::refs::address(&root, &steps, whole, false).map_err(place)?;
        let res = match a.res {
            None => None,
            Some((m @ (Mode::Managed | Mode::Data), ty, name, k)) => Some((ResKey { data: m == Mode::Data, ty, name }, Some(k).filter(|k| *k != Key::None))),
            Some(_) => return Err(place(crate::diag::Diag::error("Invalid address", "Only managed and data resources can be selected here.").at(whole))),
        };
        Ok(Target { module_keyed: a.module.last().is_some_and(|m| m.1 != Key::None), module: a.module, res })
    }

    /// One resource instance that somebody typed the address of.
    pub fn read_instance(s: &str, file: &str) -> Result<Addr, crate::diag::Diag> {
        let t = Target::read(s, file)?;
        t.instance().ok_or_else(|| {
            let id = if file.is_empty() { crate::hcl::add_source("", "") } else { crate::hcl::add_source(file, s) };
            crate::diag::Diag::error("Invalid address", "A resource instance address is required here. The module path must be followed by a resource instance specification.").at(crate::hcl::Range { file: id, start: 0, end: if file.is_empty() { 0 } else { s.len() as u32 } })
        })
    }

    /// Whether everything that `o` selects is selected by this one, too.
    pub fn contains(&self, o: &Target) -> bool {
        let inside = self.module.len() <= o.module.len() && self.module.iter().zip(&o.module).enumerate().all(|(i, (a, b))| like(&a.0, &b.0) && (a.1 == b.1 || (i + 1 == self.module.len() && self.res.is_none() && !self.module_keyed)));
        inside && match (&self.res, &o.res) {
            (None, _) => true,
            (Some(a), Some(b)) => self.module.len() == o.module.len() && self.names(&b.0) && (a.1.is_none() || a.1 == b.1),
            _ => false,
        }
    }

    pub fn covers(&self, a: &Addr) -> bool {
        let n = self.module.len();
        let module = a.module.len() >= n
            && self.module.iter().zip(&a.module).enumerate().all(|(i, ((n1, k1), (n2, k2)))| {
                like(n1, n2) && (k1 == k2 || (*k1 == Key::None && (i + 1 < n || !self.module_keyed)))
            });
        module && match &self.res {
            None => true,
            Some((_, k)) => a.module.len() == n && self.names(&a.res) && k.as_ref().is_none_or(|k| *k == a.key),
        }
    }

    /// What a `state` command takes the address to mean. Naming a module stands
    /// for all its instances, but a module on the way to a resource, or one
    /// being moved, is only the instance written.
    pub fn selects(&self, a: &Addr, moving: bool) -> bool {
        self.covers(a) && (!(moving || self.res.is_some()) || self.module.iter().zip(&a.module).all(|(x, y)| x.1 == y.1))
    }

    /// Exactly one resource instance.
    pub fn instance(&self) -> Option<Addr> {
        let (r, k) = self.res.clone()?;
        Some(Addr { module: self.module.clone(), res: r, key: k.unwrap_or(Key::None) })
    }
}

// ---- Snapshots ----

#[derive(Clone, Debug, Default)]
pub struct Obj {
    pub schema_version: i64,
    /// Attributes in their stored form; decoding them needs a schema.
    pub attrs: Option<Json>,
    pub flat: Option<Json>,
    pub sensitive: Vec<VPath>,
    pub private: Vec<u8>,
    pub deps: Vec<String>,
    pub cbd: bool,
    pub tainted: bool,
    pub identity: Option<(i64, Json)>,
}

#[derive(Clone, Debug, Default)]
pub struct Inst {
    pub provider: String,
    pub current: Option<Obj>,
    pub deposed: BTreeMap<String, Obj>,
}

#[derive(Clone, Debug, Default)]
pub struct State {
    pub serial: i64,
    pub lineage: String,
    pub outputs: BTreeMap<Str, Value>,
    pub resources: BTreeMap<Addr, Inst>,
    pub checks: Option<Json>,
    pub version: String,
}

fn obj(items: Vec<(&str, Json)>) -> Json {
    Json::Obj(items.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}

impl State {
    pub fn is_empty(&self) -> bool {
        self.resources.is_empty() && self.outputs.is_empty()
    }

    /// Whether there is no state at all. A snapshot without a lineage, which
    /// the first format allowed, is still there if it holds something.
    pub fn absent(&self) -> bool {
        self.lineage.is_empty() && self.is_empty()
    }

    pub fn module_exists(&self, p: &ModPath) -> bool {
        self.resources.keys().any(|a| a.module.starts_with(p))
    }

    pub fn remove(&mut self, a: &Addr) {
        self.resources.remove(a);
    }

    pub fn parse(text: &str) -> Result<State, String> {
        const BAD: &str = "Unsupported state file format";
        let lacking = format!("{BAD}: The state file does not have a \"version\" attribute, which is required to identify the format version.");
        if text.starts_with("tfstate") {
            return Err(format!("{BAD}: The state is stored in a legacy binary format that is not supported since Terraform v0.7. To continue, first upgrade the state using Terraform 0.6.16 or earlier."));
        }
        let j = Json::parse(text).map_err(|_| format!("2 problems:\n\n- {BAD}: The state file could not be parsed as JSON: syntax error at byte offset {}.\n- {lacking}", Json::error_at(text)))?;
        let root = match &j {
            Json::Obj(_) | Json::Null => None,
            Json::Str(_) => Some("string"),
            Json::Bool(_) => Some("bool"),
            Json::Arr(_) => Some("array"),
            _ => Some("number"),
        };
        if let Some(what) = root {
            return Err(format!("2 problems:\n\n- {BAD}: The version in the state file is {what}. A positive whole number is required.\n- {lacking}"));
        }
        match j.get("version").and_then(Json::as_i64) {
            Some(4) => {}
            Some(0) => return Err(format!("{BAD}: The state file uses JSON syntax but has a version number of zero. There was never a JSON-based state format zero, so this state file is invalid and cannot be processed.")),
            Some(v @ 1..=3) => return crate::oldstate::upgrade(&j, v),
            Some(v) if v > 4 => {
                let by = j.get("terraform_version").and_then(Json::as_str).filter(|v| crate::version::Version::parse(v).is_some());
                let by = by.map_or("may have been created by a newer version of Terraform".to_string(), |v| format!("was created by Terraform {v}"));
                return Err(format!("{BAD}: The state file uses format version {v}, which is not supported by Terraform {VERSION}. This state file {by}."));
            }
            _ if j.get("version").is_some_and(|v| !matches!(v, Json::Null)) => {
                let what = match j.get("version") { Some(Json::Str(_)) => "string".into(), Some(Json::Bool(_)) => "bool".into(), Some(Json::Arr(_)) => "array".into(), Some(Json::Obj(_)) => "object".into(), Some(v) => format!("number {}", v.compact()), None => String::new() };
                return Err(format!("{BAD}: The version in the state file is {what}. A positive whole number is required."));
            }
            _ => return Err(lacking),
        }
        match &crate::statefile::problems(&j)[..] {
            [] => {}
            [one] => return Err(one.clone()),
            all => return Err(format!("{} problems:\n\n- {}", all.len(), all.join("\n- "))),
        }
        let s = |j: &Json, k: &str| j.get(k).and_then(Json::as_str).unwrap_or("").to_string();
        let mut st = State { serial: j.get("serial").and_then(Json::as_i64).unwrap_or(0), lineage: s(&j, "lineage"), version: s(&j, "terraform_version"), checks: j.get("check_results").cloned(), ..State::default() };
        for (k, o) in j.get("outputs").map(Json::as_obj).unwrap_or(&[]) {
            let ty = Type::from_json(o.get("type").unwrap_or(&Json::str("dynamic")))?;
            let mut v = Value::from_json(o.get("value").unwrap_or(&Json::Null), &ty)?;
            if o.get("sensitive").and_then(Json::as_bool) == Some(true) {
                v = v.marked(crate::value::SENSITIVE);
            }
            st.outputs.insert(k.as_str().into(), v);
        }
        for r in j.get("resources").map(Json::as_arr).unwrap_or(&[]) {
            let module = match s(r, "module") {
                m if m.is_empty() => Vec::new(),
                m => Target::parse(&m)?.module,
            };
            let res = ResKey { data: s(r, "mode") == "data", ty: s(r, "type").as_str().into(), name: s(r, "name").as_str().into() };
            let provider = s(r, "provider");
            let provider = crate::statefile::provider(&provider).ok().flatten().unwrap_or(provider);
            for i in r.get("instances").map(Json::as_arr).unwrap_or(&[]) {
                let key = match i.get("index_key") {
                    None | Some(Json::Null) => Key::None,
                    Some(Json::Str(s)) => Key::Str(s.as_str().into()),
                    Some(n) => Key::Int(n.as_i64().unwrap_or_else(|| n.compact().parse::<f64>().unwrap_or(0.0) as i64)),
                };
                let b64 = |k: &str| base64::engine::general_purpose::STANDARD.decode(s(i, k)).unwrap_or_default();
                let o = Obj {
                    schema_version: i.get("schema_version").and_then(Json::as_i64).unwrap_or(0),
                    attrs: i.get("attributes").filter(|a| !matches!(a, Json::Null)).cloned().or_else(|| i.get("attributes_flat").is_none_or(|f| f.as_obj().is_empty()).then(|| Json::Obj(Vec::new()))),
                    flat: i.get("attributes_flat").filter(|a| !a.as_obj().is_empty()).cloned(),
                    sensitive: i.get("sensitive_attributes").map(Json::as_arr).unwrap_or(&[]).iter().filter_map(parse_path).collect(),
                    private: b64("private"),
                    deps: i.get("dependencies").map(Json::as_arr).unwrap_or(&[]).iter().filter_map(|d| d.as_str().map(String::from)).collect(),
                    cbd: i.get("create_before_destroy").and_then(Json::as_bool).unwrap_or(false),
                    tainted: s(i, "status") == "tainted",
                    identity: i.get("identity").filter(|x| !matches!(x, Json::Null)).map(|x| (i.get("identity_schema_version").and_then(Json::as_i64).unwrap_or(0), x.clone())),
                };
                let inst = st.resources.entry(Addr { module: module.clone(), res: res.clone(), key }).or_default();
                inst.provider.clone_from(&provider);
                match s(i, "deposed") {
                    d if d.is_empty() => inst.current = Some(o),
                    d => {
                        inst.deposed.insert(d, o);
                    }
                }
            }
        }
        Ok(st)
    }

    pub fn to_json(&self) -> Json {
        let outputs = self.outputs.iter().map(|(k, v)| {
            let mut o = vec![("value", v.unmark_deep().to_json(&v.ty)), ("type", v.ty.to_json())];
            if v.marks & crate::value::SENSITIVE != 0 {
                o.push(("sensitive", Json::Bool(true)));
            }
            (k.to_string(), obj(o))
        });
        let mut groups: Vec<((String, bool, Str, Str), Vec<(&Addr, &Inst)>)> = Vec::new();
        let mut sorted: Vec<_> = self.resources.iter().collect();
        sorted.sort_by_cached_key(|(a, _)| (mod_str(&a.module), !a.res.data, a.res.ty.clone(), a.res.name.clone(), a.key.clone()));
        for (a, i) in sorted {
            let g = (mod_str(&a.module), !a.res.data, a.res.ty.clone(), a.res.name.clone());
            match groups.last_mut() {
                Some((k, v)) if *k == g => v.push((a, i)),
                _ => groups.push((g, vec![(a, i)])),
            }
        }
        let resources = groups.into_iter().map(|((module, managed, ty, name), insts)| {
            let mut r = Vec::new();
            if !module.is_empty() {
                r.push(("module", Json::str(module)));
            }
            r.push(("mode", Json::str(if managed { "managed" } else { "data" })));
            r.push(("type", Json::str(&*ty)));
            r.push(("name", Json::str(&*name)));
            r.push(("provider", Json::str(insts[0].1.provider.clone())));
            let list = insts.iter().flat_map(|(a, i)| {
                let deposed = i.deposed.iter().map(|(d, o)| (Some(d), o));
                i.current.iter().map(|o| (None, o)).chain(deposed).map(|(d, o)| o.to_json(&a.key, d)).collect::<Vec<_>>()
            }).collect();
            r.push(("instances", Json::Arr(list)));
            obj(r)
        }).collect();
        obj(vec![
            ("version", Json::int(4)),
            ("terraform_version", Json::str(VERSION)),
            ("serial", Json::int(self.serial)),
            ("lineage", Json::str(self.lineage.clone())),
            ("outputs", Json::Obj(outputs.collect())),
            ("resources", Json::Arr(resources)),
            ("check_results", self.checks.clone().unwrap_or(Json::Null)),
        ])
    }

    pub fn text(&self) -> String {
        self.to_json().pretty(2) + "\n"
    }

    /// Whether two snapshots differ in anything but bookkeeping.
    pub fn same_content(&self, o: &State) -> bool {
        let strip = |s: &State| State { serial: 0, lineage: String::new(), ..s.clone() }.to_json().compact();
        strip(self) == strip(o)
    }
}

impl Obj {
    fn to_json(&self, key: &Key, deposed: Option<&String>) -> Json {
        let mut o = Vec::new();
        match key {
            Key::None => {}
            Key::Int(i) => o.push(("index_key", Json::int(*i))),
            Key::Str(s) => o.push(("index_key", Json::str(&**s))),
        }
        if self.tainted {
            o.push(("status", Json::str("tainted")));
        }
        if let Some(d) = deposed {
            o.push(("deposed", Json::str(d.clone())));
        }
        o.push(("schema_version", Json::int(self.schema_version)));
        o.extend(self.attrs.clone().map(|a| ("attributes", a)));
        o.extend(self.flat.clone().map(|a| ("attributes_flat", a)));
        if self.attrs.is_some() || self.flat.is_some() {
            o.push(("sensitive_attributes", Json::Arr(self.sensitive.iter().map(path_json).collect())));
        }
        o.push(("identity_schema_version", Json::int(self.identity.as_ref().map_or(0, |i| i.0))));
        o.extend(self.identity.clone().map(|i| ("identity", i.1)));
        if !self.private.is_empty() {
            o.push(("private", Json::str(base64::engine::general_purpose::STANDARD.encode(&self.private))));
        }
        if !self.deps.is_empty() {
            o.push(("dependencies", Json::Arr(self.deps.iter().map(|d| Json::str(d.clone())).collect())));
        }
        if self.cbd {
            o.push(("create_before_destroy", Json::Bool(true)));
        }
        obj(o)
    }
}

pub fn path_json(p: &VPath) -> Json {
    Json::Arr(p.iter().map(|s| match s {
        PStep::Attr(n) => obj(vec![("type", Json::str("get_attr")), ("value", Json::str(&**n))]),
        PStep::Index(v) => obj(vec![("type", Json::str("index")), ("value", v.to_json(&Type::Dyn))]),
    }).collect())
}

pub fn parse_path(j: &Json) -> Option<VPath> {
    j.as_arr().iter().map(|s| {
        let v = s.get("value")?;
        match s.get("type")?.as_str()? {
            "get_attr" => Some(PStep::Attr(v.as_str()?.into())),
            _ => Some(PStep::Index(Value::from_json(v, &Type::Dyn).ok()?)),
        }
    }).collect()
}

/// Paths of every value carrying a mark.
pub fn marked_paths(v: &Value) -> Vec<VPath> {
    paths_marked(v, crate::value::SENSITIVE)
}

/// Where a value carries the given mark.
pub fn paths_marked(v: &Value, mark: crate::value::Marks) -> Vec<VPath> {
    use crate::value::V;
    fn go(v: &Value, mark: crate::value::Marks, at: &mut VPath, out: &mut Vec<VPath>) {
        if v.marks & mark != 0 {
            return out.push(at.clone());
        }
        let mut step = |s: PStep, e: &Value| {
            at.push(s);
            go(e, mark, at, out);
            at.pop();
        };
        match (&v.v, &v.ty) {
            (V::Seq(s), _) => s.iter().enumerate().for_each(|(i, e)| step(PStep::Index(Value::int(i as i64)), e)),
            (V::Map(m), Type::Object(_)) => m.iter().for_each(|(k, e)| step(PStep::Attr(k.clone()), e)),
            (V::Map(m), _) => m.iter().for_each(|(k, e)| step(PStep::Index(Value::str(k)), e)),
            _ => {}
        }
    }
    let mut out = Vec::new();
    go(v, mark, &mut Vec::new(), &mut out);
    out
}

/// Rebuilds a value with `f` applied at a path; missing steps are ignored.
pub fn update_path(v: &Value, path: &[PStep], f: &dyn Fn(&Value) -> Value) -> Value {
    use crate::value::V;
    let Some((s, rest)) = path.split_first() else { return f(v) };
    let mut out = v.clone();
    match (&mut out.v, s) {
        (V::Map(m), s) => {
            let k = match s {
                PStep::Attr(k) => Some(&**k),
                PStep::Index(k) => k.as_str(),
            };
            if let Some(e) = k.and_then(|k| std::sync::Arc::make_mut(m).get_mut(k)) {
                *e = update_path(e, rest, f);
            }
        }
        (V::Seq(q), PStep::Index(k)) => {
            // Set elements are addressed by value, which cannot take marks.
            if matches!(v.ty, Type::Set(_)) {
                return v.clone();
            }
            let i = k.as_num().and_then(Num::to_i64).and_then(|i| usize::try_from(i).ok());
            if let Some(e) = i.and_then(|i| std::sync::Arc::make_mut(q).get_mut(i)) {
                *e = update_path(e, rest, f);
            }
        }
        _ => {}
    }
    out
}

pub fn get_path(v: &Value, path: &[PStep]) -> Option<Value> {
    path.iter().try_fold(v.clone(), |v, s| match s {
        PStep::Attr(n) => v.attr(n),
        PStep::Index(k) => match (k.as_str(), k.as_num().and_then(Num::to_i64)) {
            (Some(k), _) => v.entries()?.get(k).cloned(),
            (_, Some(i)) => v.seq().get(i as usize).cloned(),
            _ => None,
        },
    })
}

// ---- Encryption at rest ----

const KDF_ROUNDS: u32 = 600_000;

fn derive(pass: &str, salt: &[u8], rounds: u32) -> Result<ring::aead::LessSafeKey, String> {
    let rounds = std::num::NonZeroU32::new(rounds).ok_or("invalid key derivation settings")?;
    let mut key = [0u8; 32];
    ring::pbkdf2::derive(ring::pbkdf2::PBKDF2_HMAC_SHA256, rounds, salt, pass.as_bytes(), &mut key);
    let k = ring::aead::UnboundKey::new(&ring::aead::AES_256_GCM, &key).map_err(|_| "invalid encryption key")?;
    Ok(ring::aead::LessSafeKey::new(k))
}

pub fn encrypt(text: &str, pass: &str) -> Result<String, String> {
    let (mut salt, mut nonce) = ([0u8; 16], [0u8; 12]);
    getrandom::getrandom(&mut salt).and_then(|()| getrandom::getrandom(&mut nonce)).map_err(|e| e.to_string())?;
    let mut data = text.as_bytes().to_vec();
    derive(pass, &salt, KDF_ROUNDS)?
        .seal_in_place_append_tag(ring::aead::Nonce::assume_unique_for_key(nonce), ring::aead::Aad::empty(), &mut data)
        .map_err(|_| "encrypting state failed")?;
    let b = |d: &[u8]| Json::str(base64::engine::general_purpose::STANDARD.encode(d));
    Ok(obj(vec![("encrypted_state", obj(vec![
        ("method", Json::str("aes-256-gcm")), ("kdf", Json::str("pbkdf2-sha256")), ("iterations", Json::int(KDF_ROUNDS as i64)),
        ("salt", b(&salt)), ("nonce", b(&nonce)), ("data", b(&data)),
    ]))]).pretty(2) + "\n")
}

pub fn passphrase() -> Option<String> {
    std::env::var("TF_STATE_PASSPHRASE").ok().filter(|p| !p.is_empty())
}

pub fn decode(text: &str) -> Result<State, String> {
    decode_with(text, passphrase().as_deref())
}

fn decode_with(text: &str, pass: Option<&str>) -> Result<State, String> {
    State::parse(&decrypt_with(text, pass)?)
}

/// Decrypts text written by `encrypt`; anything else is returned as it is.
pub fn decrypt(text: &str) -> Result<String, String> {
    decrypt_with(text, passphrase().as_deref())
}

fn decrypt_with(text: &str, pass: Option<&str>) -> Result<String, String> {
    if !text.contains("\"encrypted_state\"") {
        return Ok(text.into());
    }
    let j = Json::parse(text)?;
    let Some(e) = j.get("encrypted_state") else { return Ok(text.into()) };
    let pass = pass.ok_or("The state is encrypted. Set the TF_STATE_PASSPHRASE environment variable to read it.")?;
    let b = |k: &str| base64::engine::general_purpose::STANDARD.decode(e.get(k).and_then(Json::as_str).unwrap_or("")).map_err(|_| "The encrypted state is damaged.".to_string());
    let rounds = e.get("iterations").and_then(Json::as_i64).filter(|i| (100_000..=10_000_000).contains(i)).ok_or("The encrypted state is damaged.")?;
    let nonce = ring::aead::Nonce::try_assume_unique_for_key(&b("nonce")?).map_err(|_| "The encrypted state is damaged.")?;
    let mut data = b("data")?;
    let plain = derive(pass, &b("salt")?, rounds as u32)?.open_in_place(nonce, ring::aead::Aad::empty(), &mut data);
    let plain = plain.map_err(|_| "The state could not be decrypted: the passphrase is wrong or the file was modified.")?;
    String::from_utf8(plain.to_vec()).map_err(|e| e.to_string())
}

pub fn encode(s: &State) -> Result<String, String> {
    match passphrase() {
        Some(p) => encrypt(&s.text(), &p),
        None => Ok(s.text()),
    }
}

// ---- Local storage ----

/// State kept in a local file, locked for as long as this value lives.
pub struct Store {
    pub path: PathBuf,
    pub backup: Option<PathBuf>,
    file: Option<fs::File>,
    lock_info: Option<PathBuf>,
    /// Snapshot as last read or written.
    pub base: State,
    backed_up: bool,
    /// There was no state before, so all writes make up its first version.
    pub fresh: bool,
    /// What was here when the store was opened; serials count from it.
    orig: Option<State>,
    /// A serial already used up by a snapshot no operation has announced.
    ahead: i64,
}

fn sibling(p: &Path, suffix: &str) -> PathBuf {
    let n = p.file_name().unwrap_or_default().to_string_lossy();
    p.with_file_name(format!("{n}{suffix}"))
}

pub fn lock_info_path(p: &Path) -> PathBuf {
    let n = p.file_name().unwrap_or_default().to_string_lossy();
    p.with_file_name(format!(".{n}.lock.info"))
}

pub fn read_file(p: &Path) -> Result<Option<State>, String> {
    let pending = sibling(p, ".pending");
    let read = |p: &Path| match fs::read_to_string(p) {
        Ok(t) => Ok(Some(t).filter(|t| !t.is_empty())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("Error reading {}: {e}", p.display())),
    };
    match read(p)?.map(|t| decode(&t)).transpose() {
        Ok(Some(s)) => Ok(Some(s)),
        r => {
            // An interrupted write leaves its complete copy beside the file.
            match read(&pending).ok().flatten().and_then(|t| decode(&t).ok()) {
                Some(s) => Ok(Some(s)),
                None => r,
            }
        }
    }
}

/// The user as the operating system names accounts: with the domain on
/// Windows.
pub(crate) fn account() -> String {
    let user = ["USERNAME", "USER"].iter().find_map(|k| std::env::var(k).ok()).unwrap_or_default();
    match std::env::var("USERDOMAIN") {
        Ok(domain) if cfg!(windows) => format!("{domain}\\{user}"),
        _ => user,
    }
}

/// The current time with as much of a fraction as the clock gives.
pub(crate) fn precise_now() -> String {
    let whole = crate::funcs::rfc3339(crate::funcs::now());
    let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.subsec_nanos());
    let fraction = format!("{nanos:09}");
    let fraction = fraction.trim_end_matches('0');
    match whole.strip_suffix('Z') {
        Some(head) if !fraction.is_empty() => format!("{head}.{fraction}Z"),
        _ => whole,
    }
}

/// A stored time as a lock report words it.
pub(crate) fn spelled(stamp: &str) -> String {
    match stamp.strip_suffix('Z').and_then(|s| s.split_once('T')) {
        Some((date, time)) => format!("{date} {time} +0000 UTC"),
        None => stamp.to_string(),
    }
}

impl Store {
    pub fn open(path: &Path, backup: Option<PathBuf>, lock: Option<(&str, std::time::Duration)>) -> Result<Store, String> {
        let mut s = Store { path: path.into(), backup, file: None, lock_info: None, base: State::default(), backed_up: false, fresh: false, orig: None, ahead: 0 };
        if let Some((op, wait)) = lock {
            s.lock(op, wait)?;
        }
        s.base = match &mut s.file {
            // Windows locks are per handle, so read through the locked one.
            Some(f) => {
                let mut t = String::new();
                f.read_to_string(&mut t).map_err(|e| format!("Error reading {}: {e}", path.display()))?;
                match decode(&t) {
                    Ok(st) => st,
                    Err(e) => match fs::read_to_string(sibling(path, ".pending")).ok().and_then(|t| decode(&t).ok()) {
                        Some(st) => st,
                        None if t.is_empty() => State::default(),
                        None => return Err(e),
                    },
                }
            }
            None => read_file(path)?.unwrap_or_default(),
        };
        s.fresh = s.base.absent();
        s.orig = Some(s.base.clone());
        Ok(s)
    }

    fn lock(&mut self, op: &str, wait: std::time::Duration) -> Result<(), String> {
        if let Some(d) = self.path.parent().filter(|d| !d.as_os_str().is_empty()) {
            fs::create_dir_all(d).map_err(|e| e.to_string())?;
        }
        let f = fs::OpenOptions::new().read(true).write(true).create(true).truncate(false).open(&self.path).map_err(|e| format!("Error opening {}: {e}", self.path.display()))?;
        let info = lock_info_path(&self.path);
        let start = std::time::Instant::now();
        while let Err(e) = f.try_lock() {
            if start.elapsed() >= wait {
                let who = fs::read_to_string(&info).ok().and_then(|t| Json::parse(&t).ok()).map_or(String::new(), |j| {
                    let g = |k: &str| j.get(k).and_then(Json::as_str).unwrap_or("").to_string();
                    format!("\nLock Info:\n  ID:        {}\n  Path:      {}\n  Operation: {}\n  Who:       {}\n  Version:   {}\n  Created:   {}\n  Info:      {}\n", g("ID"), g("Path"), g("Operation"), g("Who"), g("Version"), spelled(&g("Created")), g("Info"))
                });
                let why = if matches!(e, fs::TryLockError::WouldBlock) { "resource temporarily unavailable".to_string() } else { e.to_string() };
                return Err(format!("{why}{who}"));
            }
            std::thread::sleep(std::time::Duration::from_millis(200));
        }
        let env = |k: &[&str]| k.iter().find_map(|k| std::env::var(k).ok()).unwrap_or_default();
        let j = obj(vec![
            ("ID", Json::str(crate::funcs::uuid4()?)), ("Operation", Json::str(op)), ("Info", Json::str("")),
            ("Who", Json::str(format!("{}@{}", account(), env(&["COMPUTERNAME", "HOSTNAME"])))),
            ("Version", Json::str(VERSION)), ("Created", Json::str(precise_now())),
            ("Path", Json::str(self.path.display().to_string())),
        ]);
        let _ = fs::write(&info, j.compact());
        self.lock_info = Some(info);
        self.file = Some(f);
        Ok(())
    }

    /// Persists a snapshot that one operation produced.
    pub fn write(&mut self, s: &State) -> Result<(), String> {
        self.publish(s, 1)
    }

    /// Persists a snapshot that stands for `count` finished operations. Like
    /// Terraform, each of them raises the serial once the content differs from
    /// what was first read.
    pub fn publish(&mut self, s: &State, count: i64) -> Result<(), String> {
        let written = !self.base.lineage.is_empty();
        let unchanged = self.orig.as_ref().is_some_and(|o| !o.lineage.is_empty() && s.same_content(o) && s.same_content(&self.base));
        let nothing = !written && count == 0 && s.resources.is_empty() && s.outputs.is_empty();
        if nothing || (written && (unchanged || (count == 0 && s.same_content(&self.base)))) {
            return Ok(());
        }
        let io = |e: std::io::Error| format!("Error saving state: {e}");
        // The backup holds what was in the file, which `base` may no longer match.
        if !self.backed_up {
            if let (Some(b), Some(o)) = (&self.backup, self.orig.as_ref().filter(|o| !o.absent())) {
                crate::registry::write_atomic(b, encode(o)?.as_bytes()).map_err(io)?;
            }
        }
        self.backed_up = true;
        let mut s = s.clone();
        s.lineage = if self.base.lineage.is_empty() { crate::funcs::uuid4()? } else { self.base.lineage.clone() };
        let mut add = count;
        if count == 0 {
            // A new snapshot must not reuse a serial, even before it is counted.
            if self.orig.as_ref().is_none_or(|o| o.serial == self.base.serial) {
                (add, self.ahead) = (1, 1);
            }
        } else {
            add -= std::mem::take(&mut self.ahead);
        }
        s.serial = self.base.serial + add;
        let text = encode(&s)?;
        match &mut self.file {
            // The locked file cannot be replaced, so keep a complete copy
            // around until the in-place write has reached the disk.
            Some(f) => {
                let pending = sibling(&self.path, ".pending");
                crate::registry::write_atomic(&pending, text.as_bytes()).map_err(io)?;
                f.seek(SeekFrom::Start(0)).map_err(io)?;
                f.write_all(text.as_bytes()).map_err(io)?;
                f.set_len(text.len() as u64).map_err(io)?;
                f.sync_all().map_err(io)?;
                let _ = fs::remove_file(pending);
            }
            None => crate::registry::write_atomic(&self.path, text.as_bytes()).map_err(io)?,
        }
        // A state that began empty is read back once after its first write, so
        // nothing that leaves that one object unchanged counts again.
        if count == 1 && self.orig.as_ref().is_some_and(|o| o.absent()) && s.resources.len() <= 1 {
            self.orig = Some(s.clone());
        }
        self.base = s;
        Ok(())
    }
}

impl Drop for Store {
    fn drop(&mut self) {
        if let Some(f) = self.file.take() {
            let empty = f.metadata().is_ok_and(|m| m.len() == 0);
            if let Some(i) = &self.lock_info {
                let _ = fs::remove_file(i);
            }
            drop(f);
            // Locking had to create the file; leave no trace if unused.
            if empty {
                let _ = fs::remove_file(&self.path);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn addresses_parse_and_match() {
        let t = |s: &str| Target::parse(s).unwrap();
        let a = t(r#"module.a["x.y"].module.b.data.t.n[3]"#).instance().unwrap();
        assert_eq!(a.to_string(), r#"module.a["x.y"].module.b.data.t.n[3]"#);
        assert_eq!(a.config_str(), "module.a.module.b.data.t.n");
        assert!(t("module.a").covers(&a) && t(r#"module.a["x.y"]"#).covers(&a) && !t(r#"module.a["z"]"#).covers(&a));
        assert!(!t("data.t.n").covers(&a));
        assert!(t("t.n").covers(&t("t.n[0]").instance().unwrap()) && !t("t.n[1]").covers(&t("t.n[0]").instance().unwrap()));
        for bad in ["", "a", "a.b.c", "module.x[", "a.b[-1]", "a.b[\"x]", "data.a"] {
            assert!(Target::parse(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn encrypted_state_needs_the_right_passphrase() {
        let mut s = State { lineage: "l".into(), serial: 3, ..State::default() };
        s.outputs.insert("a".into(), Value::str("topsecret"));
        let t = encrypt(&s.text(), "pw").unwrap();
        assert!(!t.contains("topsecret"));
        assert_eq!(decode_with(&t, Some("pw")).unwrap().text(), s.text());
        assert!(decode_with(&t, Some("no")).is_err() && decode_with(&t, None).is_err());
    }

    #[test]
    fn interrupted_write_is_recovered() {
        let d = std::env::temp_dir().join(format!("tfrs-st-{}", std::process::id()));
        fs::create_dir_all(&d).unwrap();
        let p = d.join("terraform.tfstate");
        let mut st = State::default();
        st.outputs.insert("a".into(), Value::int(1));
        {
            let mut s = Store::open(&p, None, Some(("t", std::time::Duration::ZERO))).unwrap();
            assert!(Store::open(&p, None, Some(("t", std::time::Duration::ZERO))).is_err());
            s.write(&st).unwrap();
        }
        let good = fs::read_to_string(&p).unwrap();
        fs::write(sibling(&p, ".pending"), &good).unwrap();
        fs::write(&p, &good[..good.len() / 2]).unwrap();
        assert_eq!(read_file(&p).unwrap().unwrap().text(), good);
        fs::remove_dir_all(d).unwrap();
    }
}
