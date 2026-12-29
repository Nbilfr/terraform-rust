//! Typed access to providers, whether plugins or built in.

use crate::config::VERSION_FULL as VERSION;
use crate::diag::{Diag, Diags};
use crate::imports::By;
use crate::json::Json;
use crate::plugin::Plugin;
use crate::registry::ProviderAddr;
use crate::render::{PStep, Path as VPath};
use crate::schema::{Attr, Block, NestedBlock, Nesting};
use crate::state::get_path;
use crate::value::{Str, Type, Value};
use crate::wire::{dynamic_value, field, Fields, Msg};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;
use std::sync::{Arc, Mutex};

/// A provider problem, located by a path into the configuration.
pub struct PDiag {
    pub diag: Diag,
    pub path: VPath,
}

pub type Kind = (bool, Str);

enum Backend {
    Plugin(Box<Plugin>),
    Builtin,
    Unknown(Arc<Provider>),
    /// Another provider whose answers are made up; it only knows schemas.
    Mocked(Arc<Provider>, Arc<crate::mock::Mock>),
}

pub struct Provider {
    pub addr: ProviderAddr,
    backend: Backend,
    pub config: Block,
    /// Schema of the settings modules may send along with requests.
    pub meta: Option<Block>,
    schemas: Mutex<HashMap<Kind, Option<Arc<Block>>>>,
    /// Schemas from the less common sections of the response.
    sections: Mutex<HashMap<(u32, Str), Option<Arc<Block>>>>,
    pub(crate) functions: Mutex<Option<BTreeMap<String, Vec<u8>>>>,
    identities: Mutex<Option<BTreeMap<String, Arc<Shape>>>>,
    pub plan_destroy: bool,
    /// Can turn an object into configuration itself.
    generates: bool,
    /// Can take over objects of other resource types.
    pub moves: bool,
}

/// The identity of a resource type.
pub struct Shape {
    pub version: i64,
    pub ty: Type,
    /// The same, for use in configuration, where some parts may be left out.
    pub config: Type,
}

#[derive(Default)]
pub struct Planned {
    pub state: Option<Value>,
    pub identity: Option<Value>,
    pub replace: Vec<VPath>,
    pub private: Vec<u8>,
    pub legacy: bool,
    pub diags: Vec<PDiag>,
}

/// Client capabilities: write-only attributes are understood.
fn meta_into(m: Msg, at: u32, meta: &[u8]) -> Msg {
    if meta.is_empty() { m } else { m.msg(at, meta) }
}

fn caps() -> Vec<u8> {
    Msg::new().int(2, 1).0
}

fn path(msg: &[u8]) -> VPath {
    Fields(msg).filter(|(n, _)| *n == 1).filter_map(|(_, s)| Fields(s.bytes()).next()).map(|(n, f)| match n {
        1 => PStep::Attr(f.str().into()),
        2 => PStep::Index(Value::str(f.str())),
        _ => PStep::Index(Value::int(f.int())),
    }).collect()
}

pub fn diags(msg: &[u8], at: u32) -> Vec<PDiag> {
    Fields(msg).filter(|(n, _)| *n == at).map(|(_, d)| {
        let d = d.bytes();
        let s = |n| field(d, n).map_or(String::new(), |f| f.str().to_string());
        let error = field(d, 1).map_or(0, |f| f.int()) != 2;
        PDiag { diag: Diag { error, ..Diag::error(s(2), s(3)) }, path: field(d, 4).map_or(Vec::new(), |f| path(f.bytes())) }
    }).collect()
}

/// Whether the call itself failed, rather than the provider reporting it.
pub fn lost(d: &Diag) -> bool {
    d.error && matches!(&*d.summary, "Plugin did not respond" | "Request cancelled" | "Plugin error")
}

pub fn failed(m: String) -> Vec<PDiag> {
    let what = if m.starts_with(crate::plugin::SILENT) {
        "Plugin did not respond"
    } else if m.ends_with(crate::plugin::CANCELLED) {
        "Request cancelled"
    } else {
        "Plugin error"
    };
    vec![PDiag { diag: Diag::error(what, m), path: Vec::new() }]
}

pub fn errors(d: &[PDiag]) -> bool {
    d.iter().any(|d| d.diag.error)
}

impl Provider {
    pub fn start(addr: &ProviderAddr, exe: Option<&Path>, need: &BTreeSet<Kind>) -> Result<Provider, Diags> {
        if addr.is_builtin() && addr.name == "terraform" {
            return Ok(Provider { addr: addr.clone(), backend: Backend::Builtin, config: Block::default(), meta: None, schemas: Mutex::default(), sections: Mutex::default(), functions: Mutex::default(), identities: Mutex::default(), generates: false, moves: true, plan_destroy: true });
        }
        let fail = |m: String| Diag::error("Failed to load plugin schemas", format!("Error while loading schemas for plugin components: Failed to obtain provider schema: Could not load the schema for provider {addr}: {m}."));
        let p = match (crate::cliconf::get().running.get(addr), exe) {
            (Some((place, version)), _) => Plugin::attach(place, *version),
            (None, Some(exe)) => Plugin::launch(exe),
            (None, None) => return Err(fail("the provider is not installed".into()).into()),
        };
        let p = p.map_err(|m| fail(format!("failed to instantiate provider {} to obtain schema: {m}", crate::value::go_quote(&addr.to_string()))))?;
        let mut out = Provider { addr: addr.clone(), backend: Backend::Plugin(Box::new(p)), config: Block::default(), meta: None, schemas: Mutex::default(), sections: Mutex::default(), functions: Mutex::default(), identities: Mutex::default(), generates: false, moves: false, plan_destroy: false };
        let resp = out.fetch_schema().map_err(|m| Diags::from(fail(m)))?;
        let d = diags(&resp, 4);
        if errors(&d) {
            return Err(d.into_iter().map(|d| d.diag).collect());
        }
        if let Some(f) = field(&resp, 5) {
            out.meta = Some(Block::decode_schema(f.bytes()).map_err(|m| Diags::from(fail(m)))?).filter(|b| !b.attrs.is_empty() || !b.blocks.is_empty());
        }
        if let Some(f) = field(&resp, 1) {
            out.config = Block::decode_schema(f.bytes()).map_err(|m| Diags::from(fail(m)))?;
        }
        let can = |n: u32| field(&resp, 6).and_then(|c| field(c.bytes(), n)).is_some_and(|f| f.int() != 0);
        (out.plan_destroy, out.generates, out.moves) = (can(1), can(4), can(3));
        out.learn(&resp, need).map_err(|m| Diags::from(fail(m)))?;
        Ok(out)
    }

    /// A stand-in that validates like `real` but never changes anything.
    pub fn mocked(real: Arc<Provider>, mock: Arc<crate::mock::Mock>) -> Provider {
        Provider { addr: real.addr.clone(), config: real.config.clone(), meta: None, schemas: Mutex::default(), sections: Mutex::default(), functions: Mutex::default(), identities: Mutex::default(), generates: false, moves: real.moves, plan_destroy: false, backend: Backend::Mocked(real, mock) }
    }

    /// Stands for a provider whose configuration is not known yet: nothing
    /// is asked of it, so whatever it would decide stays undecided.
    pub fn unknown(real: Arc<Provider>) -> Provider {
        Provider { addr: real.addr.clone(), config: real.config.clone(), meta: None, schemas: Mutex::default(), sections: Mutex::default(), functions: Mutex::default(), identities: Mutex::default(), generates: false, moves: real.moves, plan_destroy: false, backend: Backend::Unknown(real) }
    }

    pub fn is_unknown(&self) -> bool {
        matches!(self.backend, Backend::Unknown(_))
    }

    fn real(&self) -> Option<&Arc<Provider>> {
        match &self.backend {
            Backend::Mocked(p, _) | Backend::Unknown(p) => Some(p),
            _ => None,
        }
    }

    /// What a mock has to say about a type, if this is one.
    pub fn mock(&self, kind: crate::mock::Kind, ty: &str) -> Option<Option<&crate::mock::Fill>> {
        match &self.backend {
            Backend::Mocked(_, m) => Some(m.items.get(&(kind, ty.into()))),
            _ => None,
        }
    }

    /// The undecoded schemas and, where offered, resource identity schemas.
    pub fn export(addr: &ProviderAddr, exe: &Path) -> Result<(Vec<u8>, Option<Vec<u8>>), String> {
        let p = Plugin::launch(exe)?;
        let out = Provider { addr: addr.clone(), backend: Backend::Plugin(Box::new(p)), config: Block::default(), meta: None, schemas: Mutex::default(), sections: Mutex::default(), functions: Mutex::default(), identities: Mutex::default(), generates: false, moves: false, plan_destroy: false };
        let schema = out.fetch_schema()?;
        if let Some(d) = diags(&schema, 4).into_iter().find(|d| d.diag.error) {
            return Err(format!("{}: {}", d.diag.summary, d.diag.detail));
        }
        // Providers built before identities existed do not know this method.
        Ok((schema, out.call("GetResourceIdentitySchemas", &[]).ok()))
    }

    /// The whole schema response, for the parts only some callers read.
    #[cfg(feature = "experiments")]
    pub fn schema_response(&self) -> Result<Vec<u8>, String> {
        self.fetch_schema()
    }

    /// The schema of the provider's own configuration.
    #[cfg(feature = "experiments")]
    pub fn config_schema(&self) -> &Block {
        &self.config
    }

    fn fetch_schema(&self) -> Result<Vec<u8>, String> {
        self.call("GetProviderSchema", &[])
    }

    /// Decodes only the listed types; a full provider schema can take
    /// hundreds of megabytes once expanded.
    fn learn(&self, resp: &[u8], need: &BTreeSet<Kind>) -> Result<(), String> {
        let mut found: HashMap<Kind, Option<Arc<Block>>> = need.iter().map(|k| (k.clone(), None)).collect();
        for (n, e) in Fields(resp).filter(|(n, _)| matches!(n, 2 | 3)) {
            let name = field(e.bytes(), 1).map_or("", |f| f.str());
            if let Some(slot) = found.get_mut(&(n == 3, Str::from(name))) {
                *slot = Some(Arc::new(Block::decode_schema(field(e.bytes(), 2).map_or(&[], |f| f.bytes()))?));
            }
        }
        self.schemas.lock().unwrap_or_else(|e| e.into_inner()).extend(found);
        Ok(())
    }

    pub fn schema(&self, kind: &Kind) -> Option<Arc<Block>> {
        if let Some(p) = self.real() {
            return p.schema(kind);
        }
        if matches!(self.backend, Backend::Builtin) {
            return match (kind.0, &*kind.1) {
                (false, "terraform_data") => Some(Arc::new(data_schema())),
                (true, "terraform_remote_state") => Some(Arc::new(remote_schema())),
                _ => None,
            };
        }
        if let Some(s) = self.schemas.lock().unwrap_or_else(|e| e.into_inner()).get(kind) {
            return s.clone();
        }
        let resp = self.fetch_schema().ok()?;
        self.learn(&resp, &BTreeSet::from([kind.clone()])).ok()?;
        self.schemas.lock().ok()?.get(kind).cloned().flatten()
    }

    /// Names of all resource types or data sources.
    pub fn types(&self, data: bool) -> Vec<String> {
        if let Some(p) = self.real() {
            return p.types(data);
        }
        if matches!(self.backend, Backend::Builtin) {
            return vec![if data { "terraform_remote_state" } else { "terraform_data" }.into()];
        }
        let r = self.fetch_schema().unwrap_or_default();
        Fields(&r).filter(|(n, _)| *n == if data { 3 } else { 2 }).filter_map(|(_, e)| Some(field(e.bytes(), 1)?.str().to_string())).collect()
    }

    /// A schema by its field number in the schema response.
    pub fn section(&self, n: u32, name: &Str) -> Option<Arc<Block>> {
        if let Some(p) = self.real() {
            return p.section(n, name);
        }
        let mut all = self.sections.lock().unwrap_or_else(|e| e.into_inner());
        all.entry((n, name.clone())).or_insert_with(|| {
            let r = self.fetch_schema().ok()?;
            let e = Fields(&r).find(|(i, e)| *i == n && field(e.bytes(), 1).is_some_and(|f| f.str() == &**name))?.1;
            let s = field(e.bytes(), 2)?.bytes();
            // Action schemas are wrapped in one more message.
            let s = if n == 11 { field(s, 1)?.bytes() } else { s };
            Some(Arc::new(Block::decode_schema(s).ok()?))
        }).clone()
    }

    /// The identity schema of a resource type. It is only asked for once an
    /// identity turns up, since most objects have none.
    pub fn identity(&self, ty: &str) -> Option<Arc<Shape>> {
        if let Some(p) = self.real() {
            return p.identity(ty);
        }
        let mut all = self.identities.lock().unwrap_or_else(|e| e.into_inner());
        all.get_or_insert_with(|| {
            // Older providers do not know this method.
            let r = self.call("GetResourceIdentitySchemas", &[]).unwrap_or_default();
            Fields(&r).filter(|(n, _)| *n == 1).filter_map(|(_, e)| {
                let s = field(e.bytes(), 2)?;
                let (mut attrs, mut optional) = (BTreeMap::new(), BTreeSet::new());
                for (_, a) in Fields(s.bytes()).filter(|(n, _)| *n == 2) {
                    let name = Str::from(field(a.bytes(), 1)?.str());
                    attrs.insert(name.clone(), Type::from_json(&Json::parse(field(a.bytes(), 2)?.str()).ok()?).ok()?);
                    if field(a.bytes(), 3).is_none_or(|f| f.int() == 0) {
                        optional.insert(name);
                    }
                }
                let shape = Shape { version: field(s.bytes(), 1).map_or(0, |f| f.int()), ty: Type::object(attrs.clone()), config: Type::object_with(attrs, optional) };
                Some((field(e.bytes(), 1)?.str().to_string(), Arc::new(shape)))
            }).collect()
        }).get(ty).cloned()
    }

    /// Decodes an identity a provider sent along.
    pub fn read_id(&self, ty: &str, f: Option<crate::wire::Field>) -> Option<Value> {
        let data = field(f?.bytes(), 1)?;
        dynamic_value(data.bytes(), &self.identity(ty)?.ty).ok().filter(|v| !v.is_null())
    }

    /// Sends an identity along, if there is one.
    fn with_id(&self, m: Msg, at: u32, ty: &str, id: Option<&Value>) -> Msg {
        match id.and_then(|v| Some((v, self.identity(ty)?))) {
            Some((v, s)) => m.msg(at, &Msg::new().value(1, v, &s.ty).0),
            None => m,
        }
    }

    /// An identity from the state, brought up to date.
    pub fn stored_id(&self, ty: &str, id: Option<&(i64, Json)>) -> Result<Option<Value>, Vec<PDiag>> {
        let Some((version, j)) = id else { return Ok(None) };
        let Some(s) = self.identity(ty) else { return Ok(None) };
        if *version >= s.version {
            return Value::from_json(j, &s.ty).map(Some).map_err(failed);
        }
        let r = self.call("UpgradeResourceIdentity", &Msg::new().str(1, ty).int(2, *version).msg(3, &Msg::new().bytes(1, j.compact().as_bytes()).0).0).map_err(failed)?;
        let d = diags(&r, 2);
        if errors(&d) { Err(d) } else { Ok(self.read_id(ty, field(&r, 1))) }
    }

    /// An identity as the state keeps it.
    pub fn keep_id(&self, ty: &str, id: Option<&Value>) -> Option<(i64, Json)> {
        let v = id.filter(|v| v.wholly_known())?;
        let s = self.identity(ty)?;
        Some((s.version, v.to_json(&s.ty)))
    }

    /// The arguments that would have made an object.
    pub fn configure_from(&self, ty: &str, s: &Block, v: &Value) -> Result<Value, Vec<PDiag>> {
        if !self.generates {
            return Ok(crate::genconfig::arguments(s, v));
        }
        let r = self.call("GenerateResourceConfig", &Msg::new().str(1, ty).value(2, v, &s.ty()).0).map_err(failed)?;
        let d = diags(&r, 2);
        if errors(&d) {
            return Err(d);
        }
        dynamic_value(field(&r, 1).map_or(&[], |f| f.bytes()), &s.ty()).map_err(failed)
    }

    /// The undecoded signature of a function.
    pub fn signature(&self, name: &str) -> Result<Option<Vec<u8>>, String> {
        if let Some(p) = self.real() {
            return p.signature(name);
        }
        let mut all = self.functions.lock().unwrap_or_else(|e| e.into_inner());
        if all.is_none() {
            let r = self.fetch_schema()?;
            *all = Some(Fields(&r).filter(|(n, _)| *n == 7).filter_map(|(_, e)| Some((field(e.bytes(), 1)?.str().to_string(), field(e.bytes(), 2)?.bytes().to_vec()))).collect());
        }
        Ok(all.as_ref().and_then(|a| a.get(name)).cloned())
    }

    /// Calls a method by its version 6 name.
    pub fn call(&self, method: &str, msg: &[u8]) -> Result<Vec<u8>, String> {
        if let Backend::Unknown(p) = &self.backend {
            return p.call(method, msg);
        }
        let Backend::Plugin(p) = &self.backend else { return Err("not a plugin".into()) };
        let name = match (p.protocol, method) {
            (5, "GetProviderSchema") => "GetSchema",
            (5, "ValidateResourceConfig") => "ValidateResourceTypeConfig",
            (5, "ValidateDataResourceConfig") => "ValidateDataSourceConfig",
            (5, "ConfigureProvider") => "Configure",
            (_, m) => m,
        };
        p.call(name, msg)
    }

    /// Calls a method that takes a series of messages.
    #[cfg(feature = "experiments")]
    pub fn upload(&self, method: &str, msgs: &[Vec<u8>]) -> Result<Vec<u8>, String> {
        let Backend::Plugin(p) = &self.backend else { return Err("not a plugin".into()) };
        p.upload(method, msgs)
    }

    /// Calls a method that answers with a series of messages.
    pub fn stream(&self, method: &str, msg: &[u8], f: &mut dyn FnMut(&[u8]) -> bool) -> Result<(), String> {
        let Backend::Plugin(p) = &self.backend else { return Err("not a plugin".into()) };
        p.stream(method, msg, f)
    }

    /// Whether a test stands in for this provider.
    pub fn is_mocked(&self) -> bool {
        matches!(self.backend, Backend::Mocked(..))
    }

    pub fn check(&self, method: &str, msg: Msg, at: u32) -> Vec<PDiag> {
        match self.call(method, &msg.0) {
            Ok(r) => diags(&r, at),
            Err(m) => failed(m),
        }
    }

    pub fn stop(&self) {
        if let Some(p) = self.real() {
            return p.stop();
        }
        if let Backend::Plugin(p) = &self.backend {
            let _ = p.call(if p.protocol == 5 { "Stop" } else { "StopProvider" }, &[]);
        }
    }

    /// Validates and, once every value is settled, configures the provider.
    pub fn validate_config(&self, config: Value) -> Result<Value, Vec<PDiag>> {
        let p = match &self.backend {
            Backend::Plugin(p) => p,
            Backend::Mocked(p, _) | Backend::Unknown(p) => return p.validate_config(config),
            Backend::Builtin => return Ok(config),
        };
        let ty = self.config.ty();
        if p.protocol == 5 {
            // The older protocol lets the provider amend its configuration.
            let r = self.call("PrepareProviderConfig", &Msg::new().value(1, &config, &ty).0).map_err(failed)?;
            let d = diags(&r, 2);
            if errors(&d) {
                return Err(d);
            }
            return match field(&r, 1) {
                Some(f) => dynamic_value(f.bytes(), &ty).map_err(failed).map(|v| if v.is_null() { config } else { v }),
                None => Ok(config),
            };
        }
        let d = self.check("ValidateProviderConfig", Msg::new().value(1, &config, &ty), 2);
        if errors(&d) { Err(d) } else { Ok(config) }
    }

    pub fn configure(&self, config: &Value) -> Vec<PDiag> {
        if self.is_unknown() {
            return Vec::new();
        }
        if !matches!(self.backend, Backend::Plugin(_)) {
            return Vec::new();
        }
        self.check("ConfigureProvider", Msg::new().str(1, VERSION).value(2, config, &self.config.ty()).msg(3, &caps()), 1)
    }

    pub fn validate_resource(&self, k: &Kind, s: &Block, config: &Value) -> Vec<PDiag> {
        if let Some(p) = self.real() {
            return p.validate_resource(k, s, config);
        }
        if matches!(self.backend, Backend::Builtin) {
            return ["id", "output"].iter().filter(|a| !k.0 && config.attr(a).is_some_and(|v| !v.is_null()))
                .map(|a| PDiag { diag: Diag::error(format!("\"{a}\" attribute is read-only"), ""), path: Vec::new() }).collect();
        }
        let m = Msg::new().str(1, &k.1).value(2, config, &s.ty());
        if k.0 { self.check("ValidateDataResourceConfig", m, 1) } else { self.check("ValidateResourceConfig", m.msg(3, &caps()), 1) }
    }

    pub fn upgrade(&self, ty: &str, s: &Block, version: i64, attrs: Option<&Json>, flat: Option<&Json>) -> Result<Value, Vec<PDiag>> {
        if let Some(p) = self.real() {
            return p.upgrade(ty, s, version, attrs, flat);
        }
        if matches!(self.backend, Backend::Builtin) {
            return Value::from_json(attrs.unwrap_or(&Json::Null), &s.ty()).map_err(failed);
        }
        let mut raw = Msg::new();
        match (attrs, flat) {
            (Some(a), _) => raw = raw.bytes(1, a.compact().as_bytes()),
            (_, Some(f)) => {
                for (k, v) in f.as_obj() {
                    raw = raw.msg(2, &Msg::new().str(1, k).str(2, v.as_str().unwrap_or("")).0);
                }
            }
            _ => {}
        }
        let r = self.call("UpgradeResourceState", &Msg::new().str(1, ty).int(2, version).msg(3, &raw.0).0).map_err(failed)?;
        let d = diags(&r, 2);
        if errors(&d) {
            return Err(d);
        }
        dynamic_value(field(&r, 1).map_or(&[], |f| f.bytes()), &s.ty()).map_err(failed)
    }

    /// Turns an object of another resource type into one of this provider's.
    pub fn take_over(&self, from: &str, old: &str, o: &crate::state::Obj, new: &str, s: &Block) -> Planned {
        let bad = |s: &str, d: &str| Planned { diags: vec![PDiag { diag: Diag::error(s, d), path: Vec::new() }], ..Planned::default() };
        let attrs = o.attrs.as_ref().unwrap_or(&Json::Null);
        if let Some(p) = self.real() {
            return p.take_over(from, old, o, new, s);
        }
        if matches!(self.backend, Backend::Builtin) {
            if !from.ends_with("hashicorp/null") {
                return bad("Unsupported source provider for move operation", "Only moving from the official hashicorp/null provider to terraform_data is supported.");
            }
            if old != "null_resource" {
                return bad("Unsupported source resource type for move operation", "Only moving from the null_resource managed resource to terraform_data is supported.");
            }
            let get = |n: &str| attrs.get(n).cloned().unwrap_or(Json::Null);
            let triggers = match get("triggers") {
                Json::Null => Json::Null,
                // The attribute can be of any type, so it is stored with one.
                t => Json::Obj(vec![
                    ("value".into(), t.clone()),
                    ("type".into(), Json::Arr(vec![Json::Str("object".into()), Json::Obj(t.as_obj().iter().map(|(k, _)| (k.clone(), Json::Str("string".into()))).collect())])),
                ]),
            };
            let new = Json::Obj(vec![("id".into(), get("id")), ("input".into(), Json::Null), ("output".into(), Json::Null), ("triggers_replace".into(), triggers)]);
            return match Value::from_json(&new, &s.ty()) {
                Ok(v) => Planned { state: Some(v), ..Planned::default() },
                Err(e) => Planned { diags: failed(e), ..Planned::default() },
            };
        }
        let raw = |j: &Json| Msg::new().bytes(1, j.compact().as_bytes()).0;
        let mut m = Msg::new().str(1, from).str(2, old).int(3, o.schema_version).msg(4, &raw(attrs)).str(5, new).bytes(6, &o.private);
        if let Some((version, id)) = &o.identity {
            m = m.msg(7, &raw(id)).int(8, *version);
        }
        let run = || -> Result<Planned, String> {
            let r = self.call("MoveResourceState", &m.0)?;
            let d = diags(&r, 2);
            let v = if errors(&d) { None } else { field(&r, 1).map(|f| dynamic_value(f.bytes(), &s.ty())).transpose()? };
            Ok(Planned { state: v, identity: self.read_id(new, field(&r, 4)), private: field(&r, 3).map_or(Vec::new(), |f| f.bytes().to_vec()), diags: d, ..Planned::default() })
        };
        run().unwrap_or_else(|m| Planned { diags: failed(m), ..Planned::default() })
    }

    /// Refreshes an object. A null result means it no longer exists.
    pub fn read(&self, ty: &str, s: &Block, state: &Value, private: &[u8], meta: &[u8], id: Option<&Value>) -> Planned {
        if self.is_unknown() {
            return Planned { state: Some(state.clone()), private: private.to_vec(), ..Planned::default() };
        }
        if !matches!(self.backend, Backend::Plugin(_)) {
            return Planned { state: Some(state.clone()), private: private.to_vec(), ..Planned::default() };
        }
        let t = s.ty();
        let m = meta_into(Msg::new().str(1, ty).value(2, state, &t).bytes(3, private), 4, meta).msg(5, &caps());
        let run = || -> Result<Planned, String> {
            let r = self.call("ReadResource", &self.with_id(m, 6, ty, id).0)?;
            let d = diags(&r, 2);
            let v = if errors(&d) { None } else { Some(dynamic_value(field(&r, 1).map_or(&[], |f| f.bytes()), &t)?) };
            Ok(Planned { state: v, identity: self.read_id(ty, field(&r, 5)), private: field(&r, 3).map_or(Vec::new(), |f| f.bytes().to_vec()), diags: d, ..Planned::default() })
        };
        run().unwrap_or_else(|m| Planned { diags: failed(m), ..Planned::default() })
    }

    #[allow(clippy::too_many_arguments)]
    pub fn plan(&self, ty: &str, s: &Block, prior: &Value, proposed: &Value, config: &Value, private: &[u8], meta: &[u8], id: Option<&Value>) -> Planned {
        if self.is_unknown() {
            return Planned { state: Some(if prior.is_null() { crate::schema::planned_data(s, proposed) } else { proposed.clone() }), private: private.to_vec(), ..Planned::default() };
        }
        if let Some(f) = self.mock(crate::mock::Kind::Resource, ty) {
            if !prior.is_null() {
                return Planned { state: Some(proposed.clone()), private: b"update".to_vec(), ..Planned::default() };
            }
            let (state, diags) = crate::mock::planned(proposed, s, f);
            return Planned { state, diags, private: b"create".to_vec(), ..Planned::default() };
        }
        if matches!(self.backend, Backend::Builtin) {
            return plan_data(prior, proposed);
        }
        let t = s.ty();
        let m = Msg::new().str(1, ty).value(2, prior, &t).value(3, proposed, &t).value(4, config, &t).bytes(5, private);
        let m = self.with_id(meta_into(m, 6, meta).msg(7, &caps()), 8, ty, id);
        let run = || -> Result<Planned, String> {
            let r = self.call("PlanResourceChange", &m.0)?;
            let mut p = Planned { diags: diags(&r, 4), identity: self.read_id(ty, field(&r, 7)), ..Planned::default() };
            p.replace = Fields(&r).filter(|(n, _)| *n == 2).map(|(_, f)| path(f.bytes())).collect();
            p.private = field(&r, 3).map_or(Vec::new(), |f| f.bytes().to_vec());
            p.legacy = field(&r, 5).is_some_and(|f| f.int() != 0);
            if !errors(&p.diags) {
                p.state = Some(dynamic_value(field(&r, 1).map_or(&[], |f| f.bytes()), &t)?);
            }
            Ok(p)
        };
        run().unwrap_or_else(|m| Planned { diags: failed(m), ..Planned::default() })
    }

    /// Applies a change. A returned value is what now exists, even if there
    /// were errors along the way.
    #[allow(clippy::too_many_arguments)]
    pub fn apply(&self, ty: &str, s: &Block, prior: &Value, planned: &Value, config: &Value, private: &[u8], meta: &[u8], id: Option<&Value>) -> Planned {
        if let Some(f) = self.mock(crate::mock::Kind::Resource, ty) {
            if private != b"create" || planned.is_null() {
                return Planned { state: Some(planned.clone()), ..Planned::default() };
            }
            let (state, diags) = crate::mock::applied(planned, s, f);
            return Planned { state, diags, ..Planned::default() };
        }
        if matches!(self.backend, Backend::Builtin) {
            return apply_data(planned, config);
        }
        let t = s.ty();
        let m = Msg::new().str(1, ty).value(2, prior, &t).value(3, planned, &t).value(4, config, &t).bytes(5, private);
        let m = self.with_id(meta_into(m, 6, meta), 7, ty, id);
        let run = || -> Result<Planned, String> {
            let r = self.call("ApplyResourceChange", &m.0)?;
            Ok(Planned {
                state: field(&r, 1).map(|f| dynamic_value(f.bytes(), &t)).transpose()?,
                private: field(&r, 2).map_or(Vec::new(), |f| f.bytes().to_vec()),
                diags: diags(&r, 3),
                legacy: field(&r, 4).is_some_and(|f| f.int() != 0),
                identity: self.read_id(ty, field(&r, 5)),
                replace: Vec::new(),
            })
        };
        run().unwrap_or_else(|m| Planned { diags: failed(m), ..Planned::default() })
    }

    pub fn read_data(&self, ty: &str, s: &Block, config: &Value, base: &Path, meta: &[u8]) -> (Option<Value>, Vec<PDiag>) {
        if self.is_unknown() {
            return (Some(crate::schema::planned_data(s, config)), Vec::new());
        }
        if let Some(f) = self.mock(crate::mock::Kind::Data, ty) {
            return crate::mock::read(config, s, f);
        }
        if matches!(self.backend, Backend::Builtin) {
            return match remote_state(config, base) {
                Ok(v) => (Some(v), Vec::new()),
                Err(m) => {
                    // A file that cannot be read is told as such.
                    let d = match m.strip_prefix("Error reading ").and_then(|r| r.split_once(": ")) {
                        Some((file, why)) => Diag::error("Failed to read state file", format!("The state file could not be read: read {file}: {}", why.split(" (os error ").next().unwrap_or(why))),
                        None => Diag::error("Unable to find remote state", m),
                    };
                    (None, vec![PDiag { diag: d, path: Vec::new() }])
                }
            };
        }
        let t = s.ty();
        let run = || -> Result<_, String> {
            let r = self.call("ReadDataSource", &meta_into(Msg::new().str(1, ty).value(2, config, &t), 3, meta).msg(4, &caps()).0)?;
            let d = diags(&r, 2);
            let v = if errors(&d) { None } else { Some(dynamic_value(field(&r, 1).map_or(&[], |f| f.bytes()), &t)?) };
            Ok((v, d))
        };
        run().unwrap_or_else(|m| (None, failed(m)))
    }

    /// Looks up an existing object.
    pub fn import(&self, ty: &str, s: &Block, by: &By) -> Result<Planned, Vec<PDiag>> {
        if let Some(f) = self.mock(crate::mock::Kind::Resource, ty) {
            if f.is_none() {
                return Err(vec![PDiag { diag: Diag::error("Invalid import request", "Cannot import resources from mock providers. Use an `override_resource` block to targeting the specific resource being imported instead."), path: Vec::new() }]);
            }
            let (v, d) = crate::mock::read(&s.empty(), s, f);
            return v.map(|v| Planned { state: Some(v), ..Planned::default() }).ok_or(d);
        }
        if matches!(self.backend, Backend::Builtin) {
            let mut m = s.empty().entries().cloned().unwrap_or_default();
            let By::Id(id) = by else { return Err(failed(format!("{ty} can only be imported by ID"))) };
            m.insert("id".into(), Value::str(id));
            return Ok(Planned { state: Some(Value::object(m)), ..Planned::default() });
        }
        let m = Msg::new().str(1, ty);
        let m = match by {
            By::Id(id) => m.str(2, id).msg(3, &caps()),
            By::Identity(v) => self.with_id(m.msg(3, &caps()), 4, ty, Some(v)),
        };
        let r = self.call("ImportResourceState", &m.0).map_err(failed)?;
        let d = diags(&r, 2);
        if errors(&d) {
            return Err(d);
        }
        let how = match by {
            By::Id(i) => format!("ID {i}"),
            By::Identity(v) => format!("Identity {}", crate::imports::object_text(v)),
        };
        let bad = |s: &str, d: String| Err(vec![PDiag { diag: Diag::error(s, d), path: Vec::new() }]);
        let all: Vec<_> = Fields(&r).filter(|(n, _)| *n == 1).map(|(_, o)| o.bytes()).collect();
        let [o] = all[..] else {
            return match all.is_empty() {
                true => bad("Import returned no resources", format!("While attempting to import with {how}, the providerreturned no instance states.")),
                false => bad("Multiple import states not supported", format!("While attempting to import with {how}, the provider returned multiple resource instance states. This is not currently supported.")),
            };
        };
        let v = dynamic_value(field(o, 2).map_or(&[], |f| f.bytes()), &s.ty()).map_err(failed)?;
        if v.is_null() && matches!(by, By::Id(_)) {
            return bad("Import returned null resource", format!("While attempting to import with {how}, the providerreturned an instance with no state."));
        }
        let identity = self.read_id(ty, field(o, 4));
        if identity.is_none() && matches!(by, By::Identity(_)) {
            return Err(failed(format!("import of {ty} didn't return an identity")));
        }
        Ok(Planned { state: Some(v), identity, private: field(o, 3).map_or(Vec::new(), |f| f.bytes().to_vec()), ..Planned::default() })
    }
}

// ---- terraform_data ----

fn attr(ty: Type, flags: &str) -> Attr {
    let f = |c| flags.contains(c);
    Attr { ty, nested: None, required: f('r'), optional: f('o'), computed: f('c'), sensitive: f('s'), write_only: f('w'), deprecated: None }
}

fn block(attrs: &[(&str, Type, &str)]) -> Block {
    Block { attrs: attrs.iter().map(|(n, t, f)| (Str::from(*n), attr(t.clone(), f))).collect(), ..Block::default() }
}

/// The schema of a type the built-in provider offers.
pub fn builtin_schema(kind: &Kind) -> Option<Block> {
    match (kind.0, &*kind.1) {
        (false, "terraform_data") => Some(data_schema()),
        (true, "terraform_remote_state") => Some(remote_schema()),
        _ => None,
    }
}

fn data_schema() -> Block {
    let mut b = block(&[("id", Type::Str, "c"), ("input", Type::Dyn, "o"), ("output", Type::Dyn, "c"), ("triggers_replace", Type::Dyn, "o")]);
    let store = block(&[
        ("input", Type::Dyn, "ow"), ("output", Type::Dyn, "c"), ("replace", Type::Bool, "o"), ("sensitive", Type::Bool, "o"),
        ("sensitive_output", Type::Dyn, "cs"), ("version", Type::Dyn, "o"),
    ]);
    b.blocks.insert("store".into(), NestedBlock { nesting: Nesting::Single, block: store, min: 0, max: 0 });
    b
}

fn plan_data(prior: &Value, proposed: &Value) -> Planned {
    let mut out = Planned { state: Some(proposed.clone()), ..Planned::default() };
    let Some(mut m) = proposed.entries().cloned() else { return out };
    let get = |v: &Value, k: &str| v.attr(k).unwrap_or(Value::null(Type::Dyn));
    let mut prior = prior.clone();
    if !prior.is_null() && !get(&prior, "triggers_replace").raw_eq(&get(proposed, "triggers_replace")) {
        out.replace.push(vec![PStep::Attr("triggers_replace".into())]);
        prior = Value::null(Type::Dyn);
    }
    let fresh = prior.is_null();
    if fresh {
        m.insert("id".into(), Value::unknown(Type::Str).not_null());
    }
    let input = get(proposed, "input");
    let old = if fresh { Value::null(Type::Dyn) } else { get(&prior, "input") };
    if !old.raw_eq(&input) {
        let v = if input.is_null() { Value::null(input.ty.clone()) } else { Value::unknown(input.ty.clone()) };
        m.insert("output".into(), v);
    }
    if let Some(mut s) = get(proposed, "store").entries().cloned() {
        let null = || Value::null(Type::Dyn);
        let sv = |s: &BTreeMap<Str, Value>, k: &str| s.get(k).cloned().unwrap_or(null());
        if ["sensitive", "replace"].iter().any(|k| !sv(&s, k).is_known()) {
            out.diags.push(PDiag { diag: Diag::error("unexpected unknown value", "the \"sensitive\" and \"replace\" attributes must be known in order to plan changes to this resource"), path: vec![PStep::Attr("store".into())] });
            return out;
        }
        let ps = if fresh { null() } else { get(&prior, "store") };
        let (pv, psens) = if ps.is_null() { (null(), Value::null(Type::Bool)) } else { (get(&ps, "version"), get(&ps, "sensitive")) };
        let secret = sv(&s, "sensitive").as_bool() == Some(true);
        let write = |s: &mut BTreeMap<Str, Value>, v: Value| {
            let (a, b) = if secret { ("sensitive_output", "output") } else { ("output", "sensitive_output") };
            s.insert(a.into(), v);
            s.insert(b.into(), Value::null(Type::Dyn));
        };
        let stored = |s: &BTreeMap<Str, Value>| if sv(s, "sensitive_output").is_null() { sv(s, "output") } else { sv(s, "sensitive_output") };
        if !psens.raw_eq(&sv(&s, "sensitive")) {
            let v = stored(&s);
            write(&mut s, v);
        }
        let input = sv(&s, "input");
        let changed = if !sv(&s, "version").is_null() { !sv(&s, "version").raw_eq(&pv) } else { !stored(&s).raw_eq(&input) };
        if input.is_null() && stored(&s).is_null() {
            write(&mut s, Value::null(input.ty.clone()));
        } else if changed {
            write(&mut s, Value::unknown(input.ty.clone()));
        }
        if sv(&s, "replace").as_bool() == Some(true) && !(sv(&s, "output").is_known() && sv(&s, "sensitive_output").is_known()) {
            m.insert("id".into(), Value::unknown(Type::Str).not_null());
            out.replace.push(vec![PStep::Attr("store".into()), PStep::Attr("input".into())]);
        }
        s.insert("input".into(), null());
        m.insert("store".into(), Value::object(s));
    }
    out.state = Some(Value::object(m));
    out
}

fn apply_data(planned: &Value, config: &Value) -> Planned {
    let mut out = Planned { state: Some(planned.clone()), ..Planned::default() };
    let Some(mut m) = planned.entries().cloned() else { return out };
    if m.get("id").is_some_and(|v| !v.is_known()) {
        match crate::funcs::uuid4() {
            Ok(u) => m.insert("id".into(), Value::str(u)),
            Err(e) => {
                out.diags = failed(e);
                return out;
            }
        };
    }
    if m.get("output").is_some_and(|v| !v.is_known()) {
        m.insert("output".into(), m.get("input").cloned().unwrap_or(Value::null(Type::Dyn)));
    }
    if let Some(mut s) = m.get("store").and_then(|s| s.entries()).cloned() {
        let input = get_path(config, &[PStep::Attr("store".into()), PStep::Attr("input".into())]).unwrap_or(Value::null(Type::Dyn));
        for k in ["output", "sensitive_output"] {
            if s.get(k).is_some_and(|v| !v.is_known()) {
                s.insert(k.into(), input.clone());
            }
        }
        m.insert("store".into(), Value::object(s));
    }
    out.state = Some(Value::object(m));
    out
}

// ---- terraform_remote_state ----

fn remote_schema() -> Block {
    block(&[("backend", Type::Str, "r"), ("config", Type::Dyn, "o"), ("defaults", Type::Dyn, "o"), ("outputs", Type::Dyn, "c"), ("workspace", Type::Str, "o")])
}

fn remote_state(config: &Value, base: &Path) -> Result<Value, String> {
    let get = |k: &str| config.attr(k).unwrap_or(Value::null(Type::Dyn));
    let ws = get("workspace").as_str().unwrap_or("default").to_string();
    let conf = get("config").entries().map(|m| m.iter().map(|(k, v)| (k.to_string(), v.clone())).collect()).unwrap_or_default();
    let backend = crate::backend::Backend::new(get("backend").as_str().unwrap_or(""), &conf, base)?;
    let st = backend.read(&ws)?.ok_or("No stored state was found for the given workspace in the given backend.")?;
    let mut outs = get("defaults").entries().cloned().unwrap_or_default();
    outs.extend(st.outputs);
    let mut m = config.entries().cloned().unwrap_or_default();
    m.insert("outputs".into(), Value::object(outs));
    Ok(Value::object(m))
}
