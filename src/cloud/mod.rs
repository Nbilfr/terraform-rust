//! The `cloud` block and the `remote` backend: state kept in workspaces of
//! HCP Terraform or Terraform Enterprise, and operations carried out there.

pub mod api;
pub mod run;
mod structured;
pub mod test;
pub mod upload;

use crate::backend::{Conf, LockInfo, Remote};
use crate::diag::{Diag, Diags};
use crate::json::Json;
use crate::value::{go_quote, Value};
use api::{document, obj, Api, Fail, Res};
use std::collections::BTreeMap;
use std::sync::{Mutex, OnceLock};

const DEFAULT_HOST: &str = "app.terraform.io";

const HELP: &str = "The 'workspaces' block configures how Terraform CLI maps its workspaces for this single\nconfiguration to workspaces within an HCP Terraform or Terraform Enterprise organization. Two strategies are available:\n\n[bold]tags[reset] - A set of tags used to select remote HCP Terraform or Terraform Enterprise workspaces to be used for this single\nconfiguration. New workspaces will automatically be tagged with these tag values. Generally, this\nis the primary and recommended strategy to use.  This option conflicts with \"name\".\n\n[bold]name[reset] - The name of a single HCP Terraform or Terraform Enterprise workspace to be used with this configuration.\nWhen configured, only the specified workspace can be used. This option conflicts with \"tags\"\nand with the TF_WORKSPACE environment variable.";

/// How workspaces here correspond to workspaces there.
#[derive(Clone, Debug, PartialEq)]
pub enum Mapping {
    Name(String),
    Prefix(String),
    /// Tags, each with a value that is empty for a plain tag.
    Tags(Vec<(String, String)>),
    Keyed(Vec<(String, String)>),
}

pub struct Settings {
    /// True for the `cloud` block, false for the older `remote` backend.
    pub cloud: bool,
    pub hostname: String,
    pub organization: String,
    pub token: Option<String>,
    pub project: String,
    pub mapping: Mapping,
}

fn env(k: &str) -> Option<String> {
    std::env::var(k).ok().filter(|v| !v.is_empty())
}

fn bad(detail: impl Into<String>) -> String {
    format!("Invalid workspaces configuration: {}", detail.into())
}

impl Settings {
    pub fn read(kind: &str, c: &Conf) -> Result<Settings, String> {
        c.only(&["hostname", "organization", "token", "workspaces"])?;
        let cloud = kind == "cloud";
        let from = |k: &str, var: &str| c.str(k).filter(|v| !v.is_empty()).or_else(|| env(var).filter(|_| cloud));
        let hostname = from("hostname", "TF_CLOUD_HOSTNAME").unwrap_or_else(|| DEFAULT_HOST.into());
        let organization = from("organization", "TF_CLOUD_ORGANIZATION").ok_or_else(|| {
            if cloud {
                "Invalid or missing required argument: \"organization\" must be set in the cloud configuration or as an environment variable: TF_CLOUD_ORGANIZATION.".to_string()
            } else {
                "The argument \"organization\" is required, but no definition was found.".to_string()
            }
        })?;
        let w = c.sub("workspaces");
        let text = |k: &str| w.as_ref().and_then(|w| w.str(k)).unwrap_or_default();
        let name = text("name");
        let project = Some(text("project")).filter(|p| !p.is_empty()).or_else(|| env("TF_CLOUD_PROJECT").filter(|_| cloud)).unwrap_or_default();
        let tags = w.as_ref().and_then(|w| w.raw("tags")).cloned();
        let mapping = if cloud {
            let (mut set, mut keyed) = (Vec::new(), Vec::new());
            if let Some(t) = &tags {
                if let Some(m) = t.entries() {
                    for (k, v) in m {
                        keyed.push((k.to_string(), v.as_str().ok_or("tag object values must be strings")?.to_string()));
                    }
                } else if t.as_str().is_some() || t.as_bool().is_some() || t.as_num().is_some() {
                    return Err("tags must be a set or object".into());
                }
                for v in t.seq() {
                    let v = v.as_str().ok_or("tag elements must be strings")?;
                    if !v.is_empty() {
                        set.push((v.to_string(), String::new()));
                    }
                }
            }
            match (name.is_empty(), set.is_empty() && keyed.is_empty()) {
                (false, false) => return Err(bad(format!("Only one of workspace \"tags\" or \"name\" is allowed.\n\n{HELP}"))),
                (false, true) => {
                    if env("TF_WORKSPACE").is_some_and(|w| w != name) {
                        return Err(bad(format!("Specified workspace \"name\" conflicts with TF_WORKSPACE environment variable.\n\n{HELP}")));
                    }
                    Mapping::Name(name)
                }
                (true, false) if !keyed.is_empty() => Mapping::Keyed(keyed),
                (true, false) => Mapping::Tags(set),
                (true, true) => match env("TF_WORKSPACE") {
                    Some(n) => Mapping::Name(n),
                    None => return Err(bad(format!("Missing workspace mapping strategy. Either workspace \"tags\" or \"name\" is required.\n\n{HELP}"))),
                },
            }
        } else {
            match (name.is_empty(), text("prefix")) {
                (false, p) if p.is_empty() => Mapping::Name(name),
                (true, p) if !p.is_empty() => Mapping::Prefix(p),
                (true, _) => return Err("Invalid workspaces configuration: Either workspace \"name\" or \"prefix\" is required.".into()),
                _ => return Err("Invalid workspaces configuration: Only one of workspace \"name\" or \"prefix\" is allowed.".into()),
            }
        };
        Ok(Settings { cloud, hostname, organization, token: c.str("token").filter(|t| !t.is_empty()), project, mapping })
    }
}

/// An established connection.
pub struct Conn {
    pub api: Api,
    /// What the server calls itself.
    pub app: String,
    pub api_version: String,
    /// Whether the organization may run operations on the server.
    pub operations: bool,
}

pub struct Cloud {
    pub set: Settings,
    conn: OnceLock<Result<Conn, String>>,
    /// Workspaces already looked up, by their name on the server.
    seen: Mutex<BTreeMap<String, Res>>,
}

impl Cloud {
    pub fn new(kind: &str, c: &Conf) -> Result<Cloud, String> {
        Ok(Cloud { set: Settings::read(kind, c)?, conn: OnceLock::new(), seen: Mutex::default() })
    }

    pub fn conn(&self) -> Result<&Conn, String> {
        self.conn.get_or_init(|| self.connect()).as_ref().map_err(Clone::clone)
    }

    fn connect(&self) -> Result<Conn, String> {
        let host = self.set.hostname.to_lowercase();
        let http = crate::registry::Http::new();
        // The `remote` backend asks for a later revision of the same API.
        let id = match self.set.cloud {
            true => "tfe.v2",
            false if env("TF_FORCE_LOCAL_BACKEND").is_some() => "state.v2",
            false => "tfe.v2.1",
        };
        let base = http.service(&host, id).map_err(|e| {
            let e = e.strip_prefix(&format!("{host}: ")).unwrap_or(&e).to_string();
            let mut c = e.chars();
            c.next().map_or(e.clone(), |f| f.to_uppercase().collect::<String>() + c.as_str())
        })?;
        let token = self.set.token.clone().or_else(|| crate::cliconf::get().token(&host)).ok_or_else(|| {
            let login = if host == DEFAULT_HOST { "terraform login".to_string() } else { format!("terraform login {host}") };
            format!("Required token could not be found: Run the following command to generate a token for {host}:\n    {login}")
        })?;
        let api = Api::new(&base, &token, if self.set.cloud { "cloud" } else { "terraform" });
        let r = api.send("GET", "ping", None).map_err(|e| format!("Failed to create the HCP Terraform or Terraform Enterprise client: Encountered an unexpected error while creating the HCP Terraform or Terraform Enterprise client: {e}."))?;
        let mut app = r.header("tfp-appname").unwrap_or("").to_string();
        let api_version = r.header("tfp-api-version").unwrap_or("").to_string();
        if !matches!(app.as_str(), "HCP Terraform" | "Terraform Enterprise") {
            app = "HCP Terraform".into();
        }
        let org = &self.set.organization;
        let e = api.get(&format!("organizations/{org}/entitlement-set")).map_err(|e| match e {
            Fail::NotFound => format!("Failed to read organization {} at host {host}: organization {} at host {host} not found.\n\nPlease ensure that the organization and hostname are correct and that your API token for {host} is valid.", go_quote(org), go_quote(org)),
            e => format!("Failed to read organization {} at host {host}: Encountered an unexpected error while reading the organization settings: {e}", go_quote(org)),
        })?;
        if let Some(ws) = env("TF_WORKSPACE").filter(|w| self.set.cloud && !matches!(&self.set.mapping, Mapping::Name(n) if n != w)) {
            match api.get(&format!("organizations/{org}/workspaces/{ws}")) {
                Ok(d) => {
                    let tags: Vec<String> = match d.one().attr("tag-names") {
                        Some(Json::Arr(a)) => a.iter().filter_map(|x| x.as_str().map(String::from)).collect(),
                        _ => Vec::new(),
                    };
                    if let Mapping::Tags(t) = &self.set.mapping {
                        if t.iter().any(|(k, _)| !tags.contains(k)) {
                            let list: Vec<&str> = t.iter().map(|t| t.0.as_str()).collect();
                            return Err(format!("Invalid workspace selection: Terraform failed to find workspace {} with the tags specified in your configuration:\n[{}]", go_quote(&ws), list.join(", ")));
                        }
                    }
                }
                Err(Fail::NotFound) => return Err(format!("Invalid workspace selection: Terraform failed to find workspace {} in organization {org}.", go_quote(&ws))),
                Err(e) => return Err(format!("{app} returned an unexpected error: {e}")),
            }
        }
        Ok(Conn { api, app, api_version, operations: e.one().flag("operations") })
    }

    /// The name on the server of a workspace named here.
    pub fn remote_name(&self, ws: &str) -> Result<String, String> {
        match &self.set.mapping {
            Mapping::Name(n) if ws == "default" || ws == n => Ok(n.clone()),
            Mapping::Name(_) => Err("workspaces not supported".into()),
            _ if ws == "default" => Err("default workspace not supported\nYou can create a new workspace with the \"workspace new\" command".into()),
            Mapping::Prefix(p) => Ok(format!("{p}{ws}")),
            _ => Ok(ws.to_string()),
        }
    }

    pub fn delete_workspace(&self, ws: &str, force: bool) -> Result<(), String> {
        if ws == "default" {
            return Err("default workspace not supported".into());
        }
        let name = self.remote_name(ws)?;
        let Some(w) = self.find(&name)? else { return Ok(()) };
        let api = &self.conn()?.api;
        let at = format!("organizations/{}/workspaces/{name}", self.set.organization);
        // Servers that predate safe deletion do not say who may force one.
        let safe = w.attr("permissions").and_then(|p| p.get("can-force-delete")).is_some();
        let r = if force || !safe { api.send("DELETE", &at, None) } else { api.send("POST", &format!("{at}/actions/safe-delete"), None) };
        match r {
            Ok(_) | Err(Fail::NotFound) => Ok(()),
            Err(e) => Err(format!("error deleting workspace {name}: {e}")),
        }
    }

    pub fn find(&self, name: &str) -> Result<Option<Res>, String> {
        if let Some(w) = crate::core::lock(&self.seen).get(name) {
            return Ok(Some(w.clone()));
        }
        match self.conn()?.api.get(&format!("organizations/{}/workspaces/{name}", self.set.organization)) {
            Ok(d) => {
                let w = d.one();
                crate::core::lock(&self.seen).insert(name.into(), w.clone());
                Ok(Some(w))
            }
            Err(Fail::NotFound) => Ok(None),
            Err(e) => Err(format!("Failed to retrieve workspace {name}: {e}")),
        }
    }

    /// The same without what was remembered, to see changes.
    pub fn fetch(&self, name: &str) -> Result<Res, String> {
        crate::core::lock(&self.seen).remove(name);
        let c = self.conn()?;
        self.find(name)?.ok_or_else(|| format!("workspace {name} not found\n\nFor security, {} returns '404 Not Found' responses for resources\nfor resources that a user doesn't have access to, in addition to resources that\ndo not exist. If the resource does exist, please check the permissions of the provided token.", c.app))
    }

    /// Whether the workspace expects operations to run on this machine.
    pub fn runs_here(&self, ws: &str) -> Result<bool, String> {
        if env("TF_FORCE_LOCAL_BACKEND").is_some() || !self.conn()?.operations {
            return Ok(true);
        }
        let name = self.remote_name(ws)?;
        Ok(self.find(&name)?.is_some_and(|w| w.text("execution-mode") == "local"))
    }

    fn project(&self) -> Result<Option<String>, String> {
        if self.set.project.is_empty() {
            return Ok(None);
        }
        let api = &self.conn()?.api;
        let org = &self.set.organization;
        let q = crate::backend::web::escape(&self.set.project, false);
        let found = api.list(&format!("organizations/{org}/projects?filter%5Bnames%5D={q}")).map_err(|e| format!("Attempted to find configured project {} but was unable to: {e}", self.set.project))?;
        Ok(found.iter().find(|p| p.text("name") == self.set.project).map(|p| p.id().to_string()))
    }

    /// Finds the workspace, creating and tagging it as configured.
    pub fn ensure(&self, ws: &str) -> Result<Res, String> {
        let name = self.remote_name(ws)?;
        let c = self.conn()?;
        let org = self.set.organization.clone();
        if let Some(w) = self.find(&name)? {
            self.tag(&w)?;
            return Ok(w);
        }
        let mut project = self.project()?;
        if project.is_none() && !self.set.project.is_empty() {
            let d = document("projects", vec![("name", Json::str(self.set.project.clone()))], Vec::new());
            project = Some(c.api.call("POST", &format!("organizations/{org}/projects"), Some(&d)).map_err(|e| format!("failed to create project {}: {e}", self.set.project))?.one().id().to_string());
        }
        let mut attrs = vec![("name", Json::str(name.clone()))];
        if let Mapping::Tags(t) = &self.set.mapping {
            attrs.push(("tag-names", Json::Arr(t.iter().map(|(k, _)| Json::str(k.clone())).collect())));
        }
        // The `remote` backend names the version as it creates the workspace.
        if !self.set.cloud {
            attrs.push(("terraform-version", Json::str(crate::config::VERSION)));
        }
        let mut d = document("workspaces", attrs, project.iter().map(|p| ("project", "projects", p.as_str())).collect());
        if let Mapping::Keyed(t) = &self.set.mapping {
            add_bindings(&mut d, t);
        }
        let w = c.api.call("POST", &format!("organizations/{org}/workspaces"), Some(&d)).map_err(|e| format!("error creating workspace {name}: {e}"))?.one();
        if !self.set.cloud {
            crate::core::lock(&self.seen).insert(name, w.clone());
            return Ok(w);
        }
        let d = document("workspaces", vec![("terraform-version", Json::str(crate::config::VERSION))], Vec::new());
        match c.api.call("PATCH", &format!("workspaces/{}", w.id()), Some(&d)) {
            Ok(d) => {
                let w = d.one();
                crate::core::lock(&self.seen).insert(name, w.clone());
                Ok(w)
            }
            Err(_) => {
                println!("\nThe local Terraform version ({}) is not available in {}, or your\norganization does not have access to it. The new workspace will use {}. You can\nchange this later in the workspace settings.", crate::config::VERSION, c.app, w.text("terraform-version"));
                crate::core::lock(&self.seen).insert(name, w.clone());
                Ok(w)
            }
        }
    }

    fn tag(&self, w: &Res) -> Result<(), String> {
        let have: Vec<String> = w.attr("tag-names").map(|t| match t {
            Json::Arr(a) => a.iter().filter_map(|x| x.as_str().map(String::from)).collect(),
            _ => Vec::new(),
        }).unwrap_or_default();
        let api = &self.conn()?.api;
        let fail = |e: Fail| format!("error updating workspace {} tags: {e}", go_quote(w.text("name")));
        match &self.set.mapping {
            Mapping::Tags(t) if t.iter().any(|(k, _)| !have.contains(k)) => {
                let items = t.iter().map(|(k, _)| obj([("type", Json::str("tags")), ("attributes", obj([("name", Json::str(k.clone()))]))])).collect();
                api.call("POST", &format!("workspaces/{}/relationships/tags", w.id()), Some(&obj([("data", Json::Arr(items))]))).map_err(fail)?;
            }
            Mapping::Keyed(t) => {
                let bound = api.list(&format!("workspaces/{}/tag-bindings", w.id())).map_err(|e| format!("backend does not support key/value tags. Try using key-only tags: {e}"))?;
                if t.iter().any(|(k, v)| !bound.iter().any(|b| b.text("key") == k && b.text("value") == v)) {
                    api.call("PATCH", &format!("workspaces/{}/tag-bindings", w.id()), Some(&obj([("data", Json::Arr(bindings(t)))]))).map_err(fail)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Why this program should not write to the workspace, if it should not.
    pub fn version_conflict(&self, w: &Res) -> Option<String> {
        let theirs = w.text("terraform-version");
        if theirs.is_empty() || theirs == "latest" || w.text("execution-mode") == "local" {
            return None;
        }
        let ours = crate::version::Version::parse(crate::config::VERSION)?;
        let wanted = match crate::version::Version::parse(theirs) {
            Some(v) if v.pre.is_empty() && v.nums >= [1, 3, 0] => format!("~> {}.{}.0", v.nums[0], v.nums[1]),
            Some(v) if v.pre.is_empty() && v.nums >= [0, 14, 0] => ">= 0.14.0, < 1.3.0".to_string(),
            _ => theirs.to_string(),
        };
        match crate::version::Constraint::parse(&wanted) {
            Ok(c) if c.allows(&ours) => None,
            Ok(_) => Some(format!("The local Terraform version ({}) does not meet the version requirements for remote workspace {}/{} ({wanted}).", crate::config::VERSION_FULL, self.set.organization, w.text("name"))),
            Err(_) => Some(format!("The remote workspace specified an invalid Terraform version or constraint ({theirs}), and it isn't possible to determine whether the local Terraform version ({}) is compatible.", crate::config::VERSION_FULL)),
        }
    }

    /// Variables stored in the workspace, for operations that run here.
    /// Returns `(name, value, is HCL, is sensitive)`.
    pub fn variables(&self, ws: &str) -> Result<Vec<(String, String, bool, bool)>, String> {
        let name = self.remote_name(ws)?;
        let Some(w) = self.find(&name)? else { return Ok(Vec::new()) };
        match self.conn()?.api.list(&format!("workspaces/{}/all-vars", w.id())) {
            Ok(l) => Ok(l.iter().filter(|v| v.text("category") == "terraform").map(|v| (v.text("key").to_string(), v.text("value").to_string(), v.flag("hcl"), v.flag("sensitive"))).collect()),
            Err(Fail::NotFound) => Ok(Vec::new()),
            Err(e) => Err(format!("error loading variable values: {e}")),
        }
    }

    /// Reads root outputs without downloading the state.
    pub fn outputs(&self, ws: &str) -> Result<Option<Vec<(String, Json, bool)>>, String> {
        let name = self.remote_name(ws)?;
        let Some(w) = self.find(&name)? else { return Ok(None) };
        let api = &self.conn()?.api;
        let list = match api.list(&format!("workspaces/{}/current-state-version-outputs", w.id())) {
            Ok(l) => l,
            Err(Fail::NotFound) => return Ok(None),
            Err(e) => return Err(format!("could not read state version outputs: {e}")),
        };
        let mut out = Vec::new();
        for o in list {
            let sensitive = o.flag("sensitive");
            let value = if sensitive { api.get(&format!("state-version-outputs/{}", o.id())).map_err(|e| format!("could not read state version output {}: {e}", o.id()))?.one().attr("value").cloned() } else { o.attr("value").cloned() };
            out.push((o.text("name").to_string(), value.unwrap_or(Json::Null), sensitive));
        }
        Ok(Some(out))
    }

    fn workspace_id(&self, ws: &str) -> Result<String, String> {
        Ok(self.ensure(ws)?.id().to_string())
    }
}

fn bindings(t: &[(String, String)]) -> Vec<Json> {
    t.iter().map(|(k, v)| obj([("type", Json::str("tag-bindings")), ("attributes", obj([("key", Json::str(k.clone())), ("value", Json::str(v.clone()))]))])).collect()
}

/// Adds tag bindings to the relationships of a workspace about to be made.
fn add_bindings(d: &mut Json, t: &[(String, String)]) {
    let rel = ("tag-bindings".to_string(), obj([("data", Json::Arr(bindings(t)))]));
    if let Json::Obj(top) = d {
        if let Some((_, Json::Obj(data))) = top.iter_mut().find(|(k, _)| k == "data") {
            match data.iter_mut().find(|(k, _)| k == "relationships") {
                Some((_, Json::Obj(r))) => r.push(rel),
                _ => data.push(("relationships".into(), Json::Obj(vec![rel]))),
            }
        }
    }
}

/// The outputs of a state in the form the server shows them.
fn json_outputs(data: &[u8]) -> Json {
    let state = Json::parse(&String::from_utf8_lossy(data)).ok();
    let items = state.as_ref().and_then(|s| s.get("outputs")).map(Json::as_obj).unwrap_or(&[]).iter().map(|(k, o)| {
        let mut v = vec![("sensitive".to_string(), Json::Bool(o.get("sensitive").and_then(Json::as_bool).unwrap_or(false)))];
        v.extend(["value", "type"].iter().filter_map(|f| o.get(f).map(|x| (f.to_string(), x.clone()))));
        (k.clone(), Json::Obj(v))
    });
    Json::Obj(items.collect())
}

/// The documented JSON form of the state about to be written, which only
/// commands holding the provider schemas can produce.
pub static JSON_STATE: std::sync::Mutex<Option<String>> = std::sync::Mutex::new(None);

/// Set once a state has been read through the `cloud` block.
pub static JSON_WANTED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

impl Remote for Cloud {
    fn keeps_lock_on_failure(&self) -> bool {
        true
    }

    fn get(&self, ws: &str) -> Result<Option<Vec<u8>>, String> {
        let id = self.workspace_id(ws)?;
        let api = &self.conn()?.api;
        if self.set.cloud {
            JSON_WANTED.store(true, std::sync::atomic::Ordering::Relaxed);
        }
        let d = match api.get(&format!("workspaces/{id}/current-state-version")) {
            Ok(d) => d,
            Err(Fail::NotFound) => return Ok(None),
            Err(e) => return Err(format!("error retrieving state: {e}")),
        };
        let url = d.one().text("hosted-state-download-url").to_string();
        let data = api.fetch(&url, true).map_err(|e| format!("error downloading state: {e}"))?;
        Ok(Some(data).filter(|d| !d.is_empty()))
    }

    fn put(&self, ws: &str, data: &[u8], _lock: Option<&str>) -> Result<(), String> {
        let id = self.workspace_id(ws)?;
        let api = &self.conn()?.api;
        let new = Json::parse(&String::from_utf8_lossy(data))?;
        let meta = |j: &Json| (j.get("lineage").and_then(Json::as_str).unwrap_or("").to_string(), j.get("serial").and_then(Json::as_i64).unwrap_or(0));
        let (lineage, serial) = meta(&new);
        // The server refuses a snapshot that does not follow the last one,
        // which only `state push -force` may ask for.
        let force = self.get(ws)?.and_then(|d| Json::parse(&String::from_utf8_lossy(&d)).ok()).is_some_and(|old| {
            let (l, s) = meta(&old);
            l != lineage || s > serial
        });
        let md5: String = crate::backend::web::hex(crate::backend::web::md5(data));
        let run = env("TFE_RUN_ID");
        let create = |inline: bool| {
            let mut attrs = vec![
                ("lineage", Json::str(&lineage)), ("serial", Json::int(serial)), ("md5", Json::str(&md5)), ("force", Json::Bool(force)),
                ("json-state-outputs", Json::str(crate::backend::web::b64(json_outputs(data).compact().as_bytes()))),
            ];
            if inline {
                attrs.push(("state", Json::str(crate::backend::web::b64(data))));
            }
            let relations = run.iter().map(|r| ("run", "runs", r.as_str())).collect();
            api.call("POST", &format!("workspaces/{id}/state-versions"), Some(&document("state-versions", attrs, relations)))
        };
        let fail = |e: Fail| format!("error uploading state: {e}");
        let full = crate::core::lock(&JSON_STATE).take();
        // HCP Terraform takes the contents at addresses it hands out; the
        // `remote` backend and older servers take them with the request.
        if self.set.cloud {
            match create(false) {
                Ok(d) => {
                    let version = d.one();
                    let url = version.text("hosted-state-upload-url");
                    if !url.is_empty() {
                        api.upload(url, data).map_err(fail)?;
                        let json = version.text("hosted-json-state-upload-url");
                        if let Some(full) = full.filter(|_| !json.is_empty()) {
                            api.upload(json, full.as_bytes()).map_err(fail)?;
                        }
                        api.get(&format!("state-versions/{}", version.id())).map_err(fail)?;
                        return Ok(());
                    }
                }
                Err(e) if e.to_string().contains("param is missing or the value is empty: state") => {}
                Err(e) => return Err(fail(e)),
            }
        }
        create(true).map_err(fail)?;
        Ok(())
    }

    fn lock(&self, ws: &str, info: &LockInfo) -> Result<Option<String>, String> {
        let id = self.workspace_id(ws)?;
        let body = obj([("reason", Json::str("Locked by Terraform"))]);
        let name = format!("{}/{}", self.set.organization, self.remote_name(ws)?);
        match self.conn()?.api.send("POST", &format!("workspaces/{id}/actions/lock"), Some(&body)) {
            // Locks here are known by the workspace they hold.
            Ok(_) => Ok(Some(name)),
            Err(Fail::Other { status: 409, .. }) => Err(crate::backend::locked(format!("workspace already locked (lock ID: \"{}/{}\")", self.set.organization, self.remote_name(ws)?), Some(&info.json(&info.id, "", "").compact()), None)),
            Err(e) => Err(e.to_string()),
        }
    }

    fn unlock(&self, ws: &str, token: &str) -> Result<(), String> {
        let id = self.workspace_id(ws)?;
        let api = &self.conn()?.api;
        let name = format!("{}/{}", self.set.organization, self.remote_name(ws)?);
        if token != name {
            return Err(format!("lock ID {} does not match existing lock ID \"{name}\"", go_quote(token)));
        }
        for attempt in 0..8 {
            match api.send("POST", &format!("workspaces/{id}/actions/unlock"), None) {
                Ok(_) => return Ok(()),
                // The server is still processing the last snapshot.
                Err(Fail::Other { text, .. }) if text.contains("pending") && attempt < 7 => std::thread::sleep(std::time::Duration::from_secs(1 << attempt.min(2))),
                Err(e) => return Err(e.to_string()),
            }
        }
        Ok(())
    }

    fn list(&self) -> Result<Option<Vec<String>>, String> {
        let org = &self.set.organization;
        let query = match &self.set.mapping {
            Mapping::Name(n) => return Ok(if self.set.cloud { Some(vec![n.clone()]) } else { None }),
            Mapping::Prefix(p) => format!("search%5Bname%5D={}", crate::backend::web::escape(p, false)),
            Mapping::Tags(t) => format!("search%5Btags%5D={}", crate::backend::web::escape(&t.iter().map(|t| t.0.as_str()).collect::<Vec<_>>().join(","), false)),
            Mapping::Keyed(t) => t.iter().enumerate().map(|(i, (k, v))| format!("filter%5Btagged%5D%5B{i}%5D%5Bkey%5D={}&filter%5Btagged%5D%5B{i}%5D%5Bvalue%5D={}", crate::backend::web::escape(k, false), crate::backend::web::escape(v, false))).collect::<Vec<_>>().join("&"),
        };
        let project = self.project()?.map(|p| format!("&filter%5Bproject%5D%5Bid%5D={p}")).unwrap_or_default();
        let found = self.conn()?.api.list(&format!("organizations/{org}/workspaces?{query}{project}")).map_err(String::from)?;
        let mut names: Vec<String> = found.iter().map(|w| w.text("name").to_string()).collect();
        if let Mapping::Prefix(p) = &self.set.mapping {
            names = names.iter().filter_map(|n| n.strip_prefix(p.as_str()).map(String::from)).collect();
        }
        names.sort();
        Ok(Some(names))
    }

    fn delete(&self, ws: &str) -> Result<(), String> {
        self.delete_workspace(ws, false)
    }

    fn has_default(&self) -> bool {
        matches!(self.set.mapping, Mapping::Name(_)) && !self.set.cloud
    }

    fn cloud(&self) -> Option<&Cloud> {
        Some(self)
    }
}

/// The diagnostics of a failure to set up or reach the server.
pub fn diags(e: String) -> Diags {
    let (s, d) = e.split_once(": ").filter(|(s, _)| s.len() < 80 && !s.contains('\n')).unwrap_or((e.as_str(), ""));
    Diag::error(s, d).into()
}

/// A variable value as the server wants it.
pub fn hcl_value(v: &Value) -> String {
    let mut out = String::new();
    crate::ephemeral::literal(v, &mut out);
    out
}
