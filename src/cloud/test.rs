//! `terraform test -cloud-run`: tests of a private registry module, carried
//! out by HCP Terraform and followed from here.

use super::api::{document, obj, Api, Fail, Res};
use crate::diag::{Diag, Diags};
use crate::json::Json;
use crate::session::Session;
use crate::value::{go_quote, Value};
use std::sync::atomic::Ordering;
use std::time::{Duration, Instant};

pub struct Options<'a> {
    pub source: &'a str,
    pub directory: &'a str,
    pub verbose: bool,
    pub parallelism: usize,
    pub filters: Vec<&'a str>,
}

fn fail(summary: impl Into<String>, detail: impl Into<String>) -> Diags {
    Diag::error(summary.into(), detail.into()).into()
}

fn capitalized(s: &str) -> String {
    let mut c = s.chars();
    c.next().map_or_else(String::new, |f| f.to_uppercase().collect::<String>() + c.as_str())
}

struct Module {
    host: String,
    organization: String,
    name: String,
    provider: String,
}

impl Module {
    fn parse(source: &str) -> Result<Module, Diags> {
        let pkg = source.split("//").next().unwrap_or(source);
        let (host, path) = crate::modules::registry_address(pkg).ok_or_else(|| fail("Invalid module source address", format!("Failed to parse module registry address {}. A private registry address has the form host/organization/name/provider.", go_quote(source))))?;
        if host == crate::registry::DEFAULT_HOST {
            return Err(fail("Module source points to the public registry", "HCP Terraform and Terraform Enterprise can only execute tests for modules held within private registries."));
        }
        let mut p = path.split('/').map(String::from);
        match (p.next(), p.next(), p.next()) {
            (Some(organization), Some(name), Some(provider)) => Ok(Module { host, organization, name, provider }),
            _ => Err(fail("Invalid module source address", format!("Failed to parse module registry address {}.", go_quote(source)))),
        }
    }

    fn shown(&self) -> String {
        format!("{}/{}/{}/{}", self.host, self.organization, self.name, self.provider)
    }

    fn runs(&self) -> String {
        format!("organizations/{}/tests/registry-modules/private/{}/{}/{}/test-runs", self.organization, self.organization, self.name, self.provider)
    }
}

struct Remote<'a> {
    s: &'a Session,
    api: Api,
    app: String,
    module: Module,
    /// The registry's ID of the module.
    id: String,
}

impl Remote<'_> {
    fn general(&self, what: &str, e: Fail) -> Diags {
        let app = &self.app;
        match e {
            Fail::NotFound => fail(format!("{what}: {e}"), format!("For security, {app} return '404 Not Found' responses for resources\nfor resources that a user doesn't have access to, in addition to resources that\ndo not exist. If the resource does exist, please check the permissions of the provided token.")),
            e => fail(format!("{what}: {e}"), format!("{app} returned an unexpected error. Sometimes this is caused by network connection problems, in which case you could retry the command. If the issue persists please open a support ticket to get help resolving the problem.")),
        }
    }

    fn read(&self, id: &str) -> Result<Res, Diags> {
        self.api.get(&format!("{}/{id}", self.module.runs())).map(|d| d.one()).map_err(|e| self.general("Failed to retrieve test run", e))
    }
}

fn connect<'a>(s: &'a Session, module: Module) -> Result<Remote<'a>, Diags> {
    let host = module.host.to_lowercase();
    let base = crate::registry::Http::new().service(&host, "tfe.v2").map_err(|e| {
        let e = e.strip_prefix(&format!("{host}: ")).unwrap_or(&e).to_string();
        fail(capitalized(&e), "")
    })?;
    let token = crate::cliconf::get().token(&host).ok_or_else(|| {
        let login = if host == super::DEFAULT_HOST { "terraform login".to_string() } else { format!("terraform login {host}") };
        fail("Required token could not be found", format!("Run the following command to generate a token for {host}:\n    {login}"))
    })?;
    let api = Api::new(&base, &token, "cloud");
    let ping = api.send("GET", "ping", None).map_err(|e| fail("Failed to create the HCP Terraform or Terraform Enterprise client", format!("Encountered an unexpected error while creating the HCP Terraform or Terraform Enterprise client: {e}.")))?;
    let mut app = ping.header("tfp-appname").unwrap_or("").to_string();
    if !matches!(app.as_str(), "HCP Terraform" | "Terraform Enterprise") {
        app = "HCP Terraform".into();
    }
    let path = format!("organizations/{0}/registry-modules/private/{0}/{1}/{2}", module.organization, module.name, module.provider);
    let found = api.get(&path).map_err(|e| {
        let why = match e {
            Fail::NotFound => format!("module {} was not found.\n\nPlease ensure that the organization and hostname are correct and that your API token for {host} is valid.", go_quote(&module.shown())),
            e => e.to_string(),
        };
        fail(format!("Failed to read module {}", go_quote(&module.shown())), format!("Encountered an unexpected error while the module: {why}"))
    })?;
    let id = found.one().id().to_string();
    Ok(Remote { s, api, app, module, id })
}

/// The variables the server is given. Values from files loaded on their own
/// are part of the upload and are left out.
fn variables(s: &Session) -> Result<Vec<(String, String)>, Diags> {
    let mut out = std::collections::BTreeMap::new();
    let text = |v: &str| super::hcl_value(&Value::str(v));
    for (k, v) in std::env::vars() {
        if let Some(n) = k.strip_prefix("TF_VAR_").filter(|n| !n.is_empty()) {
            out.insert(n.to_string(), text(&v));
        }
    }
    for (flag, v) in &s.flags {
        if flag == "var-file" {
            for (n, value, _) in crate::session::var_file(std::path::Path::new(v))? {
                out.insert(n.to_string(), super::hcl_value(&value));
            }
        } else if flag == "var" {
            let (n, value) = v.split_once('=').ok_or_else(|| fail("Invalid value for -var option", format!("The given -var option {} is not correctly specified. It must be a variable name and value separated by an equals sign, like -var=\"name=value\".", go_quote(v))))?;
            out.insert(n.trim_end().to_string(), text(value));
        }
    }
    Ok(out.into_iter().collect())
}

/// Prints one line of the remote log the way a local run would have said it.
pub(super) fn render(s: &Session, line: &str) {
    let Some(j) = Json::parse(line).ok().filter(|j| j.get("@message").is_some()) else { return println!("{line}") };
    let text = |j: &Json, k: &str| j.get(k).and_then(Json::as_str).unwrap_or("").to_string();
    let number = |j: &Json, k: &str| j.get(k).and_then(Json::as_i64).unwrap_or(0);
    let paint = |t: &str| crate::render::color(t, s.color);
    let message = text(&j, "@message");
    let none = Json::Null;
    let resources = |list: Option<&Json>| {
        for r in list.map(Json::as_arr).unwrap_or(&[]) {
            let key = text(r, "deposed_key");
            if key.is_empty() {
                eprintln!(" - {}", text(r, "instance"));
            } else {
                eprintln!(" - {} ({key})", text(r, "instance"));
            }
        }
    };
    match text(&j, "type").as_str() {
        "version" | "test_abstract" | "test_status" | "test_retry" | "refresh_complete" | "planned_change" | "provision_complete" | "provision_errored" | "apply_errored" | "ephemeral_op_errored" | "list_start" | "list_resource_found" | "list_complete" | "policy_info" | "policy_result" | "policy_diagnostic" | "policy_query_summary" => {}
        "apply_start" | "apply_complete" | "refresh_start" | "provision_start" | "resource_drift" | "ephemeral_op_start" | "ephemeral_op_complete" => println!("{}", paint(&format!("[bold]{message}[reset]"))),
        "diagnostic" => {
            if let Some(d) = j.get("diagnostic") {
                let (summary, detail) = (text(d, "summary"), text(d, "detail"));
                let d = if text(d, "severity") == "warning" { Diag::warning(summary, detail) } else { Diag::error(summary, detail) };
                // The frame is drawn for remote logs even without colour.
                if s.color {
                    s.show(vec![d]);
                } else {
                    print!("{}", crate::diag::framed(&d, 78));
                }
            }
        }
        "test_file" => {
            let f = j.get("test_file").unwrap_or(&none);
            let (path, status) = (text(f, "path"), text(f, "status"));
            let tail = match (text(f, "progress").as_str(), status.as_str()) {
                ("starting", _) => "[light_gray]in progress[reset]".to_string(),
                ("teardown", _) => "[light_gray]tearing down[reset]".to_string(),
                ("complete", "error" | "fail") => "[red]fail[reset]".to_string(),
                ("complete", "pass") => "[green]pass[reset]".to_string(),
                ("complete", other) => format!("[light_gray]{other}[reset]"),
                _ => return,
            };
            println!("{}", paint(&format!("{path}... {tail}")));
        }
        "test_run" => {
            let r = j.get("test_run").unwrap_or(&none);
            if text(r, "progress") != "complete" {
                return;
            }
            let tail = match text(r, "status").as_str() {
                "error" | "fail" => "[red]fail[reset]".to_string(),
                "pass" => "[green]pass[reset]".to_string(),
                other => format!("[light_gray]{other}[reset]"),
            };
            println!("{}", paint(&format!("  {}... {tail}", text(r, "run"))));
        }
        "test_plan" => {
            if let Some(p) = j.get("test_plan") {
                match super::structured::render(s, p, false, false) {
                    Ok(t) => println!("{t}"),
                    Err(e) => eprintln!("Error: {e}"),
                }
            }
        }
        "test_state" => {
            if let Some(p) = j.get("test_state") {
                match super::structured::render_state(s, p) {
                    Ok(t) => println!("{t}"),
                    Err(e) => eprintln!("Error: {e}"),
                }
            }
        }
        "test_summary" => {
            println!();
            let t = j.get("test_summary").unwrap_or(&none);
            let status = text(t, "status");
            let skipped = number(t, "skipped");
            let skips = if skipped > 0 { format!(", {skipped} skipped.") } else { ".".to_string() };
            if matches!(status.as_str(), "pending" | "skip") {
                println!("Executed 0 tests{skips}");
                return;
            }
            let head = if status == "pass" { "[green]Success![reset] " } else { "[red]Failure![reset] " };
            println!("{}{} passed, {} failed{skips}", paint(head), number(t, "passed"), number(t, "failed") + number(t, "errored"));
        }
        "test_cleanup" => {
            eprintln!("{}", crate::render::wrap(&message, s.width));
            resources(j.get("test_cleanup").and_then(|c| c.get("failed_resources")));
        }
        "test_interrupt" => {
            eprintln!("{}", crate::render::wrap(&message, s.width));
            let i = j.get("test_interrupt").unwrap_or(&none);
            if i.get("state").is_some_and(|x| !x.as_arr().is_empty()) {
                eprint!("{}", crate::render::wrap("\nTerraform has already created the following resources from the module under test:\n", s.width));
                resources(i.get("state"));
            }
            for (run, list) in i.get("states").map(Json::as_obj).unwrap_or(&[]) {
                eprint!("{}", crate::render::wrap(&format!("\nTerraform has already created the following resources for {}:\n", go_quote(run)), s.width));
                resources(Some(list));
            }
            let planned = i.get("planned").map(Json::as_arr).unwrap_or(&[]);
            if !planned.is_empty() {
                eprint!("{}", crate::render::wrap(&format!("\nTerraform was in the process of creating the following resources for {} from the module under test, and they may not have been destroyed:\n", go_quote(&text(&j, "@testrun"))), s.width));
                planned.iter().filter_map(Json::as_str).for_each(|r| eprintln!("  - {r}"));
            }
        }
        "outputs" => {
            let outputs = j.get("outputs").map(Json::as_obj).unwrap_or(&[]);
            if !outputs.is_empty() {
                println!("{}", paint("[bold][green]Outputs:[reset]"));
                for (name, o) in outputs {
                    let v = if o.get("sensitive").and_then(Json::as_bool).unwrap_or(false) { "<sensitive>".to_string() } else { super::hcl_value(&Value::from_plain_json(o.get("value").unwrap_or(&none))) };
                    println!("{name} = {v}");
                }
            }
        }
        "change_summary" => println!("{}", paint(&format!("\n[bold][green]{message}[reset]\n"))),
        "provision_progress" => {
            let h = j.get("hook").unwrap_or(&none);
            let addr = h.get("resource").map(|r| text(r, "addr")).unwrap_or_default();
            println!("{}{}", paint(&format!("[bold]{addr}: ({}):[reset] ", text(h, "provisioner"))), text(h, "output"));
        }
        _ => println!("{message}"),
    }
}

/// Runs the tests on the server and returns the exit code.
pub fn run(s: &Session, o: &Options) -> Result<i32, Diags> {
    let vars = variables(s)?;
    let remote = connect(s, Module::parse(o.source)?)?;
    let base = remote.module.runs();
    let version = remote.api.call("POST", &format!("{base}/configuration-versions"), None).map_err(|e| remote.general("Failed to create configuration version", e))?.one();
    let archive = super::upload::pack(std::path::Path::new(".")).map_err(|e| fail("Failed to upload configuration version", e))?;
    remote.api.upload(version.text("upload-url"), &archive).map_err(|e| remote.general("Failed to upload configuration version", e))?;
    if crate::core::STOP.load(Ordering::Relaxed) {
        return Ok(1);
    }

    let mut attributes = vec![("test-directory", Json::str(o.directory)), ("verbose", Json::Bool(o.verbose)), ("parallelism", Json::int(o.parallelism as i64))];
    if !o.filters.is_empty() {
        attributes.push(("filters", Json::Arr(o.filters.iter().map(|f| Json::str(*f)).collect())));
    }
    if !vars.is_empty() {
        attributes.push(("variables", Json::Arr(vars.iter().map(|(k, v)| obj([("key", Json::str(k)), ("value", Json::str(v))])).collect())));
    }
    let body = document("test-runs", attributes, vec![("configuration-version", "configuration-versions", version.id()), ("registry-module", "registry-modules", &remote.id)]);
    let created = remote.api.call("POST", &base, Some(&body)).map_err(|e| remote.general("Failed to create test run", e))?.one();
    let id = created.id().to_string();

    // Wait for a worker to take the run, saying so now and then.
    let started = Instant::now();
    let mut said: Option<Instant> = None;
    let mut current = remote.read(&id)?;
    while current.text("status") == "queued" && !crate::core::STOP.load(Ordering::Relaxed) {
        if said.is_none_or(|t| t.elapsed() > Duration::from_secs(30)) {
            said = Some(Instant::now());
            let message = format!("Waiting for the tests to start... ({} elapsed)", crate::core::go_duration(Duration::from_secs(started.elapsed().as_secs() / 30 * 30)));
            if crate::ui::json() {
                let status = obj([("status", Json::str("queued")), ("duration", Json::int(started.elapsed().as_secs() as i64))]);
                crate::ui::emit("info", &message, "test_status", vec![("test_status", status)]);
            } else {
                println!("{message}");
            }
        }
        std::thread::sleep(Duration::from_secs(1));
        current = remote.read(&id)?;
    }

    let cancel = |how: &str| remote.api.call("POST", &format!("{base}/{id}/cancel"), None).map(drop).map_err(|e| fail(format!("Could not {how} the test run"), format!("Terraform could not {how} the test run, you will have to navigate to the {} console and cancel the test run manually.\n\nThe error message received was {e}", remote.app)));
    if !crate::core::STOP.load(Ordering::Relaxed) {
        let url = current.text("log-read-url").to_string();
        if url.is_empty() {
            return Err(fail("Failed to retrieve logs", format!("test run {id} does not have a log URL")));
        }
        let done = || remote.read(&id).map_or(true, |r| matches!(r.text("status"), "errored" | "canceled" | "finished"));
        let mut print = |line: &str| {
            if crate::ui::json() {
                println!("{line}");
            } else {
                render(remote.s, line);
            }
        };
        remote.api.log_until(&url, &done, &mut print).map_err(|e| remote.general("Failed to read logs", e))?;
    }
    // An interrupt is passed on, and the server still gets to clean up.
    if crate::core::STOP.swap(false, Ordering::Relaxed) {
        cancel("stop")?;
    }
    let mut finished = remote.read(&id)?;
    while matches!(finished.text("status"), "pending" | "queued" | "running") {
        if crate::core::STOP.load(Ordering::Relaxed) {
            return Ok(1);
        }
        std::thread::sleep(Duration::from_secs(1));
        finished = remote.read(&id)?;
    }
    let good = finished.text("status") == "finished" && matches!(finished.text("test-status"), "pass" | "skip" | "pending");
    Ok(i32::from(!good))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_private_modules_can_be_tested_remotely() {
        let m = Module::parse("app.terraform.io/acme/net/aws").unwrap();
        assert_eq!(m.runs(), "organizations/acme/tests/registry-modules/private/acme/net/aws/test-runs");
        assert!(Module::parse("acme/net/aws").is_err() && Module::parse("./x").is_err());
    }
}
