//! Plans and applies carried out by the server, followed from here.

use super::api::{document, obj, Fail, Res};
use super::{structured, Cloud, Conn};
use crate::config::Config;
use crate::core::STOP;
use crate::diag::{Diag, Diags};
use crate::json::Json;
use crate::session::{Origin, Args, Session};
use crate::value::go_quote;
use std::collections::HashMap;
use std::sync::atomic::Ordering;
use std::time::{Duration, Instant};

const LINE: &str = "------------------------------------------------------------------------";

#[derive(Clone, Copy, PartialEq)]
pub enum Kind {
    Plan,
    Apply,
    Destroy,
    Refresh,
}

fn fail(summary: &str, detail: impl Into<String>) -> Diags {
    Diag::error(summary, detail.into()).into()
}

struct Op<'a> {
    s: &'a Session,
    cloud: &'a Cloud,
    conn: &'a Conn,
    ws: Res,
    kind: Kind,
    auto: bool,
    destroy: bool,
    refresh_only: bool,
    query_failed: std::cell::Cell<bool>,
}

/// Why a run stopped without finishing.
enum Stop {
    Said(Diags),
    /// The user interrupted.
    Interrupted,
}

impl From<Diags> for Stop {
    fn from(d: Diags) -> Stop {
        Stop::Said(d)
    }
}

fn finished(status: &str) -> bool {
    matches!(status, "applied" | "canceled" | "discarded" | "errored" | "planned_and_finished" | "planned_and_saved")
}

/// The wait before the `i`th look at something that is in progress.
fn backoff(i: u32) -> Result<(), Stop> {
    let ms = (2f64.powf(f64::from(i) / 5.0) * 500.0).min(3000.0);
    let until = Instant::now() + Duration::from_millis(ms as u64);
    while Instant::now() < until {
        if STOP.load(Ordering::Relaxed) {
            return Err(Stop::Interrupted);
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    Ok(())
}

fn elapsed(since: Instant) -> String {
    let s = since.elapsed().as_secs() / 30 * 30;
    crate::core::go_duration(Duration::from_secs(s))
}

impl Op<'_> {
    fn say(&self, text: &str) {
        println!("{}", crate::render::color(text, self.s.color));
    }

    fn general(&self, what: &str, e: Fail) -> Diags {
        let app = &self.conn.app;
        match e {
            Fail::NotFound => fail(&format!("{what}: {e}"), format!("For security, {app} returns '404 Not Found' responses for resources\nfor resources that a user doesn't have access to, in addition to resources that\ndo not exist. If the resource does exist, please check the permissions of the provided token.")),
            e => fail(&format!("{what}: {e}"), format!("{app} returned an unexpected error. Sometimes this is caused by network connection problems, in which case you could retry the command. If the issue persists please open a support ticket to get help resolving the problem.")),
        }
    }

    fn read(&self, path: &str, what: &str) -> Result<Res, Diags> {
        self.conn.api.get(path).map(|d| d.one()).map_err(|e| self.general(what, e))
    }

    fn run(&self, id: &str) -> Result<Res, Diags> {
        self.read(&format!("runs/{id}"), "Failed to retrieve run")
    }

    fn url(&self, run: &str) -> String {
        format!("https://{}/app/{}/{}/runs/{run}", self.cloud.set.hostname, self.cloud.set.organization, self.ws.text("name"))
    }

    fn header(&self) {
        let (what, more) = match self.kind {
            Kind::Plan => ("plan", "will stop streaming the logs, but will not stop the plan running remotely."),
            _ => ("apply", "will cancel the remote apply if it's still pending. If the apply started it\nwill stop streaming the logs, but will not stop the apply running remotely."),
        };
        self.say(&format!("[reset][yellow]Running {what} in {}. Output will stream here. Pressing Ctrl-C\n{more}[reset]\n\nPreparing the remote {what}...\n", if self.cloud.set.cloud { &self.conn.app } else { "the remote backend" }));
    }

    /// Uploads the configuration and returns the ID of the version made.
    fn configuration(&self, flags: Option<(bool, bool)>) -> Result<String, Stop> {
        let mut attrs = vec![("auto-queue-runs", Json::Bool(false))];
        if let Some((speculative, provisional)) = flags {
            attrs.extend([("speculative", Json::Bool(speculative)), ("provisional", Json::Bool(provisional))]);
        }
        let d = document("configuration-versions", attrs, Vec::new());
        let cv = self.conn.api.call("POST", &format!("workspaces/{}/configuration-versions", self.ws.id()), Some(&d)).map_err(|e| self.general("Failed to create configuration version", e))?.one();
        let here = std::env::current_dir().map_err(|e| fail("Failed to get absolute path of the configuration directory", e.to_string()))?;
        // The workspace may expect the configuration in a subdirectory, in
        // which case the directories above it travel too.
        let working = self.ws.text("working-directory").trim_matches('/').to_string();
        let mut root = here.clone();
        if !working.is_empty() && here.ends_with(&working) {
            for _ in std::path::Path::new(&working).components() {
                root.pop();
            }
        }
        if !working.is_empty() {
            let shown = root.display().to_string();
            println!("The remote workspace is configured to work with configuration at\n{working} relative to the target repository.\n\nTerraform will upload the contents of the following directory,\nexcluding files or directories as defined by a .terraformignore file\nat {shown}/.terraformignore (if it is present),\nin order to capture the filesystem context the remote workspace expects:\n    {shown}\n");
        }
        let data = super::upload::pack(&root).map_err(|e| fail("Failed to upload configuration files", e))?;
        self.conn.api.upload(cv.text("upload-url"), &data).map_err(|e| self.general("Failed to upload configuration files", e))?;
        for i in 0..60 {
            backoff(i.min(3))?;
            if self.read(&format!("configuration-versions/{}", cv.id()), "Failed to retrieve configuration version")?.text("status") == "uploaded" {
                return Ok(cv.id().to_string());
            }
        }
        Err(Stop::Said(fail("Failed to upload configuration files", "operation timed out")))
    }

    /// Variables given here, written as the server wants them. Files loaded on
    /// their own are part of the upload and are left out.
    fn variables(&self, cfg: &Config) -> Result<Vec<Json>, Diags> {
        let decls = &cfg.modules[0].vars;
        let given = self.s.given_vars(decls)?;
        Ok(given.iter()
            .filter(|g| !matches!(g.from, Origin::Auto(..)) && decls.contains_key(&g.name))
            .map(|g| obj([("key", Json::str(&*g.name)), ("value", Json::str(super::hcl_value(&g.value)))]))
            .collect())
    }

    fn create(&self, a: &Args, cfg: &Config, cv: &str) -> Result<Res, Diags> {
        let texts = |name: &str| Json::Arr(a.all(name).map(Json::str).collect());
        let out = a.get("out").is_some_and(|p| !p.is_empty());
        let mut attrs = vec![
            ("refresh", Json::Bool(a.on("refresh", true))),
            ("auto-apply", Json::Bool(self.auto)),
            ("save-plan", Json::Bool(out)),
        ];
        if a.on("minimal-refresh", false) {
            attrs.push(("minimal-refresh", Json::Bool(true)));
        }
        if self.refresh_only {
            attrs.push(("refresh-only", Json::Bool(true)));
        }
        if self.destroy {
            attrs.push(("is-destroy", Json::Bool(true)));
        }
        for (flag, attr) in [("target", "target-addrs"), ("replace", "replace-addrs"), ("invoke", "invoke-action-addrs"), ("policies", "policy-paths")] {
            if a.all(flag).next().is_some() {
                attrs.push((attr, texts(flag)));
            }
        }
        let vars = self.variables(cfg)?;
        if !vars.is_empty() {
            attrs.push(("variables", Json::Arr(vars)));
        }
        if a.get("generate-config-out").is_some_and(|p| !p.is_empty()) {
            attrs.push(("allow-config-generation", Json::Bool(true)));
        }
        let d = document("runs", attrs, vec![("workspace", "workspaces", self.ws.id()), ("configuration-version", "configuration-versions", cv)]);
        self.conn.api.call("POST", "runs", Some(&d)).map(|d| d.one()).map_err(|e| self.general("Failed to create run", e))
    }

    fn warnings(&self, run: &str) -> Result<(), Diags> {
        let events = self.conn.api.list(&format!("runs/{run}/run-events")).map_err(|e| self.general("Failed to retrieve run events", e))?;
        for e in events {
            if matches!(e.text("action"), "changed_policy_enforcements" | "changed_task_enforcements" | "ignored_policy_sets") && !e.text("description").is_empty() {
                self.say(&format!("[reset][yellow]Warning:[reset] {}\n", e.text("description")));
            }
        }
        Ok(())
    }

    /// The task stages of a run, by the stage they belong to.
    fn stages(&self, run: &str) -> Result<HashMap<String, String>, Diags> {
        match self.conn.api.get(&format!("runs/{run}?include=task_stages")) {
            Ok(d) => Ok(d.included("task-stages").iter().map(|s| (s.text("stage").to_string(), s.id().to_string())).collect()),
            Err(Fail::Other { text, .. }) if text.ends_with("Invalid include parameter") => Ok(HashMap::new()),
            Err(e) => Err(self.general("Failed to retrieve run", e)),
        }
    }

    /// Waits until the run has left the queue, saying what it waits for.
    fn wait(&self, run: &str, what: &str) -> Result<Res, Stop> {
        let started = Instant::now();
        let mut said = started;
        for i in 0.. {
            backoff(i)?;
            let r = self.run(run)?;
            if !matches!(r.text("status"), "pending" | "confirmed") {
                if i == 0 && what == "plan" {
                    self.say(&format!("Waiting for the {what} to start...\n"));
                }
                if i > 0 {
                    println!();
                }
                return Ok(r);
            }
            if i > 0 && said.elapsed() <= Duration::from_secs(30) {
                continue;
            }
            said = Instant::now();
            let after = if i > 0 { format!(" ({} elapsed)", elapsed(started)) } else { String::new() };
            let ws = self.read(&format!("workspaces/{}", self.ws.id()), "Failed to retrieve workspace")?;
            let current = ws.related("current-run").first().cloned();
            if let (true, Some(c)) = (ws.flag("locked"), &current) {
                if self.run(c)?.text("status") == "pending" {
                    self.say(&format!("Waiting for the manually locked workspace to be unlocked...{after}"));
                    continue;
                }
            }
            if current.as_deref() != Some(run) {
                let list = self.conn.api.list(&format!("workspaces/{}/runs", self.ws.id())).map_err(|e| self.general("Failed to retrieve run list", e))?;
                let mine = list.iter().position(|x| x.id() == run);
                let mut ahead = 0;
                for item in list.iter().skip(mine.map_or(list.len(), |m| m + 1)) {
                    let status = item.text("status");
                    if finished(status) || (status == "planned" && self.kind == Kind::Plan) {
                        continue;
                    }
                    ahead += 1;
                    if current.as_deref() == Some(item.id()) {
                        break;
                    }
                }
                if ahead > 0 {
                    self.say(&format!("Waiting for {ahead} run(s) to finish before being queued...{after}"));
                    continue;
                }
            }
            let org = &self.cloud.set.organization;
            let queue = self.conn.api.list(&format!("organizations/{org}/runs/queue")).map_err(|e| self.general("Failed to retrieve queue", e))?;
            let position = queue.iter().find(|x| x.id() == run).map_or(0, |x| x.number("position-in-queue"));
            if position > 0 {
                let running = self.read(&format!("organizations/{org}/capacity"), "Failed to retrieve capacity")?.number("running");
                self.say(&format!("Waiting for {} queued run(s) to finish before starting...{after}", position - running));
                continue;
            }
            self.say(&format!("Waiting for the {what} to start...{after}"));
        }
        unreachable!()
    }

    /// Shows one line of a log, which may be a message in JSON form.
    fn line(&self, text: &str, planning: bool) {
        let Some(j) = Json::parse(text).ok().filter(|j| j.get("@message").is_some()) else { return println!("{text}") };
        let kind = j.get("type").and_then(Json::as_str).unwrap_or("");
        if planning && matches!(kind, "outputs" | "change_summary" | "planned_change") {
            return;
        }
        let message = j.get("@message").and_then(Json::as_str).unwrap_or("");
        match kind {
            "version" | "log" => {}
            "diagnostic" => {
                if let Some(d) = j.get("diagnostic") {
                    let get = |k: &str| d.get(k).and_then(Json::as_str).unwrap_or("");
                    let (summary, detail) = (get("summary").to_string(), get("detail").to_string());
                    self.s.show(vec![if get("severity") == "warning" { Diag::warning(summary, detail) } else { Diag::error(summary, detail) }]);
                }
            }
            "outputs" => {
                let outputs = j.get("outputs").map(Json::as_obj).unwrap_or(&[]);
                if !outputs.is_empty() {
                    self.say("[reset][bold][green]\nOutputs:\n[reset]");
                    for (name, o) in outputs {
                        let v = if o.get("sensitive").and_then(Json::as_bool).unwrap_or(false) { "<sensitive>".to_string() } else { super::hcl_value(&crate::value::Value::from_plain_json(o.get("value").unwrap_or(&Json::Null))) };
                        println!("{name} = {v}");
                    }
                }
            }
            "change_summary" => self.say(&format!("[reset][bold][green]\n{message}[reset]")),
            "apply_start" | "apply_complete" | "refresh_start" | "refresh_complete" => self.say(&format!("[reset][bold]{message}[reset]")),
            _ => println!("{message}"),
        }
    }

    fn stream(&self, url: &str, planning: bool, mut skip: u32) -> Result<(), Stop> {
        self.conn.api.log(url, &mut |l| {
            if skip > 0 {
                skip -= 1;
            } else {
                self.line(l, planning);
            }
        }).map_err(|e| self.general("Failed to read logs", e))?;
        if STOP.load(Ordering::Relaxed) {
            return Err(Stop::Interrupted);
        }
        Ok(())
    }

    fn plan_log(&self, a: &Args, run: &str) -> Result<(), Stop> {
        let r = self.run(run)?;
        let plan = r.related("plan").first().cloned().unwrap_or_default();
        let p = self.read(&format!("plans/{plan}"), "Failed to retrieve plan")?;
        self.stream(p.text("log-read-url"), true, 0)?;
        let r = self.run(run)?;
        let p = self.read(&format!("plans/{plan}"), "Failed to retrieve plan")?;
        let generate = a.get("generate-config-out").filter(|_| matches!(p.text("status"), "errored" | "finished") && p.flag("generated-configuration"));
        let shown = !matches!(r.text("status"), "errored" | "canceled" | "discarded");
        let structured = self.ws.flag("structured-run-output-enabled");
        if !(shown && structured) && generate.is_none() {
            return Ok(());
        }
        let raw = self.conn.api.fetch(&format!("{}plans/{plan}/json-output-redacted", self.conn.api.base), true).map_err(|e| self.general("Failed to read JSON plan", e))?;
        let json = Json::parse(&String::from_utf8_lossy(&raw)).map_err(|e| fail("Failed to decode JSON plan", e))?;
        if let Some(out) = generate {
            let list = match json.get("resource_changes") {
                Some(Json::Arr(l)) => l.as_slice(),
                _ => &[],
            };
            let made: Vec<(Option<String>, String)> = list.iter().filter_map(|c| {
                let change = c.get("change")?;
                let config = change.get("generated_config").and_then(Json::as_str)?;
                Some((change.get("importing").and_then(|i| i.get("id")).and_then(Json::as_str).map(String::from), config.to_string()))
            }).collect();
            if !made.is_empty() {
                crate::genconfig::check_target(out)?;
                crate::genconfig::write(out, &made)?;
            }
        }
        if shown && structured {
            let text = structured::render(self.s, &json, self.refresh_only, p.text("status") == "errored").map_err(|e| fail("Failed to decode JSON plan", e))?;
            print!("{text}");
        }
        Ok(())
    }

    fn cost(&self, run: &str) -> Result<(), Stop> {
        let r = self.run(run)?;
        let Some(id) = r.related("cost-estimate").first().cloned() else { return Ok(()) };
        let started = Instant::now();
        let mut said = started;
        for i in 0.. {
            backoff(i)?;
            let c = self.read(&format!("cost-estimates/{id}"), "Failed to retrieve cost estimate")?;
            let status = c.text("status");
            if status != "finished" && matches!(self.run(run)?.text("status"), "canceled" | "errored") {
                return Ok(());
            }
            if i == 0 {
                println!("\n{LINE}\n");
            }
            match status {
                "finished" => {
                    let delta = c.text("delta-monthly-cost");
                    let sign = if delta.starts_with('-') { "-" } else { "+" };
                    self.say("[bold]Cost Estimation:\n");
                    println!("Resources: {} of {} estimated", c.number("matched-resources-count"), c.number("resources-count"));
                    println!("           ${}/mo {sign}${}", c.text("proposed-monthly-cost"), delta.trim_start_matches('-'));
                    let checks = r.related("policy-checks");
                    if checks.is_empty() && r.flag("has-changes") && self.kind != Kind::Plan {
                        println!("\n{LINE}");
                    }
                    return Ok(());
                }
                "pending" | "queued" => {
                    if i == 0 || said.elapsed() > Duration::from_secs(30) {
                        said = Instant::now();
                        let after = if i > 0 { format!(" ({} elapsed)", elapsed(started)) } else { String::new() };
                        self.say("[bold]Cost Estimation:\n");
                        println!("Waiting for cost estimate to complete...{after}\n");
                    }
                }
                "skipped_due_to_targeting" => {
                    self.say("[bold]Cost Estimation:\n");
                    println!("Not available for this plan, because it was created with the -target option.\n\n{LINE}");
                    return Ok(());
                }
                "errored" => {
                    println!("Cost Estimation errored.\n\n\n{LINE}");
                    return Ok(());
                }
                "canceled" => return Err(Stop::Said(fail("Cost Estimation canceled.", ""))),
                other => return Err(Stop::Said(fail(&format!("Unknown or unexpected cost estimate state: {other}"), ""))),
            }
        }
        unreachable!()
    }

    /// Asks for a word of consent while watching for the same decision being
    /// made elsewhere. `Ok(false)` means it was made elsewhere.
    fn confirm(&self, run: &str, query: &str, detail: &str, word: &str) -> Result<bool, Stop> {
        let answer = self.s.ask(query, detail);
        if STOP.load(Ordering::Relaxed) {
            return Err(Stop::Interrupted);
        }
        let r = self.run(run)?;
        let status = r.text("status");
        let decided = match word {
            "override" => !matches!(status, "policy_override" | "post_plan_awaiting_decision"),
            _ => !r.can("actions", "is-confirmable"),
        };
        if decided {
            if status == "discarded" {
                return Err(Stop::Said(fail(if self.destroy { "Destroy discarded." } else { "Apply discarded." }, "")));
            }
            let how = if word == "override" { "overridden" } else { "approved" };
            self.say(&format!("[reset][yellow]{how} using the UI or API[reset]"));
            return Ok(false);
        }
        if answer.is_none() {
            return Err(Stop::Said(fail("Error asking approve: EOF", "")));
        }
        if answer.as_deref().map(str::trim) == Some(word) {
            return Ok(true);
        }
        if r.can("actions", "is-discardable") {
            self.conn.api.send("POST", &format!("runs/{run}/actions/discard"), None).map_err(|e| self.general(if self.destroy { "Failed to discard destroy" } else { "Failed to discard apply" }, e))?;
        }
        Err(Stop::Said(fail(if self.destroy { "Destroy discarded." } else { "Apply discarded." }, "")))
    }

    fn policies(&self, run: &str) -> Result<(), Stop> {
        let r = self.run(run)?;
        let checks = r.related("policy-checks");
        if checks.is_empty() {
            return Ok(());
        }
        println!("\n{LINE}\n");
        for (i, id) in checks.iter().enumerate() {
            let log = self.conn.api.fetch(&format!("{}policy-checks/{id}/output", self.conn.api.base), true).map_err(|e| self.general("Failed to retrieve policy check logs", e))?;
            let mut c = self.read(&format!("policy-checks/{id}"), "Failed to retrieve policy check")?;
            for n in 0..600 {
                if !matches!(c.text("status"), "pending" | "queued" | "unreachable") || matches!(self.run(run)?.text("status"), "canceled" | "errored") {
                    break;
                }
                backoff(n)?;
                c = self.read(&format!("policy-checks/{id}"), "Failed to retrieve policy check")?;
            }
            if matches!(c.text("status"), "pending" | "queued" | "unreachable") {
                continue;
            }
            let prefix = match c.text("scope") {
                "organization" => "Organization Policy Check".to_string(),
                "workspace" => "Workspace Policy Check".to_string(),
                other => format!("Unknown policy check ({other})"),
            };
            self.say(&format!("[bold]{prefix}:\n"));
            String::from_utf8_lossy(&log).lines().for_each(|l| self.say(l));
            match c.text("status") {
                "passes" => {
                    if (r.flag("has-changes") && self.kind != Kind::Plan) || i + 1 < checks.len() {
                        println!("\n{LINE}");
                    }
                }
                "errored" => return Err(Stop::Said(fail(&format!("{prefix} errored."), ""))),
                "hard_failed" => return Err(Stop::Said(fail(&format!("{prefix} hard failed."), ""))),
                "soft_failed" => {
                    let link = format!("\nTo view this run in the browser, visit:\n{}", self.url(run));
                    if self.kind == Kind::Plan || !c.can("actions", "is-overridable") || !c.can("permissions", "can-override") {
                        return Err(Stop::Said(fail(&format!("{prefix} soft failed."), link)));
                    }
                    let go = if self.auto {
                        true
                    } else if !self.s.input {
                        return Err(Stop::Said(fail("Cannot override soft failed policy checks when -input=false. Please open the run in the UI to override.", "")));
                    } else {
                        self.confirm(run, "\nDo you want to override the soft failed policy check?", "Only 'override' will be accepted to override.", "override")?
                    };
                    if go {
                        self.conn.api.send("POST", &format!("policy-checks/{id}/actions/override"), None).map_err(|e| self.general("Failed to override policy check.", e))?;
                    }
                    println!("{LINE}");
                }
                other => return Err(Stop::Said(fail(&format!("Unknown or unexpected policy state: {other}"), ""))),
            }
        }
        Ok(())
    }

    /// Follows the tasks and policy evaluations of one stage.
    fn stage(&self, run: &str, id: &str, title: &str) -> Result<(), Stop> {
        self.say(&format!("\n[bold]{title}:\n"));
        let started = Instant::now();
        let (mut results_done, mut policies_done) = (false, false);
        for i in 0.. {
            backoff(i + 10)?;
            let d = self.conn.api.get(&format!("task-stages/{id}?include=task_results,policy_evaluations")).map_err(|e| self.general("Failed to retrieve task stage", e))?;
            let status = d.one().text("status").to_string();
            if status == "pending" {
                continue;
            }
            if status == "unreachable" {
                return Ok(());
            }
            let terminal = matches!(status.as_str(), "passed" | "failed" | "canceled" | "errored");
            let results = d.included("task-results");
            let pending = results.iter().filter(|t| matches!(t.text("status"), "running" | "pending")).count();
            let passed = results.iter().filter(|t| t.text("status") == "passed").count();
            if !results.is_empty() && !results_done {
                if pending > 0 && !terminal {
                    println!("{pending} tasks still pending, {passed} passed, {} failed ... ({} elapsed)", results.len() - pending - passed, crate::core::go_duration(Duration::from_secs(started.elapsed().as_secs())));
                    continue;
                }
                results_done = true;
                self.results(&results, &status);
            }
            let evals = d.included("policy-evaluations");
            if !evals.is_empty() && !policies_done {
                if !terminal && evals.iter().any(|e| matches!(e.text("status"), "running" | "pending" | "queued")) {
                    continue;
                }
                policies_done = true;
                self.evaluations(&evals, &status)?;
            }
            return match status.as_str() {
                "running" => continue,
                "passed" => {
                    println!("{LINE}");
                    Ok(())
                }
                "awaiting_override" => {
                    println!("--------------------------------\n");
                    self.say("\u{2192}\u{2192} [bold]Override");
                    let go = if self.auto || !self.s.input { false } else { self.confirm(run, "\nDo you want to override the failed policies?", "Only 'override' will be accepted to override.", "override")? };
                    if go {
                        self.conn.api.send("POST", &format!("task-stages/{id}/actions/override"), None).map_err(|e| self.general("Failed to override policy check.", e))?;
                        continue;
                    }
                    println!("The run needs to be manually overridden or discarded.\n{}\n", self.url(run));
                    Ok(())
                }
                other => Err(Stop::Said(fail(&format!("Task Stage {other}."), ""))),
            };
        }
        unreachable!()
    }

    fn results(&self, results: &[Res], stage: &str) {
        let done: Vec<&Res> = results.iter().filter(|t| !matches!(t.text("status"), "running" | "pending")).collect();
        if done.is_empty() || results.iter().any(|t| t.text("status") == "unreachable") {
            println!("Skipping task results.");
            println!("\n{LINE}\n");
            return;
        }
        let passed = done.iter().filter(|t| t.text("status") == "passed").count();
        println!("All tasks completed! {passed} passed, {} failed", done.len() - passed);
        println!();
        let mandatory: Vec<&str> = done.iter().filter(|t| t.text("status") != "passed" && t.text("workspace-task-enforcement-level") == "mandatory").map(|t| t.text("task-name")).collect();
        let title = |s: &str| s.chars().next().map_or(String::new(), |c| c.to_uppercase().collect::<String>() + &s[c.len_utf8()..]);
        for t in &done {
            let status = title(t.text("status"));
            let status = if t.text("status") == "passed" { format!("[green]{status}") } else { format!("[red]{status} ({})", title(t.text("workspace-task-enforcement-level"))) };
            self.say(&format!("[reset]\u{2502} {} \u{2e3a}   {status}", t.text("task-name")));
            if !t.text("message").is_empty() {
                self.say(&format!("[reset]\u{2502} [dim]{}", t.text("message")));
            }
            if !t.text("url").is_empty() {
                self.say(&format!("[reset]\u{2502} [dim]Details: {}", t.text("url")));
            }
            self.say("[reset]\u{2502} ");
        }
        let overall = match mandatory.len() {
            0 if done.len() > passed => "[green]Passed with advisory failures",
            0 => "[green]Passed",
            1 => {
                self.say(&format!("[reset][bold][red]Error: [reset][bold]the run failed because the run task, {}, is required to succeed", mandatory[0]));
                "[red]Failed"
            }
            n => {
                self.say(&format!("[reset][bold][red]Error:[reset][bold]the run failed because {n} mandatory tasks are required to succeed"));
                "[red]Failed"
            }
        };
        self.say("[reset]\u{2502} ");
        self.say(&format!("[reset]\u{2502} [bold]Overall Result: {overall}"));
        if done.len() < results.len() {
            println!("Skipping {} pending task result(s) because task stage is {stage}.", results.len() - done.len());
        }
        println!("\n{LINE}\n");
    }

    fn evaluations(&self, evals: &[Res], stage: &str) -> Result<(), Stop> {
        println!("{LINE}\n");
        self.say("[bold]Policy Evaluations\n");
        if evals.iter().any(|e| e.text("status") == "unreachable") {
            println!("Skipping policy evaluation.");
            return Ok(());
        }
        for e in evals {
            let kind = if e.text("policy-kind") == "opa" { "OPA" } else { "Sentinel" };
            let count = |k: &str| e.attr("result-count").and_then(|c| c.get(k)).and_then(Json::as_i64).unwrap_or(0);
            let (result, message) = match e.text("status") {
                "passed" => (format!("[green]PASSED{}", if count("advisory-failed") > 0 { " (with advisory)" } else { "" }), format!("[dim] This result means that all {kind} policies passed and the protected behavior is allowed")),
                "running" | "pending" | "queued" => ("[dim]skipped".into(), format!("[dim] Pending policy evaluation skipped as task stage is {stage}.")),
                _ => ("[red]FAILED".into(), format!("[dim] This result means that one or more {kind} policies failed. More than likely, this was due to the discovery of violations by the main rule and other sub rules")),
            };
            println!("--------------------------------\n");
            self.say(&format!("[bold]{kind} Policy Evaluation\n"));
            self.say(&format!("[bold]\u{2192}\u{2192} Overall Result: {result}"));
            self.say(&message);
            println!("{} policies evaluated\n", count("advisory-failed") + count("mandatory-failed") + count("errored") + count("passed"));
            let sets = self.conn.api.list(&format!("policy-evaluations/{}/policy-set-outcomes", e.id())).map_err(|e| self.general("Failed to retrieve policy outcomes", e))?;
            for (i, set) in sets.iter().enumerate() {
                let outcomes = match set.attr("outcomes") {
                    Some(Json::Arr(a)) => a.clone(),
                    _ => Vec::new(),
                };
                self.say(&format!("\u{2192} Policy set {}: [bold]{} ({})", i + 1, set.text("policy-set-name"), outcomes.len()));
                for o in &outcomes {
                    let get = |k: &str| o.get(k).and_then(Json::as_str).unwrap_or("");
                    self.say(&format!("  \u{21b3} Policy name: [bold]{}", get("policy_name")));
                    match get("status") {
                        "passed" => self.say("     | [green][bold]\u{2713} Passed"),
                        "failed" if get("enforcement_level") == "advisory" => self.say("     | [blue][bold]\u{24be} Advisory"),
                        "failed" => self.say("     | [red][bold]\u{00d7} Failed"),
                        _ => {}
                    }
                    let description = get("description");
                    self.say(&format!("     | [dim]{}", if description.is_empty() { "No description available" } else { description }));
                }
            }
        }
        Ok(())
    }

    /// Creates a run and follows it until it has been planned.
    fn plan(&self, a: &Args, cfg: &Config) -> Result<String, Stop> {
        self.header();
        let out = a.get("out").is_some_and(|p| !p.is_empty());
        let cv = self.configuration(Some((self.kind == Kind::Plan && !out, out)))?;
        let run = self.create(a, cfg, &cv)?.id().to_string();
        self.say(&format!("[reset][yellow]To view this run in a browser, visit:[reset]\n[reset][yellow]{}[reset]\n", self.url(&run)));
        self.follow(a, &run).map(|_| run.clone()).map_err(|e| {
            if matches!(e, Stop::Interrupted) {
                self.cancel(&run);
            }
            e
        })
    }

    fn follow(&self, a: &Args, run: &str) -> Result<(), Stop> {
        self.warnings(run)?;
        let stages = self.stages(run)?;
        if let Some(id) = stages.get("pre_plan") {
            self.stage(run, id, "Pre-plan Tasks")?;
        }
        self.wait(run, "plan")?;
        self.plan_log(a, run)?;
        if let Some(id) = stages.get("post_plan") {
            self.stage(run, id, "Post-plan Tasks")?;
        }
        self.cost(run)?;
        self.policies(run)
    }

    fn cancel(&self, run: &str) {
        STOP.store(false, Ordering::Relaxed);
        let Ok(r) = self.run(run) else { return };
        if !r.can("actions", "is-cancelable") {
            return;
        }
        if !self.auto {
            if self.s.ask("\nDo you want to cancel the remote operation?", "Only 'yes' will be accepted to cancel.").as_deref().map(str::trim) != Some("yes") {
                self.say("[reset][red]The remote operation was not cancelled.[reset]");
                return;
            }
        } else {
            println!();
        }
        match self.conn.api.send("POST", &format!("runs/{run}/actions/cancel"), None) {
            Ok(_) => self.say("[reset][red]The remote operation was successfully cancelled.[reset]"),
            Err(e) => {
                self.s.show(self.general("Failed to cancel run", e));
            }
        }
    }

    fn apply(&self, run: &str, saved: bool) -> Result<(), Stop> {
        let r = self.run(run)?;
        if !r.flag("has-changes") || matches!(r.text("status"), "canceled" | "errored") {
            return Ok(());
        }
        if !self.auto && !r.can("actions", "is-confirmable") {
            return Ok(());
        }
        let mut approved_elsewhere = false;
        if !self.auto {
            // The `remote` backend asks all the same and finds no answer.
            if !self.s.input && self.cloud.set.cloud {
                return Err(Stop::Said(fail("Cannot confirm apply due to -input=false. Please handle run confirmation in the UI.", "")));
            }
            let name = self.ws.text("name");
            let (query, detail) = if self.destroy {
                (format!("\nDo you really want to destroy all resources in workspace \"{name}\"?"), "Terraform will destroy all your managed infrastructure, as shown above.\nThere is no undo. Only 'yes' will be accepted to confirm.")
            } else {
                (format!("\nDo you want to perform these actions in workspace \"{name}\"?"), "Terraform will perform the actions described above.\nOnly 'yes' will be accepted to approve.")
            };
            approved_elsewhere = !self.confirm(run, &query, detail, "yes")?;
        } else if !saved {
            println!();
        }
        if (!self.auto || saved) && !approved_elsewhere {
            self.conn.api.send("POST", &format!("runs/{run}/actions/apply"), None).map_err(|e| self.general("Failed to approve the apply command", e))?;
        }
        let stages = self.stages(run)?;
        if let Some(id) = stages.get("pre_apply") {
            self.stage(run, id, "Pre-apply Tasks")?;
        }
        let r = self.wait(run, "apply")?;
        let apply = r.related("apply").first().cloned().unwrap_or_default();
        let a = self.read(&format!("applies/{apply}"), "Failed to retrieve apply")?;
        // The first lines repeat what the plan already said.
        self.stream(a.text("log-read-url"), false, 3)
    }

    /// Whether the run ended well, waiting for it to settle.
    fn outcome(&self, run: &str) -> Result<(bool, bool), Diags> {
        let r = self.run(run)?;
        Ok((matches!(r.text("status"), "canceled" | "errored"), r.flag("has-changes")))
    }
}

fn check(op: &Op, a: &Args, has_config: bool, saved_local: bool) -> Result<(), Diags> {
    if !op.cloud.set.cloud {
        return check_remote(op, a, has_config);
    }
    let app = &op.conn.app;
    let mut bad = Diags::new();
    let vcs = op.ws.attr("vcs-repo").is_some();
    if op.kind == Kind::Plan {
        if !op.ws.can("permissions", "can-queue-run") {
            return Err(fail("Insufficient rights to generate a plan", "The provided credentials have insufficient rights to generate a plan. In order to generate plans, at least plan permissions on the workspace are required."));
        }
        if vcs && a.get("out").is_some_and(|p| !p.is_empty()) {
            return Err(fail("Saved plans not allowed for workspaces with a VCS connection", "A workspace that is connected to a VCS requires the VCS-driven workflow to ensure that the VCS remains the single source of truth."));
        }
    } else {
        if !op.ws.can("permissions", "can-update") && !op.ws.can("permissions", "can-queue-apply") {
            return Err(fail("Insufficient rights to apply changes", "The provided credentials have insufficient rights to apply changes. In order to apply changes at least write permissions on the workspace are required."));
        }
        if vcs {
            return Err(fail("Apply not allowed for workspaces with a VCS connection", "A workspace that is connected to a VCS requires the VCS-driven workflow to ensure that the VCS remains the single source of truth."));
        }
    }
    if a.get("parallelism").is_some_and(|p| p != "10") {
        bad.push(Diag::error("Custom parallelism values are currently not supported", format!("{app} does not support setting a custom parallelism value at this time.")));
    }
    if saved_local {
        bad.push(Diag::error("Applying a saved local plan is not supported", format!("{app} can apply a saved cloud plan, or create a new plan when configuration is present. It cannot apply a saved local plan.")));
    }
    if !has_config && !op.destroy {
        let (verb, rest) = if op.kind == Kind::Plan {
            ("Plan", "please run plan with the \"-destroy\" flag or create a single empty configuration file. Otherwise, please create a Terraform configuration file in the path being executed and try again.")
        } else {
            ("Apply", "please run 'terraform destroy' which does not require any configuration files.")
        };
        bad.push(Diag::error("No configuration files found", format!("{verb} requires configuration to be present. {verb}ning without a configuration would mark everything for destruction, which is normally not what is desired. If you would like to destroy everything, {rest}")));
    }
    if a.get("state").is_some() || a.get("state-out").is_some() || a.get("backup").is_some() {
        bad.push(Diag::error("Command line option not supported", format!("{app} does not support the -state, -state-out and -backup options.")));
    }
    if bad.is_empty() { Ok(()) } else { Err(bad) }
}

/// What the older `remote` backend refuses.
fn check_remote(op: &Op, a: &Args, has_config: bool) -> Result<(), Diags> {
    if op.kind == Kind::Refresh {
        return Err(fail("error starting operation: \n\nThe \"refresh\" operation is not supported when using the \"remote\" backend. Use \"terraform apply -refresh-only\" instead.", ""));
    }
    let plan = op.kind == Kind::Plan;
    let vcs = op.ws.attr("vcs-repo").is_some();
    if plan && !op.ws.can("permissions", "can-queue-run") {
        return Err(fail("Insufficient rights to generate a plan", "The provided credentials have insufficient rights to generate a plan. In order to generate plans, at least plan permissions on the workspace are required."));
    }
    if !plan && !op.ws.can("permissions", "can-update") && !op.ws.can("permissions", "can-queue-apply") {
        return Err(fail("Insufficient rights to apply changes", "The provided credentials have insufficient rights to apply changes. In order to apply changes at least write permissions on the workspace are required."));
    }
    if !plan && vcs {
        return Err(fail("Apply not allowed for workspaces with a VCS connection", "A workspace that is connected to a VCS requires the VCS-driven workflow to ensure that the VCS remains the single source of truth."));
    }
    let mut bad = Diags::new();
    let mut refuse = |summary: &str, detail: String| bad.push(Diag::error(summary, detail));
    let given = |k: &str| a.get(k).is_some_and(|v| !v.is_empty());
    if a.get("parallelism").is_some_and(|p| p != "10") {
        refuse("Custom parallelism values are currently not supported", "The \"remote\" backend does not support setting a custom parallelism value at this time.".into());
    }
    if !plan && a.pos.first().is_some() {
        refuse("Applying a saved plan is currently not supported", "The \"remote\" backend currently requires configuration to be present and does not accept an existing saved plan as an argument at this time.".into());
    }
    if plan && given("out") {
        refuse("Saving a generated plan is currently not supported", "The \"remote\" backend does not support saving the generated execution plan locally at this time.".into());
    }
    if plan && given("generate-config-out") {
        refuse("Generating configuration is not currently supported", "The \"remote\" backend does not currently support generating resource configuration as part of a plan.".into());
    }
    if given("var") || given("var-file") {
        let set = &op.cloud.set;
        refuse("Run variables are currently not supported", format!("The \"remote\" backend does not support setting run variables at this time. Currently the only to way to pass variables to the remote backend is by creating a '*.auto.tfvars' variables file. This file will automatically be loaded by the \"remote\" backend when the workspace is configured to use Terraform v0.10.0 or later.\n\nAdditionally you can also set variables on the workspace in the web UI:\nhttps://{}/app/{}/{}/variables", set.hostname, set.organization, op.ws.text("name")));
    }
    if !has_config && !op.destroy {
        refuse("No configuration files found", "Plan requires configuration to be present. Planning without a configuration would mark everything for destruction, which is normally not what is desired. If you would like to destroy everything, please run plan with the \"-destroy\" flag or create a single empty configuration file. Otherwise, please create a Terraform configuration file in the path being executed and try again.".into());
    }
    if bad.is_empty() { Ok(()) } else { Err(bad) }
}

/// Runs `plan`, `apply`, `destroy` or `refresh` on the server. `saved` is the
/// ID of a run whose plan was saved earlier.
pub fn operate(s: &Session, a: &Args, cloud: &Cloud, cfg: &Config, ws: &str, kind: Kind, saved: Option<(String, String)>, saved_local: bool) -> Result<i32, Diags> {
    let conn = cloud.conn().map_err(super::diags)?;
    let name = cloud.remote_name(ws).map_err(super::diags)?;
    let workspace = cloud.fetch(&name).map_err(super::diags)?;
    let destroy = kind == Kind::Destroy || a.on("destroy", false);
    let refresh_only = kind == Kind::Refresh || a.on("refresh-only", false);
    // Applying a saved plan is the approval of it.
    let auto = kind == Kind::Refresh || saved.is_some() || a.on("auto-approve", false) || a.on("force", false);
    let op = Op { s, cloud, conn, ws: workspace, kind, auto, destroy, refresh_only, query_failed: Default::default() };
    check(&op, a, std::fs::read_dir(".").is_ok_and(|d| d.flatten().any(|f| { let n = f.file_name().to_string_lossy().into_owned(); n.ends_with(".tf") || n.ends_with(".tf.json") })), saved_local)?;
    if kind == Kind::Refresh && cloud.set.cloud {
        op.say("[bold][yellow]Proceeding with 'terraform apply -refresh-only -auto-approve'.[reset]\n");
    }
    let result = (|| -> Result<(bool, bool), Stop> {
        let run = match &saved {
            Some((host, id)) => {
                if *host != cloud.set.hostname {
                    return Err(Stop::Said(fail("Saved plan is for a different hostname", format!("The given saved plan refers to a run on {host}, but the currently configured {} instance is {}.", conn.app, cloud.set.hostname))));
                }
                let r = op.run(id)?;
                if r.related("workspace").first().is_some_and(|w| w != op.ws.id()) {
                    return Err(Stop::Said(fail("Saved plan is for a different workspace", format!("The given saved plan does not refer to a run in the current workspace ({}/{name}), so it cannot currently be applied. For more details, view this run in a browser at:\n{}", cloud.set.organization, op.url(id)))));
                }
                if !r.can("actions", "is-confirmable") {
                    return Err(Stop::Said(unusable(r.text("status"), &op.url(id), &conn.app)));
                }
                op.say(&format!("[reset][yellow]Running apply in {}. Output will stream here. Pressing Ctrl-C\nwill stop streaming the logs, but will not stop the apply running remotely.[reset]\n\nPreparing the remote apply...", conn.app));
                op.say(&format!("[reset][yellow]To view this run in a browser, visit:[reset]\n[reset][yellow]{}[reset]\n", op.url(id)));
                id.clone()
            }
            None => op.plan(a, cfg)?,
        };
        if kind != Kind::Plan {
            op.apply(&run, saved.is_some())?;
        }
        let out = op.outcome(&run)?;
        if kind == Kind::Plan && cloud.set.cloud && !out.0 && !s.automation {
            println!("\n{}", crate::view::rule(s.color, s.width));
        }
        if let (Kind::Plan, Some(p)) = (kind, a.get("out").filter(|p| !p.is_empty())) {
            let bookmark = obj([("remote_plan_format", Json::int(1)), ("run_id", Json::str(run.clone())), ("hostname", Json::str(cloud.set.hostname.clone()))]);
            std::fs::write(p, bookmark.compact()).map_err(|e| fail("Failed to write plan file", format!("The plan file could not be written: {e}.")))?;
            println!("\nSaved the plan to: {p}\n\nTo perform exactly these actions, run the following command to apply:\n    terraform apply {}", go_quote(p));
        }
        if kind == Kind::Plan && cloud.set.cloud && !out.0 && !s.automation && a.get("out").is_none_or(str::is_empty) {
            println!("\n{}", crate::render::wrap("Note: You didn't use the -out option to save this plan, so Terraform can't guarantee to take exactly these actions if you run \"terraform apply\" now.", s.width - 1));
        }
        Ok(out)
    })();
    match result {
        Ok((bad, changes)) => Ok(if bad { 1 } else if changes && kind == Kind::Plan && a.on("detailed-exitcode", false) { 2 } else { 0 }),
        Err(Stop::Said(d)) => Err(d),
        Err(Stop::Interrupted) => Ok(1),
    }
}

fn unusable(status: &str, url: &str, app: &str) -> Diags {
    let (summary, reason) = match status {
        "applied" => ("Saved plan is already applied", "The given plan file was already successfully applied, and cannot be applied again.".to_string()),
        "applying" | "apply_queued" | "confirmed" => ("Saved plan is already confirmed", "The given plan file is already being applied, and cannot be applied again.".into()),
        "canceled" => ("Saved plan is canceled", format!("The given plan file can no longer be applied because the run was canceled via the {app} UI or API.")),
        "discarded" => ("Saved plan is discarded", format!("The given plan file can no longer be applied; either another run was applied first, or a user discarded it via the {app} UI or API.")),
        "errored" => ("Saved plan is errored", "The given plan file refers to a plan that had errors and did not complete successfully. It cannot be applied.".into()),
        "planned_and_finished" => ("Saved plan has no changes", "The given plan file contains no changes, so it cannot be applied.".into()),
        "policy_override" => ("Saved plan requires policy override", "The given plan file has soft policy failures, and cannot be applied until a user with appropriate permissions overrides the policy check.".into()),
        _ => ("Saved plan cannot be applied", format!("{app} cannot apply the given plan file. This may mean the plan and checks have not yet completed, or may indicate another problem.")),
    };
    fail(summary, format!("{reason} For more details, view this run in a browser at:\n{url}"))
}

/// Reads a file written by `plan -out` against the server, giving the host and
/// run it names.
pub fn bookmark(path: &str) -> Option<(String, String)> {
    let text = std::fs::read_to_string(path).ok()?;
    let j = Json::parse(&text).ok()?;
    j.get("remote_plan_format")?;
    Some((j.get("hostname")?.as_str()?.to_string(), j.get("run_id")?.as_str()?.to_string()))
}

/// `show` for a saved cloud plan.
pub fn show(s: &Session, cloud: &Cloud, run: &(String, String), json: bool) -> Result<i32, Diags> {
    let unread = |e: String| fail("Couldn't show cloud plan", format!("Plan read error: {e}"));
    let conn = cloud.conn().map_err(super::diags)?;
    let (host, id) = run;
    if *host != cloud.set.hostname {
        return Err(unread(format!("hostname for run ({host}) does not match the configured cloud integration ({})", cloud.set.hostname)));
    }
    let r = conn.api.get(&format!("runs/{id}?include=plan,workspace")).map_err(|e| match e {
        Fail::NotFound => unread(format!("couldn't read information for cloud run {id}; make sure you've run `terraform login` and that you have permission to view the run")),
        e => unread(format!("couldn't read information for cloud run {id}: {e}")),
    })?;
    let run = r.one();
    let plan = r.included("plans").into_iter().next().ok_or_else(|| unread("the run has no plan".into()))?;
    if !matches!(plan.text("status"), "errored" | "finished") {
        return Err(unread(format!("can't display a cloud plan that is currently {}", plan.text("status"))));
    }
    let name = if json { "json-output" } else { "json-output-redacted" };
    let raw = conn.api.fetch(&format!("{}plans/{}/{name}", conn.api.base, plan.id()), true).map_err(|e| match e {
        Fail::NotFound if json => unread(format!("couldn't read unredacted JSON plan data for cloud run {id}; make sure you've run `terraform login` and that you have admin permissions on the workspace")),
        e => unread(format!("couldn't read plan data for cloud run {id}: {e}")),
    })?;
    let raw = String::from_utf8_lossy(&raw).into_owned();
    if json {
        println!("{}", raw.trim_end());
        return Ok(0);
    }
    let workspace = r.included("workspaces").into_iter().next();
    let ws_name = workspace.as_ref().map_or("", |w| w.text("name")).to_string();
    let say = |t: &str| println!("{}", crate::render::color(t, s.color));
    say(&format!("[reset][yellow]To view this run in a browser, visit:[reset]\n[reset][yellow]https://{}/app/{}/{ws_name}/runs/{id}[reset]", cloud.set.hostname, cloud.set.organization));
    let plan_json = Json::parse(&raw).map_err(|e| fail("Couldn't show plan", e))?;
    print!("{}", structured::render(s, &plan_json, run.flag("refresh-only"), plan.text("status") == "errored").map_err(|e| fail("Couldn't show plan", e))?);
    let confirmable = run.can("actions", "is-confirmable");
    let locked = workspace.is_some_and(|w| w.flag("locked"));
    println!();
    say(&format!("[reset][{}]Run status: {} ({})[reset]", if confirmable { "green" } else { "red" }, run.text("status").replace('_', " "), if confirmable { "confirmable" } else { "not confirmable" }));
    say(&format!("[{}]Workspace is {}[reset]", if locked { "red" } else { "green" }, if locked { "locked" } else { "unlocked" }));
    Ok(0)
}

/// One evaluated resource in the server's policy summary.
fn policy_identity(j: &Json) -> String {
    let parts: Vec<String> = j.get("identity").map(Json::as_obj).unwrap_or(&[]).iter().map(|(k, v)| format!("{k}={}", v.as_str().unwrap_or(""))).collect::<std::collections::BTreeSet<_>>().into_iter().collect();
    if parts.is_empty() { "<unknown identity>".into() } else { parts.join(", ") }
}

fn items<'a>(j: &'a Json, k: &str) -> &'a [Json] {
    j.get(k).map(Json::as_arr).unwrap_or(&[])
}

fn word<'a>(j: &'a Json, k: &str) -> &'a str {
    j.get(k).and_then(Json::as_str).unwrap_or("")
}

/// Whether a `policy_query_summary` record is complete enough to show.
fn summary_ok(j: &Json) -> bool {
    let result = |r: &str| matches!(r, "pass" | "fail" | "unknown" | "error");
    let named = |p: &Json| !word(p, "policy_name").trim().is_empty();
    let list = |j: &Json, k: &str| matches!(j.get(k), Some(Json::Arr(_)));
    list(j, "results") && list(j, "passed_policies") && !word(j, "list_block_address").trim().is_empty()
        && (result(word(j, "overall_result")) || word(j, "overall_result") == "n/a")
        && items(j, "results").iter().all(|r| {
            let overall = word(r, "result");
            !word(r, "target_address").trim().is_empty() && list(r, "policies")
                && (result(overall) || (overall == "n/a" && items(r, "policies").is_empty()))
                && items(r, "policies").iter().all(|p| p.get("policy_metadata").is_some_and(named) && result(word(p, "result")))
        })
        && items(j, "passed_policies").iter().all(named)
}

fn policy_summaries(mut all: Vec<Json>, color: bool) -> String {
    all.sort_by(|a, b| word(a, "list_block_address").cmp(word(b, "list_block_address")));
    let key = |m: &Json| (word(m, "policy_name").to_string(), word(m, "policy_set_path").to_string(), word(m, "policy_set_name").to_string());
    let mut policies = std::collections::BTreeSet::new();
    let (mut failed, mut passed, mut unknown, mut errored) = (0, 0, 0, 0);
    for s in &all {
        policies.extend(items(s, "passed_policies").iter().map(key));
        for r in items(s, "results") {
            policies.extend(items(r, "policies").iter().filter_map(|p| p.get("policy_metadata")).map(key));
            match word(r, "result") {
                "fail" => failed += 1,
                "pass" if !items(r, "policies").is_empty() => passed += 1,
                "unknown" => unknown += 1,
                "error" => errored += 1,
                _ => {}
            }
        }
    }
    let label = |r: &str| match r {
        "pass" => "Passed".to_string(),
        "fail" => crate::render::color("[red]Failed[reset]", color),
        "error" => "Error".to_string(),
        "n/a" => "N/A".to_string(),
        _ => "Unknown".to_string(),
    };
    let mut out = format!("Evaluated {} policies.", policies.len());
    for p in &policies {
        out += &format!("\n{}", p.0);
    }
    for s in &all {
        let mut block = format!("Policy results for {} - {}\n", word(s, "list_block_address"), label(word(s, "overall_result")));
        let results = items(s, "results");
        let width = results.iter().map(|r| policy_identity(r).len()).max().unwrap_or(0);
        for r in results {
            let status = if word(r, "result") == "pass" && items(r, "policies").is_empty() { "N/A".to_string() } else { label(word(r, "result")) };
            block += &format!("  {:<width$}  {status}\n", policy_identity(r));
            for p in items(r, "policies").iter().filter(|p| matches!(word(p, "result"), "fail" | "error")) {
                let meta = p.get("policy_metadata").unwrap_or(&Json::Null);
                for d in items(p, "diagnostics") {
                    block += &format!("    - {}: {} ({})\n", word(meta, "policy_name"), word(d, "summary"), word(meta, "enforcement_level"));
                }
            }
        }
        out += &format!("\n\n{}", block.trim_end_matches('\n'));
    }
    out + &format!("\n\nSummary: {failed} failed, {passed} passed, {unknown} unknown, {errored} errored")
}

/// Runs `query` on the server.
pub fn query(s: &Session, a: &Args, cloud: &Cloud, cfg: &Config, ws: &str) -> Result<i32, Diags> {
    let conn = cloud.conn().map_err(super::diags)?;
    let name = cloud.remote_name(ws).map_err(super::diags)?;
    let workspace = cloud.fetch(&name).map_err(super::diags)?;
    let generate = a.get("generate-config-out").filter(|p| !p.is_empty());
    if let Some(p) = generate {
        crate::genconfig::check_target(p)?;
    }
    let op = Op { s, cloud, conn, ws: workspace, kind: Kind::Plan, auto: false, destroy: false, refresh_only: false, query_failed: Default::default() };
    let result = (|| -> Result<(), Stop> {
        op.say(&format!("[reset][yellow]Running query in {}. Output will stream here. Pressing Ctrl-C\nwill stop streaming the logs, but will not stop the query running remotely.[reset]\n\nPreparing the remote query run...\n", op.conn.app));
        let cv = op.configuration(None)?;
        let mut attrs = vec![("source", Json::str("tfe-api")), ("generate-config-out", Json::Bool(generate.is_some()))];
        let vars = op.variables(cfg)?;
        if !vars.is_empty() {
            attrs.push(("variables", Json::Arr(vars)));
        }
        if a.all("policies").next().is_some() {
            attrs.push(("policy-paths", Json::Arr(a.all("policies").map(Json::str).collect())));
        }
        let d = document("queries", attrs, vec![("configuration-version", "configuration-versions", &cv), ("workspace", "workspaces", op.ws.id())]);
        let id = op.conn.api.call("POST", "queries", Some(&d)).map_err(|e| op.general("Failed to create query run", e))?.one().id().to_string();
        op.say(&format!("[reset][yellow]To view this query run in a browser, visit:[reset]\n[reset][yellow]https://{}/app/{}/{}/search/{id}[reset]\n", cloud.set.hostname, cloud.set.organization, name));
        let followed = op.follow_query(&id, generate);
        if matches!(followed, Err(Stop::Interrupted)) {
            op.cancel_query(&id);
        }
        followed
    })();
    match result {
        Ok(()) => Ok(i32::from(op.query_failed.get())),
        Err(Stop::Said(d)) => Err(d),
        Err(Stop::Interrupted) => Ok(1),
    }
}

impl Op<'_> {
    fn query_run(&self, id: &str) -> Result<Res, Diags> {
        self.read(&format!("queries/{id}"), "Failed to retrieve run")
    }

    fn follow_query(&self, id: &str, generate: Option<&str>) -> Result<(), Stop> {
        let started = Instant::now();
        let mut said = started;
        let mut run = None;
        for i in 0.. {
            backoff(i)?;
            let r = self.query_run(id)?;
            if r.text("status") != "pending" {
                if i == 0 {
                    self.say("Waiting for the query run to start...\n");
                } else {
                    println!();
                }
                run = Some(r);
                break;
            }
            if i == 0 || said.elapsed() > Duration::from_secs(30) {
                said = Instant::now();
                let after = if i > 0 { format!(" ({} elapsed)", elapsed(started)) } else { String::new() };
                self.say(&format!("Waiting for the query run to start...{after}"));
            }
        }
        let url = run.map(|r| r.text("log-read-url").to_string()).unwrap_or_default();
        if url.is_empty() {
            return Err(Stop::Said(fail("Failed to read logs", format!("query {id} does not have a log URL"))));
        }
        let over = || self.query_run(id).map_or(true, |r| matches!(r.text("status"), "canceled" | "errored" | "finished"));
        let mut found: Vec<(String, Vec<(String, String)>)> = Vec::new();
        let mut configs: Vec<(String, String)> = Vec::new();
        let mut summaries = Vec::new();
        self.conn.api.log_until(&url, &over, &mut |line| {
            let Some(j) = Json::parse(line).ok().filter(|j| matches!(j, Json::Obj(_))) else { return println!("{line}") };
            let slot = |found: &mut Vec<(String, Vec<(String, String)>)>, addr: &str| found.iter().position(|f| f.0 == addr).unwrap_or_else(|| {
                found.push((addr.to_string(), Vec::new()));
                found.len() - 1
            });
            match word(&j, "type") {
                "policy_query_summary" if summary_ok(&j) => summaries.push(j),
                "policy_query_summary" => {}
                "list_start" => {
                    if let Some(x) = j.get("list_start") {
                        let at = slot(&mut found, word(x, "address"));
                        found[at].1.clear();
                    }
                }
                "list_resource_found" => {
                    if let Some(x) = j.get("list_resource_found") {
                        let addr = word(x, "address");
                        let identity = crate::imports::object_text(&crate::value::Value::from_plain_json(x.get("identity").unwrap_or(&Json::Null)));
                        let at = slot(&mut found, addr);
                        found[at].1.push((identity, word(x, "display_name").to_string()));
                        if generate.is_some() {
                            let text = format!("{}\n{}\n\n", word(x, "config"), word(x, "import_config"));
                            match configs.iter_mut().find(|c| c.0 == addr) {
                                Some(c) => c.1 += &text,
                                None => configs.push((addr.to_string(), text)),
                            }
                        }
                    }
                }
                "list_complete" => {
                    if let Some(x) = j.get("list_complete") {
                        let addr = word(x, "address");
                        let at = slot(&mut found, addr);
                        let width = found[at].1.iter().map(|r| r.0.len()).max().unwrap_or(0);
                        let text: String = found[at].1.iter().map(|(i, n)| format!("{addr}   {i:<width$}   {n}\n")).collect();
                        if !text.is_empty() {
                            println!("{text}");
                        }
                    }
                }
                _ => super::test::render(self.s, line),
            }
        }).map_err(|e| self.general("Failed to read logs", e))?;
        if STOP.load(Ordering::Relaxed) {
            return Err(Stop::Interrupted);
        }
        if !summaries.is_empty() {
            println!("\n{}", policy_summaries(summaries, self.s.color));
        }
        if let Some(out) = generate.filter(|_| !configs.is_empty()) {
            crate::genconfig::check_target(out)?;
            let made: Vec<(Option<String>, String)> = configs.into_iter().map(|c| (None, c.1)).collect();
            crate::genconfig::write(out, &made)?;
        }
        let r = self.query_run(id)?;
        self.query_failed.set(matches!(r.text("status"), "canceled" | "errored"));
        Ok(())
    }

    fn cancel_query(&self, id: &str) {
        STOP.store(false, Ordering::Relaxed);
        if self.s.ask("\nDo you want to cancel the remote operation?", "Only 'yes' will be accepted to cancel.").as_deref().map(str::trim) != Some("yes") {
            self.say("[reset][red]The remote operation was not cancelled.[reset]");
            return;
        }
        match self.conn.api.send("POST", &format!("queries/{id}/actions/cancel"), None) {
            Ok(_) => self.say("[reset][red]The remote operation was successfully cancelled.[reset]"),
            Err(e) => {
                self.s.show(self.general("Failed to cancel query run", e));
            }
        }
    }
}
