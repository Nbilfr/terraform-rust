//! `terraform test`: runs test files and cleans up what they made.

use crate::analysis::Checked;
use crate::config::{local_provider, Config, Module, ProviderConf, ResKey};
use crate::core::{lock, Core, Opts, STOP};
use crate::diag::{has_errors, Diag, Diags};
use crate::graph::ProvKey;
use crate::hcl::{Expr, Step};
use crate::json::Json;
use crate::mock::{Fill, Mock, Mocks, Names, Outcome, Overriding};
use crate::modules::Manifest;
use crate::plan;
use crate::registry::ProviderAddr;
use crate::render::color;
use crate::session::{Args, RawVars, Session};
use crate::state::{Addr, Key, State};
use crate::suite::{self, File, Override, Run};
use crate::ui::{emit, obj};
use crate::value::{go_quote, Str, Type, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::sync::atomic::Ordering;
use std::sync::Arc;
use std::time::Instant;

/// What became of one run block.
struct RunResult {
    status: Outcome,
    diags: Diags,
    /// The plan or state, when asked for.
    shown: Option<Shown>,
    started: Option<(i64, f64)>,
}

enum Shown {
    Text(String),
    Plan(Json),
    State(Json),
}

struct FileResult {
    status: Outcome,
    diags: Diags,
    runs: Vec<RunResult>,
}

impl FileResult {
    fn note(&mut self, s: Outcome) {
        self.status = self.status.max(s);
    }
}

// ---- Output ----

struct View<'a> {
    s: &'a Session,
}

fn word(s: Outcome) -> &'static str {
    if s == Outcome::Error { "fail" } else { s.name() }
}

fn s_if(n: usize) -> &'static str {
    if n == 1 { "" } else { "s" }
}

fn counts(files: &[(&File, FileResult)]) -> [usize; 5] {
    let mut n = [0; 5];
    files.iter().flat_map(|f| &f.1.runs).for_each(|r| n[r.status as usize] += 1);
    n
}

impl View<'_> {
    fn painted(&self, s: Outcome) -> String {
        let c = match s {
            Outcome::Pass => "green",
            Outcome::Fail | Outcome::Error => "red",
            _ => "light_gray",
        };
        color(&format!("[{c}]{}[reset]", word(s)), self.s.color)
    }

    fn event(&self, level: &str, msg: &str, ty: &str, body: Vec<(&str, Json)>, file: &str, run: Option<&str>) {
        let mut p = vec![(ty, obj(body)), ("@testfile", Json::str(file))];
        p.extend(run.map(|r| ("@testrun", Json::str(r))));
        emit(level, msg, ty, p);
    }

    fn diags(&self, d: &[Diag], file: &str, run: Option<&str>) {
        if !crate::ui::json() {
            self.s.show(d.to_vec());
            return;
        }
        for d in crate::diag::consolidate(d.to_vec()) {
            let mut p = vec![("diagnostic", crate::jsonout::diag(&d)), ("@testfile", Json::str(file))];
            p.extend(run.map(|r| ("@testrun", Json::str(r))));
            let (level, word) = if d.error { ("error", "Error") } else { ("warn", "Warning") };
            emit(level, &format!("{word}: {}", d.summary), "diagnostic", p);
        }
    }

    fn found(&self, files: &[&File]) {
        if !crate::ui::json() {
            return;
        }
        let runs: usize = files.iter().map(|f| f.runs.len()).sum();
        let list = files.iter().map(|f| {
            let names: Vec<Json> = f.runs.iter().map(|r| Json::str(&*r.name)).collect();
            (f.name.clone(), if names.is_empty() { Json::Null } else { Json::Arr(names) })
        }).collect();
        let msg = format!("Found {} file{} and {runs} run block{}", files.len(), s_if(files.len()), s_if(runs));
        emit("info", &msg, "test_abstract", vec![("test_abstract", Json::Obj(list))]);
    }

    /// A step of a file: "starting" or "teardown".
    fn file(&self, f: &File, step: &str) {
        let text = if step == "starting" { "in progress" } else { "tearing down" };
        if crate::ui::json() {
            return self.event("info", &format!("{}... {text}", f.name), "test_file", vec![("path", Json::str(&f.name)), ("progress", Json::str(step))], &f.name, None);
        }
        println!("{}... {}", f.name, color(&format!("[light_gray]{text}[reset]"), self.s.color));
    }

    fn file_done(&self, f: &File, r: &FileResult) {
        if crate::ui::json() {
            let body = vec![("path", Json::str(&f.name)), ("progress", Json::str("complete")), ("status", Json::str(r.status.name()))];
            self.event("info", &format!("{}... {}", f.name, word(r.status)), "test_file", body, &f.name, None);
        } else {
            println!("{}... {}", f.name, self.painted(r.status));
        }
        self.diags(&r.diags, &f.name, None);
    }

    /// A step of a run, which only machine-readable output mentions.
    fn run(&self, f: &File, r: &Run, step: &str) {
        if crate::ui::json() {
            let text = if step == "starting" { "in progress" } else { "tearing down" };
            let body = vec![("path", Json::str(&f.name)), ("run", Json::str(&*r.name)), ("progress", Json::str(step)), ("elapsed", Json::int(0))];
            self.event("info", &format!("  {}... {text}", go_quote(&r.name)), "test_run", body, &f.name, Some(&r.name));
        }
    }

    fn run_done(&self, f: &File, r: &Run, x: &RunResult) {
        if crate::ui::json() {
            let body = vec![("path", Json::str(&f.name)), ("run", Json::str(&*r.name)), ("progress", Json::str("complete")), ("status", Json::str(x.status.name()))];
            self.event("info", &format!("  {}... {}", go_quote(&r.name), word(x.status)), "test_run", body, &f.name, Some(&r.name));
            let (what, j) = match &x.shown {
                Some(Shown::Plan(j)) => ("plan", j),
                Some(Shown::State(j)) => ("state", j),
                _ => return self.diags(&x.diags, &f.name, Some(&r.name)),
            };
            let ty = if what == "plan" { "test_plan" } else { "test_state" };
            let p = vec![(ty, j.clone()), ("@testfile", Json::str(&f.name)), ("@testrun", Json::str(&*r.name))];
            emit("info", &format!("-verbose flag enabled, printing {what}"), ty, p);
            return self.diags(&x.diags, &f.name, Some(&r.name));
        }
        println!("  run {}... {}", go_quote(&r.name), self.painted(x.status));
        if let Some(Shown::Text(t)) = &x.shown {
            print!("{t}");
        }
        self.diags(&x.diags, &f.name, Some(&r.name));
        if x.diags.iter().any(|d| !d.error) {
            println!();
        }
    }

    /// Reports on the destruction of what a run left behind.
    fn destroyed(&self, f: &File, r: &Run, d: &[Diag], st: &State) {
        let id = format!("{}/{}", f.name, r.name);
        let left: Vec<(String, String)> = managed(st).flat_map(|(a, i)| {
            let now = i.current.iter().map(|_| String::new());
            now.chain(i.deposed.keys().map(|k| k.to_string())).map(|k| (a.to_string(), k)).collect::<Vec<_>>()
        }).collect();
        if crate::ui::json() {
            if !left.is_empty() {
                let list = left.iter().map(|(a, k)| obj(vec![("instance", Json::str(a)), ("deposed_key", Json::str(k))])).collect();
                let (level, key, msg) = if r.keep {
                    ("info", "skipped_resources", format!("Terraform left some resources in state after executing {id} because the skip_cleanup attribute was set."))
                } else {
                    ("error", "failed_resources", format!("Terraform left some resources in state after executing {id}, they need to be cleaned up manually."))
                };
                self.event(level, &msg, "test_cleanup", vec![(key, Json::Arr(list))], &f.name, Some(&r.name));
            }
            return self.diags(d, &f.name, Some(&r.name));
        }
        if has_errors(d) {
            eprint!("{}", crate::render::wrap(&format!("Terraform encountered an error destroying resources created while executing {id}.\n"), self.s.width));
        }
        self.diags(d, &f.name, Some(&r.name));
        if left.is_empty() {
            return;
        }
        let list: String = left.iter().map(|(a, k)| if k.is_empty() { format!("  - {a}\n") } else { format!("  - {a} ({k})\n") }).collect();
        if r.keep {
            print!("{}{list}", crate::render::wrap(&format!("\nTerraform left the following resources in state after executing {id} because the skip_cleanup attribute was set:\n"), self.s.width));
        } else {
            eprint!("{}{list}", crate::render::wrap(&format!("\nTerraform left the following resources in state after executing {id}, and they need to be cleaned up manually:\n"), self.s.width));
        }
    }

    fn conclusion(&self, status: Outcome, n: [usize; 5], cleanup: bool) {
        let [_, skip, pass, fail, error] = n;
        let good = status == Outcome::Pass;
        let mut tail = String::new();
        if !cleanup {
            tail = format!(" {pass} passed, {} failed{}.", fail + error, if skip > 0 { format!(", {skip} skipped") } else { String::new() });
        }
        let head = if good { "Success!" } else { "Failure!" };
        if crate::ui::json() {
            let num = |n: usize| Json::int(n as i64);
            let body = vec![("status", Json::str(status.name())), ("passed", num(pass)), ("failed", num(fail)), ("errored", num(error)), ("skipped", num(skip))];
            return emit("info", &format!("{head}{tail}"), "test_summary", vec![("test_summary", obj(body))]);
        }
        println!("\n{}{tail}", color(&format!("[{}]{head}[reset]", if good { "green" } else { "red" }), self.s.color));
    }
}

fn managed(s: &State) -> impl Iterator<Item = (&Addr, &crate::state::Inst)> {
    s.resources.iter().filter(|(a, _)| !a.res.data)
}

// ---- Leftovers ----

/// States of runs whose resources still exist, kept between invocations.
struct Leftovers {
    dir: PathBuf,
    /// Identifier and reason by file and state key.
    files: BTreeMap<String, BTreeMap<String, (String, String)>>,
}

impl Leftovers {
    fn read(s: &Session) -> Result<Leftovers, Diags> {
        let dir = s.data.join("test");
        let bad = |e: String| Diags::from(Diag::error("Failed to open state manifest", format!("The test state manifest file could not be opened: {e}.")));
        let text = match std::fs::read_to_string(dir.join("manifest.json")) {
            Ok(t) if !t.trim().is_empty() => t,
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(bad(e.to_string())),
            _ => return Ok(Leftovers { dir, files: BTreeMap::new() }),
        };
        let j = Json::parse(&text).map_err(|e| bad(e.to_string()))?;
        let text = |j: &Json, k: &str| j.get(k).and_then(Json::as_str).unwrap_or("").to_string();
        let files = j.get("files").map(Json::as_obj).unwrap_or(&[]).iter().map(|(f, x)| {
            let states = x.get("states").map(Json::as_obj).unwrap_or(&[]).iter().map(|(k, m)| (k.clone(), (text(m, "id"), text(m, "reason"))));
            (f.clone(), states.collect())
        }).collect();
        Ok(Leftovers { dir, files })
    }

    fn path(&self, id: &str) -> PathBuf {
        // Identifiers come from a file; they must stay names within `dir`.
        let id: String = id.chars().filter(|c| c.is_ascii_alphanumeric() || *c == '-').collect();
        self.dir.join(format!("{id}.tfstate"))
    }

    fn states(&self, file: &str) -> Result<BTreeMap<String, State>, Diags> {
        let Some(all) = self.files.get(file) else { return Ok(BTreeMap::new()) };
        all.iter().filter(|(_, (id, _))| !id.is_empty()).map(|(k, (id, _))| {
            let st = crate::state::read_file(&self.path(id)).map_err(|e| Diag::error("Failed to load state", format!("Failed to load state from manifest file for {k}: {e}")))?;
            Ok((k.clone(), st.unwrap_or_default()))
        }).collect()
    }

    /// Records the states of a file that are still needed.
    fn update(&mut self, file: &str, left: BTreeMap<String, (State, &str)>) -> Result<(), Diags> {
        let mut old = self.files.remove(file).unwrap_or_default();
        if left.is_empty() && old.is_empty() {
            return Ok(());
        }
        let fail = |k: &str, e: String| Diags::from(Diag::error("Failed to write state", format!("Failed to write state file for key {k}: {e}.")));
        let mut new = BTreeMap::new();
        for (k, (st, why)) in left {
            let id = old.remove(&k).map(|o| o.0).filter(|id| !id.is_empty()).map_or_else(crate::funcs::uuid4, Ok).map_err(|e| fail(&k, e))?;
            let text = crate::state::encode(&st).map_err(|e| fail(&k, e))?;
            std::fs::create_dir_all(&self.dir).and_then(|()| crate::registry::write_atomic(&self.path(&id), text.as_bytes())).map_err(|e| fail(&k, e.to_string()))?;
            new.insert(k, (id, why.to_string()));
        }
        if !new.is_empty() {
            self.files.insert(file.into(), new);
        }
        self.save()?;
        for (id, _) in old.values().filter(|o| !o.0.is_empty()) {
            // Nothing refers to it any more, so failing to remove it is harmless.
            let _ = std::fs::remove_file(self.path(id));
        }
        Ok(())
    }

    fn save(&self) -> Result<(), Diags> {
        let files = self.files.iter().map(|(f, s)| {
            let states = s.iter().map(|(k, (id, why))| (k.clone(), obj(vec![("id", Json::str(id)), ("reason", Json::str(why))]))).collect();
            (f.clone(), obj(vec![("states", Json::Obj(states))]))
        }).collect();
        let j = obj(vec![("version", Json::int(0)), ("files", Json::Obj(files))]);
        let r = std::fs::create_dir_all(&self.dir).and_then(|()| crate::registry::write_atomic(&self.dir.join("manifest.json"), (j.pretty(2) + "\n").as_bytes()));
        r.map_err(|e| Diag::error("Failed to save state manifest", format!("The test state manifest file could not be saved: {e}.")).into())
    }
}

// ---- Running ----

/// The state shared by runs with the same key.
#[derive(Default)]
struct Shared {
    state: State,
    /// The run whose configuration describes the state.
    owner: usize,
    /// Return to what the owner made instead of destroying everything.
    restore: bool,
    failed: bool,
}

struct Runner<'a> {
    s: &'a Session,
    view: View<'a>,
    cfg: Config,
    /// Configurations of runs with a module of their own.
    others: BTreeMap<(String, Str), Config>,
    raw: RawVars,
    /// Further values for files in the test directory.
    raw_tests: RawVars,
    dir: String,
    verbose: bool,
    /// The plan about to be shown stopped with errors.
    failing: std::sync::atomic::AtomicBool,
    parallelism: usize,
    cleanup: bool,
    repair: bool,
    plugins: std::cell::RefCell<BTreeMap<Vec<ProviderAddr>, BTreeMap<ProviderAddr, PathBuf>>>,
}

/// Values of file-level variables, each evaluated once it can be.
struct FileVars {
    values: BTreeMap<Str, Value>,
    failed: bool,
}

struct Memory;

impl crate::apply::Persist for Memory {
    fn save(&self, _: &State, _: i64) -> Result<(), String> {
        Ok(())
    }
}

/// Names of a root object used in an expression.
fn uses(e: &Expr, root: &str) -> Vec<(Str, crate::hcl::Range)> {
    let mut out = Vec::new();
    e.refs(&mut |r, s, at| {
        if let (true, Some(Step::Attr(n, _))) = (&**r == root, s.first()) {
            out.push((n.clone(), at));
        }
    });
    out
}

/// Provider configurations the root module of a configuration uses.
fn used_providers(m: &Module) -> BTreeSet<ProvKey> {
    let mut out: BTreeSet<ProvKey> = m.required.keys().map(|l| (l.clone(), None)).collect();
    out.extend(m.expects.iter().map(|(l, a, _)| (l.clone(), a.clone())));
    out.extend(m.providers.keys().cloned());
    let alias = |r: &crate::config::Resource| r.provider.as_ref().and_then(|p| p.1.clone());
    out.extend(m.resources.iter().map(|(k, r)| (local_provider(k, r), alias(r))));
    out.extend(m.ephemerals.iter().map(|((t, n), r)| (local_provider(&ResKey { data: false, ty: t.clone(), name: n.clone() }, r), alias(r))));
    out.extend(m.calls.values().flat_map(|c| c.providers.values().cloned()));
    out
}

fn shown_provider(k: &ProvKey) -> String {
    k.1.as_ref().map_or(k.0.to_string(), |a| format!("{}.{a}", k.0))
}

/// The object an entry of `expect_failures` means.
fn expected(e: &Expr) -> Option<(Checked, bool)> {
    let text = crate::config::address(e)?;
    if let Some((kind @ ("var" | "output" | "check"), name)) = text.split_once('.') {
        if !crate::hcl::valid_identifier(name) {
            return None;
        }
        return Some((match kind {
            "var" => Checked::Var(name.into()),
            "output" => Checked::Output(name.into()),
            _ => Checked::Check(name.into()),
        }, true));
    }
    let t = crate::state::Target::parse(&text).ok().filter(|t| t.module.is_empty())?;
    let (r, k) = t.res?;
    let exact = k.is_some();
    Some((Checked::Resource(r, k.unwrap_or(Key::None)), exact))
}

/// Takes out the failures a run is supposed to have. Failed checks count as
/// errors, and so does an expected failure that never came.
fn unexpected(r: &Run, all: &[Diag]) -> (Diags, bool) {
    let want: Vec<_> = r.expect.iter().map(|e| (e, expected(e))).collect();
    let mut seen = vec![false; want.len()];
    let mut out = Diags::new();
    for d in all {
        let Some((path, what)) = d.rule.as_deref() else {
            out.push(d.clone());
            continue;
        };
        let check = matches!(what, Checked::Check(_));
        let hit = want.iter().position(|(_, w)| match (w, what) {
            _ if !path.is_empty() => false,
            (Some((Checked::Resource(a, _), false)), Checked::Resource(b, _)) => a == b,
            (Some((a, _)), b) => a == b,
            _ => false,
        });
        match hit {
            Some(i) if check || d.error => seen[i] = true,
            _ => out.push(Diag { error: d.error || check, ..d.clone() }),
        }
    }
    let mut missing = false;
    for ((e, _), _) in want.iter().zip(&seen).filter(|(_, s)| !**s) {
        missing = true;
        let name = crate::config::address(e).unwrap_or_default();
        out.push(Diag::error(MISSING, format!("The checkable object, {name}, was expected to report an error but did not.")).at(e.r));
    }
    (out, missing)
}

const MISSING: &str = "Missing expected failure";

/// Explains why failures that were expected still stop an apply.
fn explained(r: &Run, all: Diags) -> Diags {
    let mut out = Diags::new();
    for d in all {
        let hit = d.error && d.rule.as_deref().is_some_and(|(p, w)| p.is_empty() && !matches!(w, Checked::Check(_)) && r.expect.iter().filter_map(expected).any(|(x, exact)| match (&x, w) {
            (Checked::Resource(a, _), Checked::Resource(b, _)) if !exact => a == b,
            (a, b) => a == b,
        }));
        if let (true, Some((_, w))) = (hit, d.rule.as_deref()) {
            let mut x = Diag::warning("Expected failure while planning", format!("A custom condition within {} failed during the planning stage and prevented the requested apply operation. While this was an expected failure, the apply operation could not be executed and so the overall test case will be marked as a failure and the original diagnostic included in the test report.", w.local()));
            x.range = d.range;
            out.push(x);
        }
        out.push(d);
    }
    out
}

impl Runner<'_> {
    fn config<'c>(&'c self, f: &File, r: &Run) -> &'c Config {
        self.others.get(&(f.name.clone(), r.name.clone())).unwrap_or(&self.cfg)
    }

    /// The provider a local name in a test file stands for.
    fn provider_addr(&self, f: &File, local: &str) -> ProviderAddr {
        let known = |m: &Module| m.required.get(local).map(|r| r.0.clone());
        known(&self.cfg.modules[0])
            .or_else(|| f.runs.iter().filter_map(|r| known(&self.config(f, r).modules[0])).next())
            .unwrap_or_else(|| self.cfg.modules[0].provider_addr(local))
    }

    fn fill(&self, e: Option<&Expr>, plan: bool, range: crate::hcl::Range, names: &Names) -> Result<Fill, Diags> {
        let values = e.map(|e| crate::eval::eval(e, names)).transpose()?;
        Ok(Fill { values, plan, range: e.map_or(range, |e| e.r) })
    }

    fn overriding(&self, o: &Override, provider: Option<ProvKey>, names: &Names) -> Result<Overriding, Diags> {
        let fill = self.fill(o.values.as_ref(), o.plan, o.range, names)?;
        if fill.values.as_ref().is_some_and(|v| !matches!(v.ty, Type::Object(_))) {
            let (_, block) = o.kind.words();
            return Err(Diag::error("Invalid outputs attribute", format!("{block} blocks must specify an outputs attribute that is an object.")).at(fill.range).into());
        }
        Ok(Overriding { kind: o.kind, target: o.target.clone(), fill, provider })
    }

    /// A run's configuration with everything the test file changes about it.
    fn prepared(&self, f: &File, r: &Run, names: &Names) -> Result<(Config, Mocks), Diags> {
        let mut cfg = self.config(f, r).clone();
        let mut diags = Diags::new();
        // Which provider of the test file goes where.
        let mut place: Vec<(ProvKey, ProvKey)> = Vec::new();
        for (child, own, at, _) in &r.providers {
            let (want, got) = (cfg.modules[0].provider_addr(&child.0), self.provider_addr(f, &own.0));
            if want != got {
                diags.push(Diag::error("Mismatched provider configuration", format!("Expected {} but was {}.", go_quote(&want.to_string()), go_quote(&got.to_string()))).at(*at));
            } else if !f.providers.contains_key(own) {
                diags.push(Diag::error("Missing provider", format!("Provider {} was not defined within the test file.", go_quote(&shown_provider(own)))).at(*at));
            } else {
                place.push((child.clone(), own.clone()));
            }
        }
        if r.providers.is_empty() {
            for used in used_providers(&cfg.modules[0]) {
                let a = cfg.modules[0].provider_addr(&used.0);
                if let Some(own) = f.providers.keys().find(|k| k.1 == used.1 && self.provider_addr(f, &k.0) == a) {
                    place.push((used, own.clone()));
                }
            }
        }
        if has_errors(&diags) {
            return Err(diags);
        }
        let mut mocks = Mocks { names: names.clone(), ..Mocks::default() };
        for (o, p) in r.overrides.iter().map(|o| (o, None)).chain(f.overrides.iter().filter(|o| !r.overrides.iter().any(|x| x.kind == o.kind && x.target == o.target)).map(|o| (o, None))) {
            mocks.overrides.push(self.overriding(o, p, names)?);
        }
        for (key, own) in place {
            let p = &f.providers[&own];
            if let Some(m) = &p.mock {
                let mut mock = Mock::default();
                for t in &m.types {
                    mock.items.insert((t.kind, t.ty.clone()), self.fill(t.defaults.as_ref(), t.plan, t.range, names)?);
                }
                for o in &m.overrides {
                    mocks.overrides.push(self.overriding(o, Some(key.clone()), names)?);
                }
                mocks.providers.insert(key.clone(), Arc::new(mock));
            }
            cfg.modules[0].providers.insert(key, ProviderConf { for_each: None, body: p.body.clone(), test: true, versioned: false, range: p.range });
        }
        // Tests are over when they are over, whatever is meant to last.
        cfg.modules.iter_mut().flat_map(|m| m.resources.values_mut()).for_each(|r| (r.prevent_destroy, r.prevent_if) = (false, None));
        Ok((cfg, mocks))
    }

    fn core(&self, cfg: Config, mocks: Mocks, state: State, opts: Opts) -> Result<Core, Diags> {
        let mut want: Vec<ProviderAddr> = cfg.requirements().into_keys().chain(crate::session::state_providers(&state)).collect();
        want.sort();
        want.dedup();
        // Checking packages against the lock file once is enough.
        let known = self.plugins.borrow().get(&want).cloned();
        let plugins = match known {
            Some(p) => p,
            None => {
                let p = self.s.plugins(&cfg, &state)?;
                self.plugins.borrow_mut().insert(want, p.clone());
                p
            }
        };
        let mut core = Core::new(cfg, opts, plugins, state)?;
        core.quiet = true;
        core.mocks = mocks;
        Ok(core)
    }

    fn raw(&self, f: &File) -> RawVars {
        let mut raw = self.raw.clone();
        if std::path::Path::new(&f.name).parent().is_some_and(|p| p == std::path::Path::new(&self.dir)) {
            raw.extend(self.raw_tests.clone());
        }
        raw
    }

    /// Evaluates file-level variables that have become known.
    fn settle(&self, f: &File, names: &mut Names, vars: &mut FileVars, diags: &mut Diags) {
        let raw = self.raw(f);
        if names.vars.is_empty() {
            for (n, r) in &raw {
                let ty = f.declared.get(n).or(self.cfg.modules[0].vars.get(n)).map(|v| v.reads_as());
                match r.value(ty) {
                    Ok(v) => {
                        names.vars.insert(n.clone(), v);
                    }
                    // Only a problem for runs that use it, which will say so.
                    Err(_) => continue,
                }
            }
            for v in f.declared.values() {
                let given = names.vars.get(&v.name).cloned().or(v.default.clone());
                let Some(g) = given else { continue };
                match v.defaults.apply(&g).convert(&v.ty) {
                    Ok(x) => {
                        vars.values.insert(v.name.clone(), x.clone());
                        names.vars.insert(v.name.clone(), x);
                    }
                    Err(m) => {
                        vars.failed = true;
                        diags.push(Diag::error("Invalid value for input variable", format!("The given value is not suitable for var.{} declared at {}: {m}.", v.name, crate::core::place(v.range))).at(v.range));
                    }
                }
            }
            f.vars.keys().for_each(|n| {
                names.vars.remove(n);
            });
        }
        while !vars.failed {
            let ready = f.vars.iter().find(|(n, e)| {
                !vars.values.contains_key(*n)
                    && uses(e, "var").iter().all(|(v, _)| !f.vars.contains_key(v) || vars.values.contains_key(v))
                    && uses(e, "run").iter().all(|(r, _)| !matches!(names.runs.get(r), Some(None)))
            });
            let Some((n, e)) = ready else { return };
            match crate::eval::eval(e, names) {
                Ok(v) => {
                    vars.values.insert(n.clone(), v.clone());
                    names.vars.insert(n.clone(), v);
                }
                Err(e) => {
                    vars.failed = true;
                    diags.push(e.into());
                }
            }
        }
    }

    /// Values for the module under test and, apart from them, for names only
    /// the assertions use.
    fn variables(&self, f: &File, r: &Run, names: &Names, vars: &FileVars, decl: &Module, diags: &mut Diags) -> (BTreeMap<Str, Value>, BTreeMap<Str, Value>) {
        let raw = self.raw(f);
        let mut asked: BTreeMap<Str, crate::hcl::Range> = BTreeMap::new();
        for e in r.asserts.iter().flat_map(|a| [&a.cond, &a.message]) {
            asked.extend(uses(e, "var"));
        }
        let loose = |n: &Str, at: crate::hcl::Range, diags: &mut Diags| {
            if raw.contains_key(n) && !f.declared.contains_key(n) && !f.vars.contains_key(n) && !decl.vars.contains_key(n) {
                diags.push(Diag::warning("Variable referenced without definition", format!("Variable {} was referenced without providing a definition. Referencing undefined variables within Terraform Test files is deprecated, please add a `variable` block into the relevant test file to provide a definition for the variable. This will become required in future versions of Terraform.", go_quote(n))).at(at));
            }
        };
        let (mut given, mut extra) = (BTreeMap::new(), names.vars.clone());
        for v in decl.vars.values() {
            crate::session::placed(&v.name, r.vars.get(&v.name).or_else(|| f.vars.get(&v.name)).map(|e| e.r));
        }
        for (n, e) in &r.vars {
            let v = match crate::eval::eval(e, names) {
                Ok(v) => v,
                Err(x) => {
                    diags.push(x.into());
                    continue;
                }
            };
            if decl.vars.contains_key(n) {
                given.insert(n.clone(), v);
            } else if asked.contains_key(n) {
                extra.insert(n.clone(), v);
            } else {
                diags.push(Diag::warning("Value for undeclared variable", format!("The module under test does not declare a variable named {}, but it is declared in run block {}.", go_quote(n), go_quote(&r.name))).at(e.r));
            }
        }
        for v in decl.vars.values().filter(|v| !r.vars.contains_key(&v.name)) {
            if let Some(x) = vars.values.get(&v.name) {
                given.insert(v.name.clone(), x.clone());
            } else if let Some(x) = raw.get(&v.name) {
                match x.value(Some(v.reads_as())) {
                    Ok(x) => {
                        given.insert(v.name.clone(), x);
                    }
                    Err(d) => diags.extend(d),
                }
            } else if v.default.is_none() {
                diags.push(Diag::error("No value for required variable", format!("The module under test for run block {} has a required variable {} with no set value. Use a -var or -var-file command line argument or add this variable into a \"variables\" block within the test file or run block.", go_quote(&r.name), go_quote(&v.name))).at(v.range));
            }
        }
        for (n, at) in &asked {
            if !r.vars.contains_key(n) {
                loose(n, *at, diags);
            }
        }
        (given, extra)
    }

    fn opts(&self, r: &Run, destroy: bool) -> Opts {
        let o = self.s.opts(BTreeMap::new());
        if destroy {
            return Opts { parallelism: self.parallelism, destroy, refresh: false, ..o };
        }
        Opts { parallelism: self.parallelism, refresh: r.refresh, refresh_only: r.refresh_only, targets: r.targets.clone(), replace: r.replace.clone(), ..o }
    }

    fn show(&self, core: &Core, outputs: Option<&[plan::OutputChange]>) -> Result<Shown, Diags> {
        // Only a plan that failed as expected gets to be shown.
        let errored = self.failing.load(Ordering::Relaxed);
        let v = crate::view::View { core, color: self.s.color, width: self.s.width, errored, automation: self.s.automation };
        let failed = |()| crate::cli::drain(core);
        Ok(match (outputs, crate::ui::json()) {
            (Some(o), true) => Shown::Plan(crate::jsonout::plan(core, o).map_err(failed)?),
            (None, true) => Shown::State(crate::jsonout::state(core).map_err(failed)?),
            (Some(o), false) => Shown::Text(v.plan(o) + "\n"),
            (None, false) => Shown::Text(format!("\n{}\n", v.state()?)),
        })
    }

    fn execute(&self, f: &File, r: &Run, names: &Names, vars: &FileVars, shared: &mut Shared, index: usize, res: &mut RunResult) -> Result<Value, Diags> {
        let (cfg, mocks) = self.prepared(f, r, names)?;
        res.diags.extend(cfg.warnings.iter().cloned());
        let mut core = self.core(cfg, mocks, shared.state.clone(), self.opts(r, false))?;
        crate::commands::validate_all(&core);
        for d in crate::cli::drain(&core) {
            if !res.diags.contains(&d) {
                res.diags.push(d);
            }
        }
        if has_errors(&res.diags) {
            return Err(Diags::new());
        }
        let (given, extra) = self.variables(f, r, names, vars, &core.cfg.modules[0], &mut res.diags);
        if has_errors(&res.diags) {
            return Err(Diags::new());
        }
        core.opts.vars = given;
        core.mocks.names.vars = extra;
        crate::moves::prepare(&mut core);
        let outputs = crate::cli::attended(&core, || plan::run(&core));
        self.stopped()?;
        // Conditions expected to fail do not keep the others from being
        // looked at, unless there is nothing to look at them with.
        let blocked = lock(&core.diags).iter().any(|d| d.error && d.rule.as_ref().is_none_or(|r| matches!(r.1, Checked::Var(_))));
        lock(&core.state).checks = None;
        if blocked { core.close_ephemerals() } else { plan::checks(&core) }
        let found = crate::cli::drain(&core);
        if !r.apply {
            let (rest, _) = unexpected(r, &found);
            let bad = has_errors(&rest);
            res.diags.extend(if self.verbose { found } else { rest });
            if bad {
                return Err(Diags::new());
            }
            if self.verbose {
                self.failing.store(has_errors(&res.diags), Ordering::Relaxed);
                res.shown = Some(self.show(&core, Some(&outputs))?);
                self.failing.store(false, Ordering::Relaxed);
            }
            return Ok(self.conclude(&core, r, res));
        }
        let found = explained(r, found);
        if has_errors(&found) {
            return Err(found);
        }
        // Checks have another chance to pass once everything is known.
        res.diags.extend(found.into_iter().filter(|d| !matches!(d.rule.as_deref(), Some((_, Checked::Check(_))))));
        crate::cli::attended(&core, || crate::apply::run(&core, &Memory, &Default::default()));
        let whole = lock(&core.diags).iter().all(|d| !d.error || d.rule.is_some());
        if whole && !STOP.load(Ordering::Relaxed) { plan::checks(&core) } else { core.close_ephemerals() }
        shared.state = lock(&core.state).clone();
        self.own(r, index, shared);
        let found = crate::cli::drain(&core);
        self.stopped()?;
        let (rest, missing) = unexpected(r, &found);
        let bad = rest.iter().any(|d| d.error && d.summary != MISSING);
        res.diags.extend(if self.verbose { found } else { rest });
        if bad {
            return Err(Diags::new());
        }
        if missing {
            res.status = res.status.max(Outcome::Fail);
        }
        if self.verbose {
            res.shown = Some(self.show(&core, None)?);
        }
        Ok(self.conclude(&core, r, res))
    }

    fn stopped(&self) -> Result<(), Diags> {
        if STOP.load(Ordering::Relaxed) {
            return Err(Diag::error("Test interrupted", "The test operation could not be completed due to an interrupt signal. Please read the remaining diagnostics carefully for any sign of failed state cleanup or dangling resources.").into());
        }
        Ok(())
    }

    /// Notes which run a state now belongs to.
    fn own(&self, r: &Run, index: usize, s: &mut Shared) {
        if r.keep {
            s.owner = index;
            s.restore = !self.cleanup || self.repair;
        } else if !s.restore {
            s.owner = index;
        }
    }

    /// Checks the assertions and gathers the outputs for later runs.
    fn conclude(&self, core: &Core, r: &Run, res: &mut RunResult) -> Value {
        res.status = res.status.max(Outcome::Pass);
        for a in &r.asserts {
            let before = lock(&core.diags).len();
            let o = core.assert(a, self.verbose);
            if o == Outcome::Error && lock(&core.diags).len() == before {
                core.report(Diag::error("Unknown condition value", "Condition expression could not be evaluated because an object it refers to has failed.").at(a.cond.r));
            }
            res.status = res.status.max(o);
        }
        let out = core.cfg.modules[0].outputs.keys().map(|n| (n.clone(), core.output(0, &Vec::new(), n).unwrap_or(Value::null(Type::Dyn)))).collect();
        res.diags.extend(crate::cli::drain(core));
        Value::object(out)
    }

    fn file(&self, f: &File, left: &mut Leftovers) -> FileResult {
        let mut out = FileResult { status: Outcome::Pending, diags: Diags::new(), runs: f.runs.iter().map(|_| RunResult { status: Outcome::Pending, diags: Diags::new(), shown: None, started: None }).collect() };
        for o in f.overrides.iter().chain(f.providers.values().filter_map(|p| p.mock.as_ref()).flat_map(|m| &m.overrides)).filter(|o| !suite::exists(&self.cfg, o)) {
            out.diags.push(lost(o));
        }
        let kept = match left.states(&f.name) {
            Ok(k) => k,
            Err(d) => {
                out.note(Outcome::Error);
                out.diags.extend(d);
                BTreeMap::new()
            }
        };
        if !self.cleanup && !kept.is_empty() {
            out.note(Outcome::Error);
            out.diags.push(Diag::error("State manifest not empty", format!("The state manifest for {} should be empty before running tests. This could be due to a previous test run not cleaning up after itself. Please ensure that all state files are cleaned up before running tests.\n\nRun \"terraform test cleanup\" to destroy what was left.", f.name)));
        }
        out.note(Outcome::Skip);
        if f.runs.is_empty() || self.cleanup {
            out.note(Outcome::Pass);
        }
        if f.runs.is_empty() {
            return out;
        }
        if let Some(d) = circular(f).filter(|_| !self.cleanup) {
            self.view.file(f, "teardown");
            out.diags.push(d);
            out.runs.clear();
            out.note(Outcome::Error);
            return out;
        }
        let mut names = Names { runs: f.runs.iter().map(|r| (r.name.clone(), None)).collect(), vars: BTreeMap::new(), now: crate::funcs::now() };
        let mut vars = FileVars { values: BTreeMap::new(), failed: false };
        let mut shared: BTreeMap<String, Shared> = BTreeMap::new();
        for (i, r) in f.runs.iter().enumerate() {
            shared.entry(r.state_key.clone()).or_insert_with(|| Shared { state: kept.get(&r.state_key).cloned().unwrap_or_default(), owner: i, ..Shared::default() });
        }
        for k in kept.keys().filter(|k| !shared.contains_key(*k)) {
            let k = if k.is_empty() { "for the module under test" } else { k };
            out.diags.push(Diag::warning("Orphaned state", format!("The state key {k} is stored in the state manifest indicating a failed cleanup operation, but the state key is not claimed by any run blocks within the current test file. Either restore a run block that manages the specified state, or manually cleanup this state file.")));
        }
        if self.cleanup {
            for (i, r) in f.runs.iter().enumerate() {
                if let Some(s) = shared.get_mut(&r.state_key) {
                    names.runs.insert(r.name.clone(), Some(Value::object(s.state.outputs.clone())));
                    self.own(r, i, s);
                }
            }
            let mut d = Diags::new();
            self.settle(f, &mut names, &mut vars, &mut d);
            out.diags.extend(d);
        } else {
            let sound = |r: &Run| {
                let mut d = Diags::new();
                check_run(self.config(f, r), f, r, false, &mut d);
                !has_errors(&d)
            };
            let full = f.runs.iter().all(sound);
            for (r, x) in f.runs.iter().zip(&mut out.runs) {
                check_run(self.config(f, r), f, r, full, &mut x.diags);
                if has_errors(&x.diags) {
                    x.status = Outcome::Error;
                }
            }
            let broken = has_errors(&out.diags) || out.runs.iter().any(|x| x.status == Outcome::Error);
            if broken {
                f.runs.iter().zip(&out.runs).filter(|x| x.1.status == Outcome::Error).for_each(|(r, x)| self.view.run_done(f, r, x));
                self.view.file(f, "teardown");
                out.note(Outcome::Error);
                return out;
            }
            self.runs(f, &mut names, &mut vars, &mut shared, &mut out);
        }
        // Whatever stopped the tests must not stop the cleanup.
        STOP.store(false, Ordering::Relaxed);
        self.view.file(f, "teardown");
        self.tear_down(f, &names, &vars, &mut shared, &mut out);
        let keep = shared.values().any(|s| (s.failed || s.restore) && managed(&s.state).next().is_some());
        let mut rest: BTreeMap<String, (State, &str)> = BTreeMap::new();
        if keep {
            for (k, s) in shared {
                let why = if s.failed { "error" } else if s.restore { "skip_cleanup" } else { "dependency" };
                rest.insert(k, (s.state, why));
            }
        }
        // States no run claims stay on record until someone deals with them.
        rest.extend(kept.into_iter().filter(|(k, _)| !f.runs.iter().any(|r| r.state_key == *k)).map(|(k, s)| (k, (s, "error"))));
        if let Err(d) = left.update(&f.name, rest) {
            out.note(Outcome::Error);
            out.diags.extend(d);
        }
        out
    }

    fn runs(&self, f: &File, names: &mut Names, vars: &mut FileVars, shared: &mut BTreeMap<String, Shared>, out: &mut FileResult) {
        let mut skip = false;
        for (i, r) in f.runs.iter().enumerate() {
            let mut d = Diags::new();
            self.settle(f, names, vars, &mut d);
            skip |= vars.failed || STOP.load(Ordering::Relaxed);
            if !d.is_empty() {
                out.note(Outcome::Error);
                out.diags.extend(d);
            }
            let x = &mut out.runs[i];
            if skip {
                x.status = Outcome::Skip;
            } else if let Some(s) = shared.get_mut(&r.state_key) {
                self.view.run(f, r, "starting");
                let (at, start) = (crate::funcs::now(), Instant::now());
                match self.execute(f, r, names, vars, s, i, x) {
                    Ok(v) => {
                        names.runs.insert(r.name.clone(), Some(v));
                    }
                    Err(d) => {
                        x.status = Outcome::Error;
                        x.diags.extend(d);
                    }
                }
                x.started = Some((at, start.elapsed().as_secs_f64()));
                skip = x.status == Outcome::Error;
            }
            self.view.run_done(f, r, x);
            let s = x.status;
            out.note(s);
        }
    }

    fn tear_down(&self, f: &File, names: &Names, vars: &FileVars, shared: &mut BTreeMap<String, Shared>, out: &mut FileResult) {
        let mut order: Vec<(usize, String)> = shared.iter().map(|(k, s)| (s.owner, k.clone())).collect();
        order.sort_by(|a, b| b.cmp(a));
        for (i, k) in order {
            let Some(s) = shared.get_mut(&k).filter(|s| managed(&s.state).next().is_some()) else { continue };
            let r = &f.runs[i];
            self.view.run(f, r, "teardown");
            let mut d = Diags::new();
            if let Err(e) = self.undo(f, r, names, vars, s, &mut d) {
                d.extend(e);
            }
            s.failed = has_errors(&d) || (!s.restore && managed(&s.state).next().is_some());
            if s.failed {
                out.note(Outcome::Error);
            }
            self.view.destroyed(f, r, &d, &s.state);
        }
    }

    /// Destroys what a state holds, or returns it to what its owner made.
    fn undo(&self, f: &File, r: &Run, names: &Names, vars: &FileVars, s: &mut Shared, out: &mut Diags) -> Result<(), Diags> {
        let (cfg, mocks) = self.prepared(f, r, names)?;
        let mut core = self.core(cfg, mocks, s.state.clone(), Opts { refresh: false, ..self.opts(r, !s.restore) })?;
        let mut d = Diags::new();
        let (given, _) = self.variables(f, r, names, vars, &core.cfg.modules[0], &mut d);
        // Warnings were already given when the run was executed.
        out.extend(d.into_iter().filter(|d| d.error));
        if has_errors(out) {
            return Ok(());
        }
        core.opts.vars = given;
        crate::moves::prepare(&mut core);
        crate::cli::attended(&core, || plan::run(&core));
        if !core.failed() && !STOP.load(Ordering::Relaxed) {
            crate::cli::attended(&core, || crate::apply::run(&core, &Memory, &Default::default()));
            let outputs = std::mem::take(&mut s.state.outputs);
            s.state = lock(&core.state).clone();
            s.state.outputs = outputs;
        }
        core.close_ephemerals();
        out.extend(crate::cli::drain(&core));
        self.stopped()
    }
}

fn hcl_text(r: crate::hcl::Range) -> String {
    crate::hcl::source(r.file).and_then(|s| s.text.get(r.start as usize..r.end as usize).map(String::from)).unwrap_or_default()
}

// ---- JUnit ----

fn escape(s: &str) -> String {
    s.chars().map(|c| match c {
        '&' => "&amp;".into(),
        '<' => "&lt;".into(),
        '>' => "&gt;".into(),
        '"' => "&#34;".into(),
        '\'' => "&#39;".into(),
        '\n' => "&#xA;".into(),
        '\t' => "&#x9;".into(),
        '\r' => "&#xD;".into(),
        c if (c as u32) < 0x20 => "\u{fffd}".into(),
        c => c.to_string(),
    }).collect()
}

fn junit(files: &[(&File, FileResult)], stopped: bool) -> String {
    let cdata = |s: &str| {
        let s: String = s.chars().map(|c| if (c as u32) < 0x20 && !matches!(c, '\n' | '\t' | '\r') { '\u{fffd}' } else { c }).collect();
        if s.is_empty() { s } else { format!("<![CDATA[{}]]>", s.replace("]]>", "]]]]><![CDATA[>")) }
    };
    let tag = |name: &str, msg: &str, body: &str| format!("<{name}{}>{}</{name}>", if msg.is_empty() { String::new() } else { format!(" message=\"{}\"", escape(msg)) }, cdata(body));
    let text = |d: Vec<&Diag>| d.into_iter().map(|d| crate::diag::render(d, false, 80)).collect::<String>();
    let mut o = String::from("<?xml version=\"1.0\" encoding=\"UTF-8\"?><testsuites>");
    for (f, x) in files {
        let n = |s: Outcome| x.runs.iter().filter(|r| r.status == s).count();
        o += &format!("\n  <testsuite name=\"{}\" tests=\"{}\" skipped=\"{}\" failures=\"{}\" errors=\"{}\">", escape(&f.name), f.runs.len(), n(Outcome::Skip), n(Outcome::Fail), n(Outcome::Error));
        let broken = x.status == Outcome::Error && has_errors(&x.diags);
        for (i, (r, y)) in f.runs.iter().zip(&x.runs).enumerate() {
            let mut kids = Vec::new();
            match y.status {
                Outcome::Skip => kids.push(if stopped {
                    tag("skipped", "Testcase skipped due to an interrupt", "Terraform received an interrupt and stopped gracefully. This caused all remaining testcases to be skipped")
                } else if let Some(j) = (0..=i).rev().find(|j| x.runs[*j].status == Outcome::Error) {
                    tag("skipped", "Testcase skipped due to a previous testcase error", &format!("Previous testcase {} ended in error, which caused the remaining tests in the file to be skipped", go_quote(&f.runs[j].name)))
                } else {
                    tag("skipped", if broken { "Testcase skipped due to file-level errors" } else { "" }, "")
                }),
                Outcome::Fail => {
                    let failed: Vec<&Diag> = y.diags.iter().filter(|d| d.compared.is_some()).collect();
                    let msg = failed.first().map_or(String::new(), |d| format!("{} of {} assertions failed{}: {}", failed.len(), r.asserts.len(), if failed.len() > 1 { ", including" } else { "" }, d.detail));
                    kids.push(tag("failure", &msg, &text(failed)));
                }
                Outcome::Error => kids.push(tag("error", "Encountered an error", &text(y.diags.iter().filter(|d| d.error).collect()))),
                _ => {}
            }
            let other: Vec<&Diag> = y.diags.iter().filter(|d| if y.status == Outcome::Error { !d.error } else { d.compared.is_none() }).collect();
            if !other.is_empty() {
                kids.push(tag("system-err", "", &text(other)));
            }
            let time = y.started.map_or(String::new(), |(at, secs)| format!(" time=\"{secs:.7}\" timestamp=\"{}\"", crate::funcs::rfc3339(at)));
            o += &format!("\n    <testcase name=\"{}\" classname=\"{}\"{time}>", escape(&r.name), escape(&f.name));
            kids.iter().for_each(|k| o += &format!("\n      {k}"));
            o += if kids.is_empty() { "</testcase>" } else { "\n    </testcase>" };
        }
        if broken {
            o += &format!("\n    {}", tag("system-err", "", &text(x.diags.iter().collect())));
        }
        o += "\n  </testsuite>";
    }
    o + if files.is_empty() { "</testsuites>" } else { "\n</testsuites>" }
}

// ---- The command ----

pub const TEST_DIR: &str = "tests";

/// Problems of run blocks that show before anything is executed. Whether
/// what they name exists only matters once they are to run.
pub fn check_run(cfg: &Config, f: &File, r: &Run, full: bool, out: &mut Diags) {
    let m = &cfg.modules[0];
    for e in &r.expect {
        if let Some((root, steps)) = crate::refs::names(e) {
            if !matches!(&*root, "output" | "check" | "run") {
                if let Err(d) = crate::refs::parse(&root, &steps, e.r) {
                    out.push(d);
                    continue;
                }
            }
        }
        let shown = crate::config::address(e).unwrap_or("this expression".into());
        let gone = |what: &str| Diag::error(format!("Reference to undeclared {what}"), format!("The object {shown} has not been declared in the module under test.")).at(e.r);
        match expected(e) {
            None => out.push(Diag::error("Invalid `expect_failures` reference", format!("You cannot expect failures from {shown}. You can only expect failures from checkable objects such as input variables, output values, check blocks, managed resources and data sources.")).at(e.r)),
            _ if !full => {}
            // Something that is not there can never fail.
            Some((Checked::Var(n), _)) if !m.vars.contains_key(&n) => out.push(gone("input variable")),
            Some((Checked::Output(n), _)) if !m.outputs.contains_key(&n) => out.push(gone("output value")),
            Some((Checked::Check(n), _)) if !m.checks.iter().any(|c| c.name == n) => out.push(gone("check block")),
            Some((Checked::Resource(k, _), _)) if !m.resources.contains_key(&k) => out.push(gone("resource")),
            _ => {}
        }
    }
    out.extend(r.overrides.iter().filter(|o| !suite::exists(cfg, o)).map(lost));
    for (_, own, at, _) in r.providers.iter().filter(|p| !f.providers.contains_key(&p.1)) {
        out.push(Diag::error(format!("Missing provider definition for {}", shown_provider(own)), "This provider block references a provider definition that does not exist.").at(*at));
    }
}

fn lost(o: &Override) -> Diag {
    let t = hcl_text(o.target_r).split_once('=').map_or(String::new(), |t| t.1.trim().to_string());
    Diag::warning("Invalid override target", format!("The override target {t} does not exist within the configuration under test. This could indicate a typo in the target address or an unnecessary override.")).at(o.target_r)
}

/// Overrides of a whole file for things that are not there.
pub fn stray(cfg: &Config, f: &File) -> Diags {
    f.overrides.iter().chain(f.providers.values().filter_map(|p| p.mock.as_ref()).flat_map(|m| &m.overrides)).filter(|o| !suite::exists(cfg, o)).map(lost).collect()
}

/// Modules under test other than the main one, by file and run.
pub type Others = BTreeMap<(String, Str), Config>;

/// Reads the test files with everything they need.
pub fn prepare(s: &Session, a: &Args) -> Result<(Vec<File>, Others, Diags), Diags> {
    let (files, remarks) = suite::load(&directory(a)?)?;
    let raw = s.raw_vars()?;
    let others = alternates(&files, &mut Manifest::read(&s.data), &raw)?;
    Ok((files, others, remarks))
}

/// Runs that need the results of themselves or of later ones.
fn circular(f: &File) -> Option<Diag> {
    let order: BTreeMap<&str, usize> = f.runs.iter().enumerate().map(|(i, r)| (&*r.name, i)).collect();
    let name = |i: usize| format!("{}.run.{}", f.name, f.runs[i].name);
    let mut worst: Option<(usize, usize)> = None;
    for (i, r) in f.runs.iter().enumerate() {
        let mut see = |root: &Str, steps: &[crate::hcl::Step], _: crate::hcl::Range| {
            if let ("run", Some(crate::hcl::Step::Attr(n, _))) = (&**root, steps.first()) {
                if let Some(j) = order.get(&**n).filter(|j| **j >= i) {
                    worst = Some(worst.map_or((i, *j), |(a, b)| if a == b { (i, *j) } else { (a, b.max(*j)) }));
                }
            }
        };
        r.vars.values().for_each(|e| e.refs(&mut see));
    }
    let (a, b) = worst?;
    Some(Diag::error(if a == b { format!("Self reference: {}", name(a)) } else { format!("Cycle:{}", (a..=b).map(|i| format!("\n  {}", name(i))).collect::<String>()) }, ""))
}

/// The test directory given on the command line or the usual one.
pub fn directory(a: &Args) -> Result<String, Diags> {
    let d = a.get("test-directory").unwrap_or(TEST_DIR);
    let p = std::path::Path::new(d);
    let mut depth = 0i32;
    for c in p.components() {
        depth += match c {
            std::path::Component::Normal(_) => 1,
            std::path::Component::CurDir => 0,
            std::path::Component::ParentDir => -1,
            _ => i32::MIN / 2,
        };
        if depth < 0 {
            return Err(Diag::error("Invalid testing directory", "The testing directory must be a relative path pointing to a directory local to the configuration directory.").into());
        }
    }
    let p = crate::modules::join(std::path::Path::new(""), d);
    Ok(p.display().to_string())
}

/// Loads the modules that only tests use.
pub fn alternates(files: &[File], src: &mut dyn crate::config::ModuleSource, raw: &RawVars) -> Result<BTreeMap<(String, Str), Config>, Diags> {
    let mut out = BTreeMap::new();
    let mut diags = Diags::new();
    for f in files {
        for r in &f.runs {
            // Constants must be known before any other run has a result.
            let given = |m: &Module| -> Result<BTreeMap<Str, Value>, Diags> {
                let mut v = BTreeMap::new();
                for d in m.vars.values().filter(|d| d.constant) {
                    if let Some(e) = r.vars.get(&d.name).or(f.vars.get(&d.name)) {
                        v.insert(d.name.clone(), crate::eval::eval(e, &crate::config::Static)?);
                    } else if let Some(x) = raw.get(&d.name) {
                        v.insert(d.name.clone(), x.value(Some(d.reads_as()))?);
                    }
                }
                Ok(v)
            };
            match suite::alternate(f, r, src, &given) {
                Ok(Some(c)) => {
                    out.insert((f.name.clone(), r.name.clone()), c);
                }
                Ok(None) => {}
                Err(d) => diags.extend(d),
            }
        }
    }
    if has_errors(&diags) { Err(diags) } else { Ok(out) }
}

pub fn run(s: &Session, a: &Args) -> Result<i32, Diags> {
    let cleanup = a.pos.first().is_some_and(|p| p == "cleanup");
    if a.on("repair", false) && !cleanup {
        return Err(Diag::error("Invalid command mode", "The -repair flag is only valid for the 'test cleanup' command.").into());
    }
    let parallelism = match a.get("parallelism").and_then(|p| p.parse::<i64>().ok()) {
        Some(p) if p < 1 => return Err(Diag::error("Invalid parallelism value", format!("The parallelism must be a positive value. Not {p}.")).into()),
        Some(p) => p as usize,
        None => 10,
    };
    let dir = directory(a)?;
    if let Some(source) = a.get("cloud-run").filter(|s| !s.is_empty()) {
        if a.get("junit-xml").is_some() {
            return Err(crate::session::usage(Diag::error("Incompatible command-line flags", "The -junit-xml option is currently not compatible with remote test execution via the -cloud-run flag. If you are interested in JUnit XML output for remotely-executed tests please open an issue in GitHub.")));
        }
        let o = crate::cloud::test::Options { source, directory: &dir, verbose: a.on("verbose", false), parallelism, filters: a.all("filter").collect(), };
        return crate::cloud::test::run(s, &o);
    }
    let raw = s.raw_vars()?;
    let raw_tests = crate::session::raw_files(std::path::Path::new(&dir))?;
    let mut src = Manifest::read(&s.data);
    let cfg = crate::config::load(std::path::Path::new("."), &mut src, &|m| crate::session::declared(&raw, &m.vars))?;
    let (files, warnings) = suite::load(&dir)?;
    let others = alternates(&files, &mut src, &raw)?;
    let mut mixed = crate::wiring::tests(&cfg, &files, &others);
    mixed.retain(|d| !cfg.warnings.contains(d));
    if has_errors(&mixed) {
        return Err(mixed);
    }
    s.show(mixed);
    let (mut left, mut last) = (Leftovers::read(s)?, Diags::new());
    s.show(warnings);
    let wanted: Vec<&File> = if a.get("filter").is_none() {
        files.iter().collect()
    } else {
        let mut w: Vec<&File> = Vec::new();
        for n in a.all("filter") {
            let name = crate::modules::join(std::path::Path::new(""), n).display().to_string();
            match files.iter().find(|f| f.name == name) {
                Some(f) if w.iter().any(|x| x.name == f.name) => {}
                Some(f) => w.push(f),
                None => last.push(Diag::warning("Unknown test file", format!("The specified test file, {n}, could not be found."))),
            }
        }
        w.sort_by(|a, b| a.name.cmp(&b.name));
        w
    };
    crate::ui::mute();
    let r = Runner { s, view: View { s }, cfg, others, raw, raw_tests, dir, verbose: a.on("verbose", false), parallelism, cleanup, repair: a.on("repair", false), plugins: Default::default(), failing: Default::default() };
    r.view.found(&wanted);
    let mut done: Vec<(&File, FileResult)> = Vec::new();
    let mut status = Outcome::Pass;
    let mut stopped = false;
    for f in wanted {
        r.view.file(f, "starting");
        let x = r.file(f, &mut left);
        r.view.file_done(f, &x);
        status = status.max(x.status);
        done.push((f, x));
        if crate::term::INTERRUPTS.load(Ordering::Relaxed) > 0 {
            // The cleanup cleared the flag; the remaining files still must not start.
            stopped = true;
            STOP.store(true, Ordering::Relaxed);
            status = status.max(Outcome::Error);
            break;
        }
    }
    r.view.conclusion(status, counts(&done), cleanup);
    if let Some(p) = a.get("junit-xml") {
        if let Err(e) = std::fs::write(p, junit(&done, stopped)) {
            last.push(Diag::error(format!("error saving JUnit XML to file {}", go_quote(p)), e.to_string()));
        }
    }
    let bad = s.show(last);
    Ok((status != Outcome::Pass || bad) as i32)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run_block(expect: &str) -> Run {
        let id = crate::hcl::add_source("x.tftest.hcl", expect);
        let crate::hcl::Ek::Tuple(expect) = crate::hcl::parse_expr(id).unwrap().k else { panic!("not a list") };
        Run { name: "r".into(), range: Default::default(), apply: false, refresh: true, refresh_only: false, targets: Vec::new(), replace: Vec::new(), vars: BTreeMap::new(), overrides: Vec::new(), providers: Vec::new(), module: None, asserts: Vec::new(), expect, backend: None, state_key: String::new(), keep: false }
    }

    fn failed(c: Checked, error: bool) -> Diag {
        Diag { rule: Some(Box::new((Vec::new(), c))), error, ..Diag::error("x", "y") }
    }

    #[test]
    fn expected_failures_are_swallowed() {
        let key = ResKey { data: false, ty: "a".into(), name: "b".into() };
        let r = run_block("[var.x, check.c, a.b]");
        let all = [failed(Checked::Var("x".into()), true), failed(Checked::Check("c".into()), false), failed(Checked::Resource(key.clone(), Key::Int(1)), true)];
        assert_eq!(unexpected(&r, &all), (Diags::new(), false));
        // Another check fails, which makes it an error, and the rest is missing.
        let (d, missing) = unexpected(&r, &[failed(Checked::Check("d".into()), false)]);
        assert!(missing && d.len() == 4 && d.iter().all(|d| d.error));
        let one = run_block("[a.b[0]]");
        assert_eq!(unexpected(&one, &[failed(Checked::Resource(key, Key::Int(1)), true)]).0.len(), 2);
    }

    #[test]
    fn reports_are_well_formed() {
        let f = File { name: "a&b".into(), runs: vec![run_block("[]")], ..File::default() };
        let mut d = Diag::error("Bad", "x]]>y");
        d.compared = Some(Box::new(crate::diag::Compared { sides: None, warning: false, verbose: false }));
        let x = FileResult { status: Outcome::Fail, diags: Diags::new(), runs: vec![RunResult { status: Outcome::Fail, diags: vec![d], shown: None, started: Some((0, 0.5)) }] };
        let t = junit(&[(&f, x)], false);
        assert!(t.contains("name=\"a&amp;b\" tests=\"1\" skipped=\"0\" failures=\"1\"") && t.contains("]]]]><![CDATA[>") && t.contains("timestamp=\"1970-01-01T00:00:00Z\""), "{t}");
    }
}
