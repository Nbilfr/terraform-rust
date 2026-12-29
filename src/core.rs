//! Evaluation of configuration objects during validate, plan and apply.

use crate::analysis::{Checked, Status};
use crate::config::{Config, ResKey, Validation};
use crate::decode::{decode, locate, suggest, Vars};
use crate::diag::{Diag, Diags};
use crate::eval::{self, FnErr, Res, Scope};
use crate::funcs::{self, Env};
use crate::graph::{Graph, ProvRef};
use crate::hcl::{self, line_col, Body, Expr, Range, Step, SynErr};
use crate::provider::{Kind, PDiag, Provider};
use crate::registry::ProviderAddr;
use crate::render::{color, Action, Path as VPath};
use crate::schema::Block;
use crate::state::{mod_str, Addr, Key, ModPath, State, Target};
use crate::value::{go_quote, Marks, Str, Type, Value, EPHEMERAL, SENSITIVE};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::{Duration, Instant};

/// Set by the first interrupt: finish running operations, start no more.
pub static STOP: AtomicBool = AtomicBool::new(false);

pub fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Phase {
    Validate = 0,
    Plan = 1,
    Apply = 2,
}

/// Why something is put off until a later plan, by its number in the protocol.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Wait {
    Count = 1,
    Provider = 3,
    Absent = 4,
    Needs = 5,
}

#[derive(Clone)]
pub struct Opts {
    pub parallelism: usize,
    pub refresh: bool,
    /// Leave objects alone that the configuration does not change.
    pub minimal: bool,
    pub destroy: bool,
    pub refresh_only: bool,
    pub targets: Vec<Target>,
    pub excludes: Vec<Target>,
    pub replace: Vec<Addr>,
    /// Where configuration for imported objects goes.
    pub generate: Option<String>,
    /// The one action to run instead of making changes.
    pub invoke: Option<Target>,
    pub workspace: String,
    pub color: bool,
    pub vars: BTreeMap<Str, Value>,
    pub plan_time: i64,
}

/// Why an action was chosen, when that is worth explaining.
#[derive(Clone, Debug, PartialEq)]
pub enum Reason {
    None,
    Tainted,
    Requested,
    Triggers,
    NoConfig,
    NoModule,
    WrongRepetition,
    CountIndex,
    EachKey,
    ConfigUnknown,
    DepPending,
}

#[derive(Clone)]
pub struct Change {
    pub addr: Addr,
    pub prev: Option<Addr>,
    pub deposed: Option<String>,
    pub action: Action,
    pub reason: Reason,
    pub before: Value,
    pub after: Value,
    pub replace: Vec<VPath>,
    pub private: Vec<u8>,
    pub provider: String,
    pub import: Option<crate::imports::By>,
    /// Configuration written for an imported object.
    pub generated: Option<String>,
    /// Identities before and after, for types that have one.
    pub ids: (Option<Value>, Option<Value>),
    pub schema: Arc<Block>,
    pub cbd: bool,
}

pub struct Drift {
    pub addr: Addr,
    pub before: Value,
    pub after: Value,
    pub ids: (Option<Value>, Option<Value>),
    pub schema: Arc<Block>,
}

/// Values of `count` and `each` around an expression.
#[derive(Clone, Default, Debug)]
pub struct Rep {
    pub count: Option<Value>,
    pub each: Option<(Value, Value)>,
}

impl Rep {
    /// What an instance key alone says about `count` and `each`.
    pub fn of_key(k: &Key) -> Rep {
        match k {
            Key::Int(i) => Rep { count: Some(Value::int(*i)), each: None },
            Key::Str(s) => Rep { count: None, each: Some((Value::str(s), Value::unknown(Type::Dyn))) },
            Key::None => Rep::default(),
        }
    }

    /// What an instance key says about an instance without configuration.
    pub fn of(k: &Key) -> Rep {
        match k {
            Key::Int(i) => Rep { count: Some(Value::int(*i)), each: None },
            Key::Str(s) => Rep { count: None, each: Some((Value::str(s), Value::unknown(Type::Dyn))) },
            Key::None => Rep::default(),
        }
    }
}

type Memo = HashMap<(u8, ModPath, Str), Result<Value, ()>>;
type ProviderCell = Arc<Mutex<Option<Result<(Arc<Provider>, bool), ()>>>>;
type ModInsts = Arc<Vec<(ModPath, Rep)>>;

struct Running {
    at: Addr,
    addr: String,
    verb: &'static str,
    action: Action,
    id: Option<(String, String)>,
    start: Instant,
    next: Duration,
}

/// What an apply reports to whoever runs it, besides its output.
pub enum Seen<'a> {
    /// An object, by address and deposed key, and its provider configuration.
    Object(&'a Addr, Option<&'a str>, &'a str, &'a crate::ui::Hook<'a>),
    /// An apply settling the last details of a change; `true` once it has.
    Settling(&'a Addr, &'a str, bool),
    Action(&'a crate::actions::Invocation, crate::actions::Stage<'a>),
}

pub type Listener = Box<dyn Fn(Seen) + Send + Sync>;

pub struct Core {
    pub cfg: Config,
    pub graph: Graph,
    pub opts: Opts,
    pub plugins: BTreeMap<ProviderAddr, PathBuf>,
    /// The state as refreshed so far, updated by each operation.
    pub state: Mutex<State>,
    pub prior: State,
    pub changes: Mutex<BTreeMap<(Addr, Option<String>), Change>>,
    pub drift: Mutex<Vec<Drift>>,
    pub invocations: Mutex<Vec<crate::actions::Invocation>>,
    pub moves: BTreeMap<Addr, Addr>,
    /// The changes came from a saved plan rather than from planning now.
    pub from_plan: bool,
    /// Set when planning stopped before there was anything to show.
    pub unplanned: std::sync::atomic::AtomicBool,
    /// Input variables stand for any value of their type.
    pub any_input: std::sync::atomic::AtomicBool,
    /// Objects that could not move, and where to.
    pub blocked: BTreeMap<String, String>,
    pub diags: Mutex<Diags>,
    pub values: Mutex<HashMap<(ModPath, ResKey), BTreeMap<Key, Value>>>,
    /// Results of custom conditions evaluated by this run.
    pub checks: Mutex<crate::analysis::Results>,
    /// Results of list blocks, by type and name.
    pub lists: Mutex<HashMap<(Str, Str), BTreeMap<Key, Value>>>,
    pub ephemerals: Mutex<HashMap<(ModPath, crate::ephemeral::EphKey), crate::ephemeral::Cell>>,
    pub open: Mutex<Vec<crate::ephemeral::Open>>,
    pub functions: Mutex<HashMap<ProviderAddr, Arc<Provider>>>,
    pub quiet: bool,
    /// Configurations handed to the root module by whoever runs it, by
    /// provider and alias.
    pub external: BTreeMap<(ProviderAddr, Option<Str>), Arc<Provider>>,
    /// Record unchanged objects too, and plan what can only be guessed at
    /// instead of refusing to.
    pub partial: bool,
    /// The types of resources whose planning was put off: applying knows
    /// their instances by now, but not what those will be.
    pub put_off: HashMap<(usize, ResKey), Type>,
    /// Everything has to wait for something outside of this configuration.
    pub waiting: bool,
    /// Objects that have to wait for the actions they trigger.
    pub held: Mutex<std::collections::BTreeSet<Addr>>,
    /// Stop tracking the objects that would be destroyed.
    pub forget: bool,
    /// Hears about every object and action this run works on.
    pub listener: Option<Listener>,
    pub mocks: crate::mock::Mocks,
    phase: AtomicU8,
    memo: Mutex<Memo>,
    expansions: Mutex<HashMap<usize, Result<ModInsts, ()>>>,
    /// Resources found to be wrong, which nothing else can be checked against.
    pub broken: Mutex<BTreeSet<(usize, ResKey)>>,
    providers: Mutex<HashMap<ProvRef, ProviderCell>>,
    /// Started during validation and never configured, so still usable.
    idle: Mutex<HashMap<ProvRef, Arc<Provider>>>,
    need: BTreeMap<ProviderAddr, BTreeSet<Kind>>,
    running: Mutex<HashMap<u64, Running>>,
    out: Mutex<()>,
}

thread_local! {
    static LENIENT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static ASIDE: std::cell::RefCell<Option<Diags>> = const { std::cell::RefCell::new(None) };
}

/// Runs something on this thread, keeping what it reports apart.
pub fn aside<T>(f: impl FnOnce() -> T) -> (T, Diags) {
    let old = ASIDE.replace(Some(Diags::new()));
    let r = f();
    (r, ASIDE.replace(old).unwrap_or_default())
}

/// Runs `f`, turning any errors it reports into warnings if `on` is set.
pub fn leniently<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let old = LENIENT.with(|l| l.replace(on || l.get()));
    let r = f();
    LENIENT.with(|l| l.set(old));
    r
}

/// An error that has already been reported.
pub fn silent(range: Range) -> SynErr {
    SynErr { summary: String::new(), detail: String::new(), range }
}

fn err<T>(s: &str, d: impl Into<String>, range: Range) -> Res<T> {
    Err(SynErr { summary: s.into(), detail: d.into(), range })
}

pub fn id_of(v: &Value) -> Option<(String, String)> {
    let get = |k: &str| v.attr(k).filter(|v| v.marks & SENSITIVE == 0).and_then(|v| v.as_str().map(String::from)).filter(|s| !s.is_empty());
    get("id").map(|i| ("id".into(), i))
}

pub fn id_or_name(v: &Value) -> Option<(String, String)> {
    let name = || {
        let n = v.attr("name").filter(|v| v.marks & SENSITIVE == 0)?.as_str()?.to_string();
        (!n.is_empty()).then_some(("name".to_string(), n))
    };
    id_of(v).or_else(name)
}

fn suffix(id: &Option<(String, String)>) -> String {
    id.as_ref().map_or(String::new(), |(k, v)| format!(" [{k}={v}]"))
}

pub fn go_duration(d: Duration) -> String {
    let s = (d.as_secs_f64()).round() as u64;
    match (s / 3600, s / 60 % 60, s % 60) {
        (0, 0, s) => format!("{s}s"),
        (0, m, s) => format!("{m}m{s}s"),
        (h, m, s) => format!("{h}h{m}m{s}s"),
    }
}

impl Core {
    pub fn new(cfg: Config, opts: Opts, plugins: BTreeMap<ProviderAddr, PathBuf>, state: State) -> Result<Core, Diags> {
        let graph = Graph::build(&cfg)?;
        let mut need: BTreeMap<ProviderAddr, BTreeSet<Kind>> = BTreeMap::new();
        for (m, md) in cfg.modules.iter().enumerate() {
            for k in md.resources.keys() {
                need.entry(crate::graph::resource_provider(&cfg, m, k).addr).or_default().insert((k.data, k.ty.clone()));
            }
        }
        for (a, i) in &state.resources {
            if let Some(p) = ProvRef::from_state(&cfg, &i.provider) {
                need.entry(p.addr).or_default().insert((a.res.data, a.res.ty.clone()));
            }
        }
        Ok(Core {
            cfg, graph, opts, plugins, prior: state.clone(), state: Mutex::new(state), changes: Mutex::default(), drift: Mutex::default(), invocations: Mutex::default(),
            moves: BTreeMap::new(), blocked: BTreeMap::new(), from_plan: false, unplanned: Default::default(), any_input: Default::default(), diags: Mutex::default(), values: Mutex::default(), quiet: false, external: Default::default(), partial: false, put_off: HashMap::new(), waiting: false, held: Mutex::default(), forget: false, listener: None, mocks: Default::default(), checks: Mutex::default(), lists: Mutex::default(), ephemerals: Mutex::default(), open: Mutex::default(), functions: Mutex::default(), phase: AtomicU8::new(Phase::Plan as u8),
            memo: Mutex::default(), expansions: Mutex::default(), broken: Mutex::default(), providers: Mutex::default(), idle: Mutex::default(), need, running: Mutex::default(), out: Mutex::new(()),
        })
    }

    pub fn phase(&self) -> Phase {
        match self.phase.load(Ordering::Relaxed) {
            0 => Phase::Validate,
            1 => Phase::Plan,
            _ => Phase::Apply,
        }
    }

    /// Moves to another phase, forgetting everything evaluated so far.
    pub fn enter(&self, p: Phase) {
        self.close_ephemerals();
        if self.phase() == Phase::Validate {
            let all = lock(&self.providers);
            let fresh = all.iter().filter_map(|(r, c)| match &*lock(c) {
                Some(Ok((p, false))) => Some((r.clone(), p.clone())),
                _ => None,
            });
            lock(&self.idle).extend(fresh);
        }
        self.phase.store(p as u8, Ordering::Relaxed);
        lock(&self.memo).clear();
        lock(&self.expansions).clear();
        // Providers configured with unknown values must be configured anew.
        // The policy engine is told about each provider again when applying.
        let again = p == Phase::Apply && crate::policy::loaded();
        lock(&self.providers).retain(|_, c| !again && matches!(&*lock(c), Some(Ok((_, true)))));
    }

    // ---- Reporting ----

    pub fn say(&self, line: &str) {
        if !self.quiet && !crate::ui::json() {
            let _g = lock(&self.out);
            println!("{}", color(line, self.opts.color));
        }
    }

    pub fn say_raw(&self, line: &str) {
        let _g = lock(&self.out);
        println!("{line}");
    }

    pub fn event(&self, addr: &str, what: &str, id: &Option<(String, String)>) {
        if self.quiet || crate::ui::json() {
            return;
        }
        if crate::view::CONCISE.load(Ordering::Relaxed) && (what.starts_with("Refreshing") || what.starts_with("Read")) {
            return;
        }
        // Addresses may contain bracketed text, so only the frame is colored.
        let (b, z) = if self.opts.color { ("\x1b[0m\x1b[1m", "\x1b[0m") } else { ("", "") };
        let _g = lock(&self.out);
        println!("{b}{addr}: {what}{}{z}", suffix(id));
    }

    pub fn report(&self, mut d: Diag) {
        d.error &= !LENIENT.with(std::cell::Cell::get);
        if !d.summary.is_empty() {
            let mut d = Some(d);
            ASIDE.with_borrow_mut(|a| if let Some(a) = a { a.extend(d.take()) });
            let Some(d) = d else { return };
            lock(&self.diags).push(d);
        }
    }

    /// Whether an interruption ends work here, which is reported as a problem.
    pub fn halted(&self) -> bool {
        let stop = STOP.load(Ordering::Relaxed);
        if stop {
            self.report(Diag::error("execution halted", ""));
        }
        stop
    }

    pub fn report_all(&self, d: Diags) {
        d.into_iter().for_each(|d| self.report(d));
    }

    /// Reports provider diagnostics; returns whether any was an error.
    pub fn report_provider(&self, d: Vec<PDiag>, addr: &str, at: Option<(&Body, Range)>) -> bool {
        let bad = crate::provider::errors(&d);
        for PDiag { diag, path } in d {
            // A provider that is gone cannot say what it was about.
            if crate::provider::lost(&diag) && self.phase() != Phase::Validate {
                self.report(diag);
                continue;
            }
            let mut diag = diag.on(addr);
            if let Some((b, h)) = at {
                diag = diag.at(locate(b, h, &path));
            }
            self.report(diag);
        }
        bad
    }

    /// Reports provider diagnostics that no configuration accounts for.
    pub fn report_bare(&self, d: Vec<PDiag>) -> bool {
        let bad = crate::provider::errors(&d);
        d.into_iter().for_each(|d| self.report(d.diag));
        bad
    }

    pub fn errors(&self) -> usize {
        lock(&self.diags).iter().filter(|d| d.error).count()
    }

    /// Reports what happens to an object to everyone who wants to know.
    pub fn tell(&self, a: &Addr, deposed: Option<&str>, provider: &str, h: crate::ui::Hook) {
        if let Some(l) = &self.listener {
            l(Seen::Object(a, deposed, provider, &h));
        }
        crate::ui::event(a, h);
    }

    /// Reports that an apply is settling the last details of a change.
    pub fn settling(&self, a: &Addr, provider: &str, done: bool) {
        if let Some(l) = &self.listener {
            l(Seen::Settling(a, provider, done));
        }
    }

    pub fn failed(&self) -> bool {
        crate::diag::has_errors(&lock(&self.diags))
    }

    /// Announces a long operation and reports on it while it runs.
    pub fn track<T>(&self, at: &Addr, addr: &str, action: Action, id: Option<(String, String)>, f: impl FnOnce() -> T) -> (T, Duration) {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        let start = Instant::now();
        let verb = match action {
            Action::Update => "modifying",
            Action::Delete => "destroying",
            Action::Read => "reading",
            _ => "creating",
        };
        lock(&self.running).insert(n, Running { at: at.clone(), addr: addr.into(), verb, action, id, start, next: Duration::from_secs(10) });
        let r = f();
        lock(&self.running).remove(&n);
        (r, start.elapsed())
    }

    /// Prints progress for slow operations until `done` is set.
    pub fn tick(&self, done: &AtomicBool) {
        while !done.load(Ordering::Relaxed) {
            std::thread::park_timeout(Duration::from_millis(500));
            self.renew_ephemerals();
            let mut lines = Vec::new();
            for r in lock(&self.running).values_mut() {
                let e = r.start.elapsed();
                if e >= r.next {
                    r.next += Duration::from_secs(10);
                    crate::ui::event(&r.at, crate::ui::Hook::Progress(r.action, e));
                    let id = r.id.as_ref().map_or(String::new(), |(k, v)| {
                        let n = v.chars().count();
                        let short: String = if n > 80 { v.chars().take(38).chain("...".chars()).chain(v.chars().skip(n - 39)).collect() } else { v.clone() };
                        format!("{k}={short}, ")
                    });
                    let s = e.as_secs();
                    lines.push((r.addr.clone(), format!("Still {}... [{id}{:02}m{:02}s elapsed]", r.verb, s / 60, s % 60)));
                }
            }
            lines.iter().for_each(|(a, l)| self.event(a, l, &None));
        }
    }

    // ---- Evaluation ----

    pub fn scope<'a>(&'a self, m: usize, path: &'a ModPath, rep: &'a Rep) -> At<'a> {
        At { core: self, m, path, rep, this: None, caller: None, test: false, within: None, user: None }
    }

    fn memo(&self, kind: u8, path: &ModPath, name: &Str, f: impl FnOnce() -> Result<Value, ()>) -> Result<Value, ()> {
        let k = (kind, path.clone(), name.clone());
        if let Some(v) = lock(&self.memo).get(&k) {
            return v.clone();
        }
        let v = f();
        // Another thread may have finished first; everyone must agree on the
        // result of functions such as uuid().
        lock(&self.memo).entry(k).or_insert(v).clone()
    }

    pub fn eval(&self, e: &Expr, s: &At) -> Result<Value, ()> {
        if !s.sound(&[(e, Vec::new())]) {
            return Err(());
        }
        eval::eval(e, s).map_err(|_| eval::failures(e, s, &[]).into_iter().for_each(|x| self.report(explain(x, e, s, &Vec::new()))))
    }

    /// Evaluates the local values of a module instance, used or not.
    pub fn every_local(&self, m: usize, path: &ModPath) {
        let rep = Rep::default();
        for l in self.cfg.modules[m].locals.values() {
            let s = self.scope(m, path, &rep);
            if let Ok(v) = self.eval(&l.expr, &s) {
                s.heed(v, l.expr.r);
            }
        }
    }

    pub fn variable(&self, m: usize, path: &ModPath, name: &Str) -> Result<Value, ()> {
        self.memo(0, path, name, || {
            let md = &self.cfg.modules[m];
            let v = &md.vars[name];
            let mut at = v.range;
            let given = match md.parent {
                None if self.any_input.load(Ordering::Relaxed) => Some(Value::unknown(v.ty.clone())),
                None => self.opts.vars.get(name).cloned(),
                Some(p) => {
                    let call = &self.cfg.modules[p].calls[&path[path.len() - 1].0];
                    let up = path[..path.len() - 1].to_vec();
                    match call.args.iter().find(|a| a.name == *name) {
                        Some(a) => {
                            at = a.expr.r;
                            let rep = self.rep_of(m, path)?;
                            // The warning is given here, but the variable keeps the marks.
                            let s = self.scope(p, &up, &rep);
                            let v = self.eval(&a.expr, &s)?;
                            s.heed(v.clone(), a.expr.r);
                            Some(v)
                        }
                        None => None,
                    }
                }
            };
            let given = given.filter(|g| v.nullable || !g.is_null());
            if let Some(why) = v.deprecated.as_ref().filter(|_| m == 0 && given.as_ref().is_some_and(|g| g.is_known() && !g.is_null())) {
                let mut d = Diag::warning("Deprecated variable got a value", why.clone()).at(v.deprecated_r);
                d.around = Some(v.range);
                self.report(d);
            }
            if let Some(a) = md.parent.and_then(|p| self.cfg.modules[p].calls[&path[path.len() - 1].0].args.iter().find(|a| a.name == *name)) {
                if !v.ephemeral && given.as_ref().is_some_and(|g| g.deep_marks() & EPHEMERAL != 0) {
                    self.report(Diag::error("Ephemeral value not allowed", "This input variable is not declared as accepting a ephemeral values, so it cannot be set to a result derived from an ephemeral value.").at(a.expr.r));
                    return Err(());
                }
            }
            let val = match (given, &v.default) {
                (Some(g), _) => match v.defaults.apply(&g).convert(&v.ty) {
                    Ok(x) => x,
                    Err(e) => {
                        let d = match crate::session::given_by(name).filter(|_| m == 0) {
                            Some(how) => format!("Unsuitable value for var.{name} {how}: {e}."),
                            None => format!("The given value is not suitable for {} declared at {}: {e}.", if m == 0 { format!("var.{name}") } else { format!("{}.var.{name}", mod_str(path)) }, place(v.range)),
                        };
                        self.report(Diag::error("Invalid value for input variable", d).at(at));
                        return Err(());
                    }
                },
                (None, Some(d)) => d.clone(),
                (None, None) if self.phase() == Phase::Validate => Value::unknown(v.ty.clone()),
                (None, None) => {
                    let (s, d) = if v.nullable {
                        ("No value for required variable", format!("The root module input variable {} is not set, and has no default value. Use a -var or -var-file command line argument to provide a value for this variable.", go_quote(name)))
                    } else {
                        ("Required variable not set", format!("The given value is not suitable for {} defined at {}: required variable may not be set to null.", format_args!("var.{name}"), place(v.range)))
                    };
                    self.report(Diag::error(s, d).at(v.range));
                    return Err(());
                }
            };
            let mark = if v.sensitive { SENSITIVE } else { Marks::default() } | if v.ephemeral { EPHEMERAL } else { Marks::default() };
            let val = val.marked(mark);
            lock(&self.memo).insert((0, path.clone(), name.clone()), Ok(val.clone()));
            let mut good = true;
            for (i, c) in v.validations.iter().enumerate() {
                let rep = Rep::default();
                let s = self.scope(m, path, &rep);
                let note = |st: Status, msg: String| self.note((m, path.clone(), Checked::Var(name.clone())), (false, i), st, msg);
                let Ok(ok) = self.eval(&c.cond, &s).map(|v| s.heed(v, c.cond.r)) else {
                    note(Status::Error, String::new());
                    good = false;
                    continue;
                };
                note(if ok.is_known() { Status::Pass } else { Status::Unknown }, String::new());
                // The message has to make sense even while the rule holds.
                let Ok(said) = self.message(c, &s) else {
                    good = false;
                    continue;
                };
                let ok = match self.truth(&ok, c, &s, "Invalid variable validation result", "Validation condition expression", "validation condition") {
                    Ok(x) => x,
                    Err(()) => {
                        note(Status::Error, String::new());
                        good = false;
                        continue;
                    }
                };
                if ok == Some(false) {
                    for (mark, kind, hide) in [(SENSITIVE, "sensitive", "the nonsensitive()"), (EPHEMERAL, "ephemeral", "the ephemeralasnull()")] {
                        if said.is_known() && said.deep_marks() & mark != 0 {
                            self.report(Diag::error(format!("Error message refers to {kind} values"), format!("The error expression used to explain this condition refers to {kind} values. Terraform will not display the resulting message.\n\nYou can correct this by removing references to {kind} values, or by carefully using {hide} function if the expression will not reveal the {kind} data.")).at(c.message.r));
                        }
                    }
                    let msg = self.wording(Ok(said));
                    note(Status::Fail, msg.clone());
                    let d = format!("{msg}\n\nThis was checked by the validation rule at {}.", place(c.range));
                    let r = if m == 0 { crate::session::placed_at(name).unwrap_or(v.range) } else { at };
                    let mut d = Diag::error("Invalid value for variable", d).at(r);
                    d.values = s.facts(&c.cond, None);
                    d.rule = Some(Box::new((path.clone(), Checked::Var(name.clone()))));
                    self.report(d);
                    good = false;
                }
            }
            if !good {
                lock(&self.memo).insert((0, path.clone(), name.clone()), Err(()));
                return Err(());
            }
            Ok(val)
        })
    }

    /// The message of a condition, after checking that it can be one.
    fn message(&self, c: &Validation, s: &At) -> Result<Value, ()> {
        let v = s.heed(self.eval(&c.message, s)?, c.message.r);
        if v.is_known() && v.deep_marks() & SENSITIVE == 0 {
            if let Err(e) = v.convert(&Type::Str) {
                self.report(Diag::error("Invalid error message", format!("Unsuitable value for error message: {e}.")).at(c.message.r));
                return Err(());
            }
        }
        Ok(v)
    }

    /// What a condition came to: true, false, or not yet known.
    fn truth(&self, v: &Value, c: &Validation, s: &At, summary: &str, subject: &str, noun: &str) -> Result<Option<bool>, ()> {
        let wrong = |detail: String| {
            let mut d = Diag::error(summary, detail).at(c.cond.r);
            d.values = s.facts(&c.cond, None);
            self.report(d);
            Err(())
        };
        if !v.is_known() {
            return Ok(None);
        }
        if v.is_null() {
            return wrong(format!("{subject} must return either true or false, not null."));
        }
        match v.convert(&Type::Bool) {
            Ok(b) => Ok(b.as_bool()),
            Err(e) => wrong(format!("Invalid {noun} result value: {e}.")),
        }
    }

    /// An evaluated error message as text.
    pub fn wording(&self, v: Result<Value, ()>) -> String {
        match v {
            Ok(v) if v.deep_marks() & (SENSITIVE | EPHEMERAL) != 0 => "The error message included a sensitive value, so it will not be displayed.".into(),
            Ok(v) => v.convert(&Type::Str).ok().and_then(|v| v.as_str().map(|s| s.trim().to_string())).unwrap_or("Failed to evaluate condition error message.".into()),
            Err(()) => String::new(),
        }
    }

    fn note(&self, of: (usize, ModPath, Checked), at: (bool, usize), st: Status, msg: String) {
        lock(&self.checks).entry(of).or_default().insert(at, (st, msg));
    }

    /// Checks conditions, reporting those that do not hold.
    pub fn check(&self, conds: &[Validation], what: &str, addr: Option<&str>, s: &At, error: bool, of: (usize, &ModPath, Checked)) -> bool {
        let mut good = true;
        let post = what.ends_with("postcondition");
        for (i, c) in conds.iter().enumerate() {
            let note = |st: Status, msg: String| self.note((of.0, of.1.clone(), of.2.clone()), (post, i), st, msg);
            let v = match self.eval(&c.cond, s) {
                Ok(v) => s.heed(v, c.cond.r),
                Err(()) => {
                    note(Status::Error, String::new());
                    good = false;
                    continue;
                }
            };
            note(if v.is_known() { Status::Pass } else { Status::Unknown }, String::new());
            if !v.is_known() && matches!(of.2, Checked::Check(_)) && self.phase() == Phase::Plan {
                let mut d = Diag::warning("Check block assertion known after apply", "The condition could not be evaluated at this time, a result will be known when this plan is applied.").at(c.cond.r);
                d.values = s.facts(&c.cond, None);
                d.rule = Some(Box::new((of.1.clone(), of.2.clone())));
                self.report(d);
            }
            let Ok(said) = self.message(c, s) else {
                good = false;
                continue;
            };
            let mut hidden = false;
            for (mark, kind, hide) in [(SENSITIVE, "sensitive", "carefully using the nonsensitive() function if the expression will not reveal the sensitive data"), (EPHEMERAL, "ephemeral", "using the ephemeralasnull() function on the references to not reveal ephemeral data")] {
                if !hidden && said.is_known() && said.deep_marks() & mark != 0 {
                    hidden = true;
                    let d = format!("The error expression used to explain this condition refers to {kind} values, so Terraform will not display the resulting message.\n\nYou can correct this by removing references to {kind} values, or by {hide}.");
                    self.report(Diag { error: false, ..Diag::error(format!("Error message refers to {kind} values"), d) }.at(c.message.r));
                }
            }
            let msg = match hidden {
                true => "This check failed, but has an invalid error message as described in the other accompanying messages.".to_string(),
                false => self.wording(Ok(said)),
            };
            let Ok(holds) = self.truth(&v, c, s, "Invalid condition result", "Condition expression", "condition") else {
                note(Status::Error, String::new());
                good = false;
                continue;
            };
            if holds == Some(false) {
                note(Status::Fail, msg.clone());
                let mut d = Diag { error, ..Diag::error(format!("{what} failed"), msg) }.at(c.cond.r);
                // A failed precondition or postcondition points at its rule only.
                d.addr = addr.filter(|_| !what.ends_with("condition")).map(String::from);
                d.values = s.facts(&c.cond, None);
                d.rule = Some(Box::new((of.1.clone(), of.2.clone())));
                self.report(d);
                good &= !error;
            }
        }
        good
    }

    fn local(&self, m: usize, path: &ModPath, name: &Str) -> Result<Value, ()> {
        self.memo(1, path, name, || {
            let e = &self.cfg.modules[m].locals[name].expr;
            let mut own = Vec::new();
            e.refs(&mut |root, steps, r| {
                if &**root == "local" && matches!(steps.first(), Some(Step::Attr(n, _)) if n == name) {
                    own.push(r);
                }
            });
            if own.is_empty() {
                let rep = Rep::default();
                let s = self.scope(m, path, &rep);
                return self.eval(e, &s).map(|v| s.heed(v, e.r));
            }
            let at = crate::state::mod_str(path);
            let me = format!("{at}{}local.{name}", if at.is_empty() { "" } else { "." });
            own.into_iter().for_each(|r| self.report(Diag::error("Self-referencing local value", format!("Local value {me} cannot use its own result as part of its expression.")).at(r)));
            Err(())
        })
    }

    pub fn output(&self, m: usize, path: &ModPath, name: &Str) -> Result<Value, ()> {
        self.memo(2, path, name, || {
            let o = &self.cfg.modules[m].outputs[name];
            if let Some(v) = self.mocks.output(path, name) {
                return Ok(v.marked(if o.sensitive { SENSITIVE } else { Marks::default() } | if o.ephemeral { EPHEMERAL } else { Marks::default() }));
            }
            // Test runs may use a module whose own outputs are deprecated.
            if m == 0 && o.deprecated.is_some() && !self.quiet {
                self.report(Diag::error("Root module output deprecated", "Root module outputs cannot be deprecated, as there is no higher-level module to inform of the deprecation.").at(o.range));
                return Err(());
            }
            let rep = Rep::default();
            let s = self.scope(m, path, &rep);
            if !self.check(&o.preconditions, "Module output value precondition", None, &s, !self.opts.refresh_only, (m, path, Checked::Output(name.clone()))) {
                return Err(());
            }
            // `TF_WARN_OUTPUT_ERRORS` carries on past an output that cannot be
            // worked out, leaving it unknown.
            let lenient = std::env::var_os("TF_WARN_OUTPUT_ERRORS").is_some_and(|v| !v.is_empty());
            let mut v = match leniently(lenient, || self.eval(&o.expr, &s)) {
                Ok(v) => v,
                Err(()) if lenient => Value::unknown(o.ty.as_ref().map_or(Type::Dyn, |(t, _)| t.clone())),
                Err(()) => return Err(()),
            };
            // Test runs and stacks use modules that do hand these out.
            if m == 0 && o.ephemeral && !self.quiet {
                self.report(Diag::error("Ephemeral output not allowed", "Ephemeral outputs are not allowed in context of a root module").at(o.range));
                return Err(());
            }
            if !o.ephemeral && v.deep_marks() & EPHEMERAL != 0 {
                self.report(Diag::error("Ephemeral value not allowed", "This output value is not declared as returning an ephemeral value, so it cannot be set to a result derived from an ephemeral value.").at(o.expr.r));
                return Err(());
            }
            // What the root module hands out is looked through; what another
            // module hands on keeps the marks inside it.
            if o.deprecated.is_none() {
                v = match m {
                    0 if self.phase() == Phase::Apply => v.undeprecated(true),
                    0 => s.heed_all(v, &o.expr),
                    _ => s.heed(v, o.expr.r),
                };
            } else {
                v = v.undeprecated(true);
            }
            if let Some((ty, defaults)) = &o.ty {
                v = defaults.apply(&v).convert(ty).map_err(|m| {
                    let mut d = Diag::error("Invalid output value", format!("The value expression does not match this output value's type constraint: {m}.")).at(o.expr.r);
                    d.values = s.facts(&o.expr, None);
                    self.report(d)
                })?;
            }
            if o.ephemeral {
                v = v.marked(EPHEMERAL);
            }
            if o.sensitive {
                return Ok(v.marked(SENSITIVE));
            }
            if m == 0 && v.deep_marks() & SENSITIVE != 0 {
                self.report(Diag::error("Output refers to sensitive values", "To reduce the risk of accidentally exporting sensitive data that was intended to be only internal, Terraform requires that any root module output containing sensitive data be explicitly marked as sensitive, to confirm your intent.\n\nIf you do intend to export this data, annotate the output value as sensitive by adding the following argument:\n    sensitive = true").at(o.range));
                return Err(());
            }
            Ok(v)
        })
    }

    fn rep_of(&self, m: usize, path: &ModPath) -> Result<Rep, ()> {
        Ok(self.instances(m)?.iter().find(|(p, _)| p == path).map(|(_, r)| r.clone()).unwrap_or_default())
    }

    /// Every instance of a module.
    pub fn instances(&self, m: usize) -> Result<ModInsts, ()> {
        let md = &self.cfg.modules[m];
        let Some(p) = md.parent else { return Ok(Arc::new(vec![(Vec::new(), Rep::default())])) };
        if let Some(r) = lock(&self.expansions).get(&m) {
            return r.clone();
        }
        let run = || {
            let name = &md.path[md.path.len() - 1];
            let c = &self.cfg.modules[p].calls[name];
            let mut out = Vec::new();
            for (up, _) in self.instances(p)?.iter() {
                for (k, rep) in self.expand(c.count.as_ref(), c.for_each.as_ref(), &self.scope(p, up, &Rep::default()))? {
                    let mut path = up.clone();
                    path.push((name.clone(), k));
                    out.push((path, rep));
                }
            }
            Ok(Arc::new(out))
        };
        let r = run();
        lock(&self.expansions).entry(m).or_insert(r).clone()
    }

    /// The instances of a resource: none if it is disabled.
    pub fn expand_res(&self, r: &crate::config::Resource, s: &At) -> Result<Vec<(Key, Rep)>, ()> {
        if let Some(e) = &r.enabled {
            let v = s.heed(self.eval(e, s)?, e.r);
            // Validation looks inside whether or not it is switched on.
            if self.phase() != Phase::Validate {
                let on = if v.marks & EPHEMERAL != 0 { None } else { v.unmark_deep().convert(&Type::Bool).ok().and_then(|v| v.as_bool()) };
                match on {
                    Some(true) => {}
                    Some(false) => return Ok(Vec::new()),
                    None => {
                        self.report(Diag::error("Invalid enabled argument", "The enabled argument must be a boolean that is known during planning, not null, unknown or ephemeral.").at(e.r));
                        return Err(());
                    }
                }
            }
        }
        self.expand(r.count.as_ref(), r.for_each.as_ref(), s)
    }

    /// The provider configuration, down to the instance, of one object of a
    /// resource.
    pub fn instance_provider(&self, m: usize, a: &Addr, rep: &Rep) -> Result<ProvRef, ()> {
        let mut out = crate::graph::resource_provider(&self.cfg, m, &a.res);
        let Some(r) = self.cfg.modules[m].resources.get(&a.res) else { return Ok(out) };
        // The key is written either on the resource or where a module on the
        // way was handed the configuration.
        let mut key: crate::graph::ProvKey = (crate::config::local_provider(&a.res, r), r.provider.as_ref().and_then(|p| p.1.clone()));
        let mut at = m;
        let mut found: Option<(&Expr, usize, ModPath, Rep)> = r.provider_key.as_ref().map(|e| (e, m, a.module.clone(), rep.clone()));
        while found.is_none() && at != out.module {
            let md = &self.cfg.modules[at];
            let (Some(p), Some(name)) = (md.parent, md.path.last()) else { break };
            let call = &self.cfg.modules[p].calls[name];
            if let Some(e) = call.provider_keys.get(&key) {
                let own = a.module[..md.path.len()].to_vec();
                let rep = self.instances(at)?.iter().find(|(path, _)| *path == own).map(|i| i.1.clone()).unwrap_or_default();
                found = Some((e, p, own[..own.len() - 1].to_vec(), rep));
            }
            key = call.providers.get(&key).cloned().unwrap_or(key);
            at = p;
        }
        if let Some((e, m, path, rep)) = found {
            let v = self.eval(e, &self.scope(m, &path, &rep))?;
            let text = if v.marks & (EPHEMERAL | SENSITIVE) != 0 { None } else { v.unmark_deep().convert(&Type::Str).ok().and_then(|v| v.as_str().map(Str::from)) };
            let Some(text) = text else {
                self.report(Diag::error("Invalid provider instance key", "The key of a provider instance must be a string that is known during planning, not null, sensitive or ephemeral.").at(e.r));
                return Err(());
            };
            out.inst = Some(text);
        }
        Ok(out)
    }

    /// Evaluates `count` or `for_each` into instance keys.
    pub fn expand(&self, count: Option<&Expr>, each: Option<&Expr>, s: &At) -> Result<Vec<(Key, Rep)>, ()> {
        let bad = |s: &str, d: String, r: Range| {
            self.report(Diag::error(s, d).at(r));
            Err(())
        };
        let validating = self.phase() == Phase::Validate;
        if let Some(e) = count {
            let v = s.heed(self.eval(e, s)?, e.r);
            let bad = |d: &str| bad("Invalid count argument", d.into(), e.r);
            if v.marks & EPHEMERAL != 0 {
                return bad("The given \"count\" is derived from an ephemeral value, which means that Terraform cannot persist it between plan/apply rounds. Use only non-ephemeral values to specify the number of resource instances.");
            }
            if validating && !v.is_known() {
                return Ok(vec![(Key::None, Rep { count: Some(Value::unknown(Type::Num)), each: None })]);
            }
            if v.is_null() {
                return bad("The given \"count\" argument value is null. An integer is required.");
            }
            let n = match v.convert(&Type::Num) {
                Ok(n) => n,
                Err(m) => {
                    let mut d = Diag::error("Incorrect value type", format!("Invalid expression value: {m}.")).at(e.r);
                    d.values = s.facts(e, None);
                    self.report(d);
                    return Err(());
                }
            };
            if n.as_num().is_none() && self.partial {
                return Ok(vec![(Key::Str(crate::state::UNKNOWN_KEY.into()), Rep { count: Some(Value::unknown(Type::Num).refine(|r| drop(r.not_null().lower(Some((crate::num::Num::Int(0), true)))))), each: None })]);
            }
            let Some(n) = n.as_num() else {
                return bad("The \"count\" value depends on resource attributes that cannot be determined until apply, so Terraform cannot predict how many instances will be created. To work around this, use the -target argument to first apply only the resources that the count depends on.");
            };
            let Some(n) = n.to_i64() else { return bad("The given \"count\" argument value is unsuitable: a whole number is required.") };
            if n < 0 {
                return bad("The given \"count\" argument value is unsuitable: must be greater than or equal to zero.");
            }
            return Ok((0..n).map(|i| (Key::Int(i), Rep { count: Some(Value::int(i)), each: None })).collect());
        }
        let Some(e) = each else { return Ok(vec![(Key::None, Rep::default())]) };
        let v = s.heed(self.eval(e, s)?, e.r);
        let bad = |d: String| bad("Invalid for_each argument", d, e.r);
        let wrong_type = || {
            let mut d = Diag::error("Invalid for_each argument", format!("The given \"for_each\" argument value is unsuitable: the \"for_each\" argument must be a map, or set of strings, and you have provided a value of type {}.", v.ty.friendly())).at(e.r);
            d.values = s.facts(e, None);
            self.report(d);
            Err(())
        };
        if v.deep_marks() & SENSITIVE != 0 && v.marks & SENSITIVE != 0 {
            return bad("Sensitive values, or values derived from sensitive values, cannot be used as for_each arguments. If used, the sensitive value could be exposed as a resource instance key.".into());
        }
        if v.marks & EPHEMERAL != 0 {
            return bad("The given \"for_each\" value is derived from an ephemeral value, which means that Terraform cannot persist it between plan/apply rounds. Use only non-ephemeral values to specify a resource's instance keys.".into());
        }
        let set = matches!(v.ty, Type::Set(_));
        let unknown = !v.is_known() || (set && v.seq().iter().any(|x| !x.is_known()));
        // A type that can never do is known to be wrong before the value is.
        if unknown && !matches!(v.ty, Type::Set(_) | Type::Map(_) | Type::Object(_) | Type::Dyn) {
            return wrong_type();
        }
        if unknown && validating {
            let s = || Value::unknown(Type::Str);
            return Ok(vec![(Key::None, Rep { count: None, each: Some((s(), Value::unknown(v.ty.elem().cloned().unwrap_or(Type::Dyn)))) })]);
        }
        if unknown && self.partial {
            let each = Value::unknown(v.ty.elem().cloned().unwrap_or(Type::Dyn));
            return Ok(vec![(Key::Str(crate::state::UNKNOWN_KEY.into()), Rep { count: None, each: Some((Value::unknown(Type::Str).not_null(), each)) })]);
        }
        if unknown {
            let (what, keys) = if set { ("set", "The \"for_each\" set includes values") } else { ("map", "The \"for_each\" map includes keys") };
            return bad(format!("{keys} derived from resource attributes that cannot be determined until apply, and so Terraform cannot determine the full set of keys that will identify the instances of this resource.\n\nWhen working with unknown values in for_each, it's better to {} where apply-time results are placed only in the map values.\n\nAlternatively, you could use the -target planning option to first apply only the resources that the for_each value depends on, and then apply a second time to fully converge.", if what == "set" { "use a map value where the keys are defined statically in your configuration and" } else { "define the map keys statically in your configuration and place apply-time results only in the map values, in particular" }));
        }
        if v.is_null() {
            return bad("The given \"for_each\" argument value is unsuitable: the given \"for_each\" argument value is null. A map, or set of strings is allowed.".into());
        }
        if let Some(m) = v.entries() {
            return Ok(m.iter().map(|(k, x)| (Key::Str(k.clone()), Rep { count: None, each: Some((Value::str(k), x.clone())) })).collect());
        }
        if !set {
            return wrong_type();
        }
        if let Some(x) = v.seq().iter().find(|x| x.as_str().is_none()) {
            self.report(Diag::error("Invalid for_each set argument", if x.is_null() {
                "The given \"for_each\" argument value is unsuitable: \"for_each\" sets must not contain null values.".into()
            } else {
                format!("The given \"for_each\" argument value is unsuitable: \"for_each\" supports maps and sets of strings, but you have provided a set containing type {}.", x.ty.friendly())
            }).at(e.r));
            return Err(());
        }
        Ok(v.seq().iter().map(|x| (Key::Str(x.as_str().unwrap_or("").into()), Rep { count: None, each: Some((x.clone(), x.clone())) })).collect())
    }

    fn resource(&self, m: usize, path: &ModPath, k: &ResKey) -> Value {
        let r = &self.cfg.modules[m].resources[k];
        let filled = self.put_off.get(&(m, k.clone())).map(|ty| {
            let mut all = lock(&self.values).get(&(path.clone(), k.clone())).cloned().unwrap_or_default();
            let keys = self.rep_of(m, path).and_then(|rep| self.expand_res(r, &self.scope(m, path, &rep))).unwrap_or_default();
            let changes = lock(&self.changes);
            for (key, _) in keys {
                let a = Addr { module: path.clone(), res: k.clone(), key: key.clone() };
                if !changes.contains_key(&(a, None)) {
                    all.entry(key).or_insert_with(|| Value::unknown(ty.clone()));
                }
            }
            all
        });
        let vals = lock(&self.values);
        let insts = filled.as_ref().or_else(|| vals.get(&(path.clone(), k.clone())));
        if self.phase() == Phase::Validate {
            return match insts.and_then(|i| i.get(&Key::None)) {
                Some(v) if r.count.is_none() && r.for_each.is_none() => v.clone(),
                _ => Value::unknown(Type::Dyn),
            };
        }
        // A disabled resource reads as null.
        if r.enabled.is_some() && insts.is_none_or(|i| !i.contains_key(&Key::None)) {
            return Value::null(Type::Dyn);
        }
        // Applying a saved plan, a resource with no instances and none to come
        // is known to be empty.
        let none = BTreeMap::new();
        let empty = insts.is_none() && self.from_plan && self.phase() == Phase::Apply && (r.count.is_some() || r.for_each.is_some())
            && !lock(&self.changes).values().any(|c| c.addr.res == *k && c.addr.module == *path);
        let Some(insts) = insts.or(empty.then_some(&none)) else { return Value::unknown(Type::Dyn) };
        // Nothing can be said of a set of instances that is still open.
        if insts.contains_key(&Key::Str(crate::state::UNKNOWN_KEY.into())) {
            return Value::unknown(Type::Dyn);
        }
        if r.count.is_some() {
            Value::tuple(insts.values().cloned().collect())
        } else if r.for_each.is_some() {
            Value::object(insts.iter().filter_map(|(k, v)| match k {
                Key::Str(s) => Some((s.clone(), v.clone())),
                _ => None,
            }).collect())
        } else {
            insts.get(&Key::None).cloned().unwrap_or(Value::unknown(Type::Dyn))
        }
    }

    /// The current value of one instance.
    pub fn value_of(&self, a: &Addr) -> Value {
        lock(&self.values).get(&(a.module.clone(), a.res.clone())).and_then(|m| m.get(&a.key)).cloned().unwrap_or(Value::unknown(Type::Dyn))
    }

    pub fn set_value(&self, a: &Addr, v: Value) {
        lock(&self.values).entry((a.module.clone(), a.res.clone())).or_default().insert(a.key.clone(), v);
    }

    fn waits_itself(&self, c: &Change) -> Option<Wait> {
        let provider = ProvRef::from_state(&self.cfg, &c.provider);
        if c.addr.is_open() {
            Some(Wait::Count)
        } else if self.waiting {
            Some(Wait::Needs)
        } else if provider.is_some_and(|p| self.external.iter().any(|((a, _), e)| *a == p.addr && e.is_unknown())) {
            Some(Wait::Provider)
        } else if lock(&self.held).contains(&c.addr) {
            Some(Wait::Absent)
        } else {
            None
        }
    }

    /// Why a planned change cannot be made yet, if it cannot.
    pub fn delays(&self, c: &Change, changes: &BTreeMap<(Addr, Option<String>), Change>) -> Option<Wait> {
        if !self.partial {
            return None;
        }
        let node = |c: &Change| self.graph.index.get(&(self.module_of(&c.addr.module)?, c.addr.res.clone())).copied();
        self.waits_itself(c).or_else(|| {
            let needs = &self.graph.all[node(c)?];
            changes.values().any(|d| node(d).is_some_and(|i| needs.contains(&i)) && self.waits_itself(d).is_some()).then_some(Wait::Needs)
        })
    }

    /// The configuration of a resource, if it still has any.
    pub fn cfg_of(&self, a: &Addr) -> Option<&crate::config::Resource> {
        self.cfg.modules[self.module_of(&a.module)?].resources.get(&a.res)
    }

    /// The module a runtime path belongs to, if still configured.
    pub fn module_of(&self, p: &ModPath) -> Option<usize> {
        self.cfg.modules.iter().position(|m| m.path.len() == p.len() && m.path.iter().zip(p).all(|(a, (b, _))| a == b))
    }

    // ---- Providers ----

    /// A running, configured provider. During validation it stays
    /// unconfigured.
    pub fn provider(&self, r: &ProvRef) -> Result<Arc<Provider>, ()> {
        if let Some(p) = self.external.get(&(r.addr.clone(), r.key.1.clone())).filter(|_| r.module == 0) {
            return Ok(p.clone());
        }
        let cell = lock(&self.providers).entry(r.clone()).or_default().clone();
        let mut cell = lock(&cell);
        if cell.is_none() {
            *cell = Some(self.start_provider(r));
        }
        match &*cell {
            Some(Ok((p, _))) => Ok(p.clone()),
            _ => Err(()),
        }
    }

    /// The provider of one object, which a test may have replaced.
    pub fn provider_for(&self, r: &ProvRef, kind: crate::mock::Kind, a: &Addr) -> Result<Arc<Provider>, ()> {
        let p = self.provider(r)?;
        Ok(match self.mocks.fill(kind, a, r) {
            Some(f) if self.phase() != Phase::Validate => Arc::new(Provider::mocked(p, Arc::new(crate::mock::Mock { items: [((kind, a.res.ty.clone()), f.clone())].into() }))),
            _ => p,
        })
    }

    fn start_provider(&self, r: &ProvRef) -> Result<(Arc<Provider>, bool), ()> {
        let none = BTreeSet::new();
        let ready = if self.phase() == Phase::Validate { None } else { lock(&self.idle).remove(r) };
        let p = match ready {
            Some(p) => p,
            None => Arc::new(Provider::start(&r.addr, self.plugins.get(&r.addr).map(|p| &**p), self.need.get(&r.addr).unwrap_or(&none)).map_err(|d| self.report_all(d))?),
        };
        let (conf, mock) = self.conf_of(r);
        if let Some(m) = mock {
            return Ok((Arc::new(Provider::mocked(p, m)), true));
        }
        let empty = Body::default();
        let (body, range) = conf.map_or((&empty, None), |c| (&c.body, Some(c.range)));
        let rep = Rep::default();
        let path = self.cfg.modules[r.module].path.iter().map(|n| (n.clone(), Key::None)).collect::<ModPath>();
        let name = r.state_string(&self.cfg);
        if self.phase() == Phase::Validate && conf.is_none() {
            return Ok((p, false));
        }
        let mut rep = rep;
        if let Some(e) = conf.and_then(|c| c.for_each.as_ref()) {
            let validating = self.phase() == Phase::Validate;
            // Without an instance there is only the schema to be had.
            if r.inst.is_none() && !validating {
                return Ok((p, false));
            }
            let all = self.expand(None, Some(e), &self.scope(r.module, &path, &Rep::default()))?;
            if let Some(inst) = &r.inst {
                let Some((_, one)) = all.into_iter().find(|(k, _)| matches!(k, Key::Str(k) if k == inst)) else {
                    self.report(Diag::error("Provider instance not present", format!("There is no instance {} of {name}. A resource still needs it, so its key has to stay in the provider's for_each until that resource is destroyed.", go_quote(inst))).at(e.r));
                    return Err(());
                };
                rep = one;
            } else {
                rep = Rep { count: None, each: Some((Value::unknown(Type::Str).not_null(), Value::unknown(Type::Dyn))) };
            }
        }
        let scope = self.scope(r.module, &path, &rep);
        let v = decode(body, &p.config, range.unwrap_or_default(), if conf.is_some_and(|c| c.test) { &self.mocks.names } else { &scope }, &Vars::new());
        let v = v.map_err(|d| d.into_iter().for_each(|mut d| {
            if range.is_none() {
                d = Diag::error("Invalid provider configuration", format!("Provider {} requires explicit configuration. Add a provider block to the root module and configure the provider's required arguments as described in the provider documentation.", go_quote(&r.addr.to_string())));
            }
            self.report(d)
        }))?;
        let known = v.wholly_known();
        let at = range.map(|h| (body, h));
        let seen = crate::policy::active().then(|| v.clone());
        let v = p.validate_config(v.unmark_deep()).map_err(|d| {
            self.report_provider(d, &name, at);
        })?;
        if self.phase() != Phase::Validate && self.report_provider(p.configure(&v), &name, at) {
            return Err(());
        }
        if let Some(seen) = seen.filter(|_| self.phase() != Phase::Validate) {
            let version = crate::registry::load_locks(std::path::Path::new(".")).0.get(&r.addr).map_or(String::new(), |l| l.version.to_string());
            if self.opts.destroy && self.phase() == Phase::Plan {
                crate::policy::provider_later(&name, &r.addr, r.key.1.as_deref(), &version, &seen, range);
            } else {
                crate::policy::provider(&name, &r.addr, r.key.1.as_deref(), &version, &seen, range);
            }
        }
        Ok((p, known && self.phase() != Phase::Validate))
    }

    /// What a module's `provider_meta` block has to say to a provider, ready
    /// to be sent.
    pub fn meta(&self, m: usize, p: &Provider) -> Vec<u8> {
        let (md, Some(s)) = (&self.cfg.modules[m], &p.meta) else { return Vec::new() };
        let Some((_, body, range)) = md.metas.iter().find(|(n, _, _)| md.provider_addr(n) == p.addr) else { return Vec::new() };
        match decode(body, s, *range, &crate::config::Static, &Vars::new()) {
            Ok(v) => {
                let msg = crate::wire::Msg::new().value(1, &v.unmark_deep(), &s.ty()).0;
                crate::wire::field(&msg, 1).map_or(Vec::new(), |f| f.bytes().to_vec())
            }
            Err(d) => {
                self.report_all(d);
                Vec::new()
            }
        }
    }

    pub fn schema(&self, p: &Provider, k: &ResKey, at: Option<Range>) -> Result<Arc<Block>, ()> {
        p.schema(&(k.data, k.ty.clone())).ok_or_else(|| {
            let kind = if k.data { "data source" } else { "resource type" };
            let ty = go_quote(&k.ty);
            let hint = match p.schema(&(!k.data, k.ty.clone())) {
                Some(_) if k.data => format!("\n\nDid you intend to use the managed resource type {ty}? If so, declare this using a \"resource\" block instead of a \"data\" block."),
                Some(_) => format!("\n\nDid you intend to use the data source {ty}? If so, declare this using a \"data\" block instead of a \"resource\" block."),
                None => crate::decode::suggest(&k.ty, p.types(k.data).iter().map(|t| &**t)),
            };
            let mut d = Diag::error(format!("Invalid {kind}"), format!("The provider {} does not support {kind} {ty}.{hint}", p.addr.display()));
            d.range = at.map(type_label);
            self.report(d);
        })
    }

    pub fn stop_providers(&self) {
        let all: Vec<ProviderCell> = lock(&self.providers).values().cloned().collect();
        for c in all {
            // A provider still starting has nothing to interrupt.
            let p = c.try_lock().ok().and_then(|c| match &*c {
                Some(Ok((p, _))) => Some(p.clone()),
                _ => None,
            });
            if let Some(p) = p {
                p.stop();
            }
        }
    }
}

/// The first label of a block, given its header.
pub fn type_label(r: Range) -> Range {
    let at = crate::hcl::source(r.file).and_then(|s| {
        let t = s.text.get(r.start as usize..r.end as usize)?;
        let a = t.find('"')?;
        let b = a + 1 + t[a + 1..].find('"')?;
        Some((r.start + a as u32, r.start + b as u32 + 1))
    });
    at.map_or(r, |(start, end)| Range { start, end, ..r })
}

/// `file:line,col-col` for use inside messages.
pub fn place(r: Range) -> String {
    let Some(s) = hcl::source(r.file) else { return String::new() };
    let ((l1, c1), (l2, c2)) = (line_col(&s.text, r.start), line_col(&s.text, r.end));
    if l1 == l2 { format!("{}:{l1},{c1}-{c2}", s.name) } else { format!("{}:{l1},{c1}-{l2},{c2}", s.name) }
}

/// The point of view expressions are evaluated from.
pub struct At<'a> {
    pub core: &'a Core,
    pub m: usize,
    path: &'a ModPath,
    rep: &'a Rep,
    pub this: Option<Value>,
    /// The object an action is run for.
    caller: Option<Value>,
    /// Whether names of test files are available, too.
    pub test: bool,
    /// The check block that the expression belongs to.
    pub within: Option<&'a str>,
    /// The object whose configuration is being evaluated.
    user: Option<&'a str>,
}

/// Marks every deprecated attribute and block inside a resource's object.
fn mark_parts(v: Value, s: &Block, name: &str) -> Value {
    if !s.has_deprecation() {
        return v;
    }
    v.map_members(&mut |n, x| {
        let path = format!("{name}.{n}");
        let (mut x, why) = match (s.attrs.get(n), s.blocks.get(n)) {
            (Some(a), _) => (x.clone(), a.deprecated.as_ref().map(|w| ("attribute", w))),
            (_, Some(b)) => (each_object(x, &b.block, &path), b.block.deprecated.as_ref().map(|w| ("block", w))),
            _ => (x.clone(), None),
        };
        if let Some((what, why)) = why {
            x.marks |= Marks::deprecated(&explanation(why, what, n), &path);
        }
        x
    })
}

/// `mark_parts` for the one object or the many that a nested block holds.
fn each_object(v: &Value, s: &Block, name: &str) -> Value {
    match &v.ty {
        Type::Object(_) if v.entries().is_some_and(|m| m.keys().any(|k| s.attrs.contains_key(k) || s.blocks.contains_key(k))) => mark_parts(v.clone(), s, name),
        _ => v.clone().map_members(&mut |i, x| mark_parts(x.clone(), s, &format!("{name}[{i}]"))),
    }
}

fn explanation(why: &str, what: &str, path: &str) -> String {
    match why.is_empty() {
        true => format!("Deprecated resource {what} {} used. Refer to the provider documentation for details.", go_quote(path)),
        false => why.to_string(),
    }
}

/// The first deprecated attribute or block that `steps` lead into.
fn deprecated_part(s: &Block, name: &str, steps: &[Step]) -> Option<(String, String)> {
    let (mut attrs, mut blocks) = (&s.attrs, Some(&s.blocks));
    let mut path = String::new();
    for step in steps {
        let n = match step {
            Step::Index(v, _) => {
                path += &key(v);
                continue;
            }
            Step::Attr(n, _) => n,
        };
        path += &format!(".{n}");
        let (what, why) = match (attrs.get(n), blocks.and_then(|b| b.get(n))) {
            (Some(a), _) => {
                blocks = None;
                match &a.nested {
                    Some(n) => attrs = &n.attrs,
                    None if a.deprecated.is_none() => return None,
                    None => {}
                }
                ("attribute", &a.deprecated)
            }
            (_, Some(b)) => {
                (attrs, blocks) = (&b.block.attrs, Some(&b.block.blocks));
                ("block", &b.block.deprecated)
            }
            _ => return None,
        };
        if let Some(why) = why {
            return Some((explanation(why, what, &path[1..]), format!("{name}{path}")));
        }
    }
    None
}

/// An index as part of an address.
fn key(v: &Value) -> String {
    v.as_str().map_or_else(|| format!("[{}]", v.to_plain_json().compact()), |t| format!("[{}]", go_quote(t)))
}

/// Variables available inside a template file.
struct Template<'a> {
    vars: &'a Value,
    outer: &'a dyn Scope,
    /// `templatefile` may read further files; `templatestring` may not.
    files: bool,
}

/// Functions whose results depend on what is on disk.
const FILE_FUNCTIONS: &[&str] = &[
    "file", "fileexists", "fileset", "filebase64", "filebase64sha256", "filebase64sha512", "filemd5", "filesha1",
    "filesha256", "filesha512", "templatefile",
];

impl Scope for Template<'_> {
    fn renders(&self) -> bool {
        false
    }

    fn resolve(&self, root: &Str, _: &[Step], r: Range) -> Res<(Value, usize)> {
        match self.vars.entries().and_then(|m| m.get(root)) {
            Some(v) => Ok((v.clone(), 0)),
            None => err("Invalid function argument", format!("vars map does not contain key {}", go_quote(root)), r),
        }
    }

    fn call(&self, name: &str, args: &[Value]) -> Result<Value, FnErr> {
        let bare = name.strip_prefix("core::").unwrap_or(name);
        let why = if matches!(bare, "templatefile" | "templatestring") {
            Some(format!("cannot recursively call {bare} from inside another template function"))
        } else if !self.files && FILE_FUNCTIONS.contains(&bare) {
            Some(format!("cannot use filesystem access functions like {bare} in templatestring templates; consider passing the function result as a template variable instead"))
        } else {
            None
        };
        if let Some(why) = why {
            return Err(FnErr { refused: true, ..FnErr::new(why) });
        }
        self.outer.call(name, args)
    }
}

pub fn template(name: &str, text: &str, vars: &Value, files: bool, outer: &dyn Scope) -> Result<Value, FnErr> {
    if vars.is_null() {
        return Err(FnErr::arg(1, "argument must not be null"));
    }
    if !vars.is_known() {
        return Ok(Value::unknown(Type::Dyn));
    }
    let Some(entries) = vars.entries() else {
        return Err(FnErr::arg(1, "invalid vars value: must be a map"));
    };
    if let Some(bad) = entries.keys().find(|k| !hcl::valid_identifier(k)) {
        return Err(FnErr::arg(1, format!("invalid template variable name {}: must start with a letter, followed by zero or more letters, digits, and underscores", go_quote(bad))));
    }
    let id = hcl::add_source(name, text);
    let show = |e: SynErr| match e.detail.starts_with("vars map does not contain key") {
        true => FnErr::arg(1, format!("{}, referenced at {}", e.detail, place(e.range))),
        false => FnErr::new(format!("{}: {}; {}", place(e.range), e.summary, e.detail)),
    };
    let e = hcl::parse_template(id).map_err(|x| {
        let mut x = show(x);
        if !files {
            x = FnErr::arg(0, format!("invalid template: {}", x.msg));
        }
        x
    })?;
    // Every variable the template mentions must be given, used or not.
    let mut missing = None;
    e.refs(&mut |root, _, r| {
        if missing.is_none() && !entries.contains_key(root) {
            missing = Some((root.clone(), r));
        }
    });
    if let Some((root, r)) = missing {
        return Err(FnErr::arg(1, format!("vars map does not contain key {}, referenced at {}", go_quote(&root), place(r))));
    }
    let v = eval::eval(&e, &Template { vars, outer, files }).map_err(show)?;
    if v.is_null() {
        return Err(FnErr::new(format!("{}: Template result is null; The result of the template is null, which is not a valid result for a templatestring call.", place(e.r))));
    }
    Ok(v.marked(vars.deep_marks()))
}

/// Calls a function, including those that need an evaluator of their own.
pub fn call(name: &str, args: &[Value], env: &Env, outer: &dyn Scope) -> Result<Value, FnErr> {
    let bare = name.strip_prefix("core::").unwrap_or(name);
    if !matches!(bare, "templatefile" | "templatestring") {
        return funcs::call(name, args, env);
    }
    let [src, vars] = args else { return Err(FnErr::new(format!("expected 2 arguments, got {}", args.len()))) };
    let marks = src.marks | vars.marks;
    let file = bare == "templatefile";
    if vars.is_null() {
        return Err(FnErr::arg(1, "argument must not be null"));
    }
    if !src.is_known() || !vars.is_known() {
        let ty = if file { Type::Dyn } else { Type::Str };
        return Ok(Value::unknown(ty).marked(marks));
    }
    let v = if file {
        if src.is_null() {
            return Err(FnErr::arg(0, "argument must not be null"));
        }
        let path = src.convert(&Type::Str).map_err(|e| FnErr::arg(0, e))?;
        let path = path.as_str().unwrap_or("");
        let text = funcs::read_text(path, env).map_err(|e| funcs::redact(e, args, env))?;
        template(path, &text, vars, true, outer)?
    } else {
        let Some(text) = src.as_str() else {
            return Err(FnErr::arg(0, "invalid template value: a string is required"));
        };
        let v = template("<templatestring argument>", text, vars, false, outer)?;
        v.convert(&Type::Str).map_err(|e| FnErr::new(format!("invalid template result: {e}")))?
    };
    Ok(v.marked(marks))
}

/// The call an error at `r` came from: the innermost one around it.
fn failing_call(e: &Expr, r: Range) -> Option<String> {
    let mut best: Option<(u32, String)> = None;
    e.visit(&mut |e| {
        if let hcl::Ek::Call { name, args, .. } = &e.k {
            let own = e.r.start <= r.start && r.end <= e.r.end && (e.r != r || !args.iter().any(|a| a.r == r));
            let size = e.r.end - e.r.start;
            if own && e.r.file == r.file && best.as_ref().is_none_or(|b| size <= b.0) {
                best = Some((size, name.to_string()));
            }
        }
    });
    best.map(|b| b.1)
}

/// Go's `%.10g`, the precision used for numbers inside messages.
fn brief(n: &str) -> String {
    let digits = n.chars().filter(char::is_ascii_digit).count();
    let Ok(f) = n.parse::<f64>() else { return n.into() };
    if digits <= 10 || f == 0.0 {
        return n.into();
    }
    let s = format!("{f:.9e}");
    let (m, x) = s.split_once('e').unwrap_or((&s, "0"));
    let x: i32 = x.parse().unwrap_or(0);
    let trim = |s: &str| if s.contains('.') { s.trim_end_matches('0').trim_end_matches('.').to_string() } else { s.to_string() };
    if (-4..10).contains(&x) {
        return trim(&format!("{f:.*}", (9 - x) as usize));
    }
    format!("{}e{}{:02}", trim(m), if x < 0 { '-' } else { '+' }, x.abs())
}

/// A value itself if it is short, or else what it is.
pub fn compact(v: &Value) -> String {
    if v.marks & SENSITIVE != 0 {
        return "(sensitive value)".into();
    }
    if v.marks & EPHEMERAL != 0 {
        return "(ephemeral value)".into();
    }
    if !v.is_known() {
        return "(not yet known)".into();
    }
    statement(v).map_or(String::new(), |s| s.strip_prefix("is ").unwrap_or(&s).to_string())
}

/// Describes a value in a few words, without revealing nested elements.
pub(crate) fn statement(v: &Value) -> Option<String> {
    if v.marks & (SENSITIVE | EPHEMERAL) != 0 {
        return None;
    }
    if !v.is_known() {
        return (v.ty != Type::Dyn).then(|| format!("is a {}", v.ty.friendly()));
    }
    if v.is_null() {
        return Some("is null".into());
    }
    let plain = v.to_plain_json();
    Some(match &v.ty {
        Type::Bool => format!("is {}", plain.compact()),
        Type::Num => format!("is {}", brief(&plain.compact())),
        Type::Str => format!("is {}", go_quote(v.as_str().unwrap_or(""))),
        Type::Object(_) => match v.entries().map(|m| (m.len(), m.keys().next())) {
            Some((1, Some(k))) => format!("is object with 1 attribute {}", go_quote(k)),
            Some((n, Some(_))) => format!("is object with {n} attributes"),
            _ => "is object with no attributes".into(),
        },
        ty => match v.entries().map_or_else(|| v.seq().len(), |m| m.len()) {
            0 => format!("is empty {}", ty.friendly()),
            1 => format!("is {} with 1 element", ty.friendly()),
            n => format!("is {} with {n} elements", ty.friendly()),
        },
    })
}

/// Values of the references in an expression, or in the part of it that
/// failed.
pub fn facts(e: &Expr, scope: &dyn Scope, vars: &crate::decode::Vars, part: Option<Range>) -> Vec<(String, String)> {
    let mut out = BTreeMap::new();
    e.refs(&mut |root, steps, r| {
        if part.is_some_and(|p| p.file != r.file || r.end <= p.start || p.end <= r.start) {
            return;
        }
        for n in (1..=steps.len()).rev() {
            let e = Expr { k: hcl::Ek::Ref(root.clone(), steps[..n].to_vec()), r };
            let Ok(v) = eval::eval_with(&e, scope, vars.clone()) else { continue };
            if let Some(s) = statement(&v) {
                let name = steps[..n].iter().fold(root.to_string(), |t, s| match s {
                    Step::Attr(a, _) => format!("{t}.{a}"),
                    Step::Index(k, _) => format!("{t}{}", key(k)),
                });
                out.insert(name, s);
            }
            return;
        }
    });
    out.into_iter().collect()
}

/// The report of a failed evaluation, with the values that were involved.
pub fn explain(x: hcl::SynErr, e: &Expr, scope: &dyn Scope, vars: &crate::decode::Vars) -> Diag {
    let r = x.range;
    let mut d = Diag::from(x);
    if !d.summary.is_empty() {
        d.values = facts(e, scope, vars, Some(r));
        if matches!(&*d.summary, "Invalid function argument" | "Error in function call" | "Not enough function arguments" | "Too many function arguments") {
            d.call = failing_call(e, r);
        }
    }
    d
}

impl<'a> At<'a> {
    pub fn facts(&self, e: &Expr, part: Option<Range>) -> Vec<(String, String)> {
        facts(e, self, &Vec::new(), part)
    }

    pub fn of(mut self, who: &'a str) -> Self {
        self.user = Some(who);
        self
    }

    /// Warns about using the value of something deprecated.
    fn obsolete(&self, why: String, origin: String, r: Range) {
        if self.core.cfg.hushed(self.m) {
            return;
        }
        let d = Diag { addr: self.user.map(String::from), origin: Some(origin), ..Diag::warning("Deprecated value used", why).at(r) };
        // Validating, planning and applying each report a use for themselves.
        // Destroying looks at nothing beyond the validation before it.
        let again = match self.core.phase() {
            Phase::Validate => 0,
            _ if self.core.opts.destroy => return,
            Phase::Apply => 2,
            _ => 1,
        };
        let d = Diag { again, ..d };
        let mut all = lock(&self.core.diags);
        if !all.contains(&d) {
            all.push(d);
        }
    }

    /// Marks the deprecated parts of a resource's value, and the whole of it
    /// if the steps after its name lead into one of them.
    fn inspect(&self, v: Value, k: &ResKey, steps: &[Step]) -> Value {
        let core = self.core;
        let res = &core.cfg.modules[self.m].resources[k];
        let single = res.count.is_none() && res.for_each.is_none();
        let Ok(p) = core.provider(&crate::graph::resource_provider(&core.cfg, self.m, k)) else { return v };
        let Some(s) = p.schema(&(k.data, k.ty.clone())) else { return v };
        let base = Addr { module: self.path.clone(), res: k.clone(), key: Key::None }.to_string();
        let mut name = base.clone();
        let mut rest = steps;
        let known = core.phase() != Phase::Validate;
        let mut reached = single || known;
        if !single && known {
            match steps.split_first() {
                Some((Step::Index(i, _), more)) => {
                    name += &key(i);
                    rest = more;
                }
                _ => reached = false,
            }
        }
        let mut v = if single || !known {
            mark_parts(v, &s, &base)
        } else {
            // One object per instance, in a tuple or an object.
            v.map_members(&mut |i, x| {
                let k = match res.count.is_some() {
                    true => format!("[{i}]"),
                    false => format!("[{}]", go_quote(i)),
                };
                mark_parts(x.clone(), &s, &format!("{base}{k}"))
            })
        };
        if reached {
            if let Some((why, origin)) = deprecated_part(&s, &name, rest) {
                v.marks |= Marks::deprecated(&why, &origin);
            }
        }
        if let Some(why) = &s.deprecated {
            let why: &str = if why.is_empty() { "Deprecated resource used as value. Refer to the provider documentation for details." } else { why };
            v.marks |= Marks::deprecated(why, &name);
        }
        v
    }

    /// Warns of what is deprecated about a value itself, as whatever consumes
    /// it does, and takes those marks off.
    pub fn heed(&self, v: Value, r: Range) -> Value {
        for (why, origin) in v.marks.deprecations() {
            self.obsolete(why.to_string(), origin.to_string(), r);
        }
        v.undeprecated(false)
    }

    /// Like `heed`, for everything inside the value as well, pointing at the
    /// part of the expression each warning is about.
    pub fn heed_all(&self, v: Value, e: &Expr) -> Value {
        if v.deep_marks().0 <= 0xff {
            return v;
        }
        let v = self.heed(v, e.r);
        let within = |name: &str| -> &Expr {
            match &e.k {
                hcl::Ek::Tuple(es) => name.parse().ok().and_then(|i: usize| es.get(i)).unwrap_or(e),
                hcl::Ek::Object(items) => items.iter().find(|i| crate::eval::eval(&i.0, &crate::config::Static).ok().and_then(|k| k.as_str().map(|k| k == name)).unwrap_or_else(|| i.0.keyword().is_some_and(|k| k.as_ref() as &str == name))).map_or(e, |i| &i.1),
                _ => e,
            }
        };
        v.map_members(&mut |name, x| self.heed_all(x.clone(), within(name)))
    }

    pub fn in_check(mut self, name: &'a str) -> Self {
        self.within = Some(name);
        self
    }

    pub fn in_test(mut self) -> Self {
        self.test = true;
        self
    }

    pub fn with_self(mut self, v: Value) -> Self {
        self.this = Some(v);
        self
    }

    /// Makes the object an action is run for available.
    pub fn with_caller(mut self, v: Value) -> Self {
        self.this = Some(v.clone());
        self.caller = Some(v);
        self
    }

    fn module_name(&self) -> String {
        let p = &self.core.cfg.modules[self.m].path;
        if p.is_empty() { "the root module".into() } else { self.core.cfg.modules[self.m].path_str() }
    }

    fn undeclared<'k, T>(&self, what: &str, desc: String, got: &str, names: impl Iterator<Item = &'k Str>, tail: &str, r: Range) -> Res<T> {
        let hint = suggest(got, names.map(|n| &**n));
        err(&format!("Reference to undeclared {what}"), format!("{desc}{}", if hint.is_empty() { tail.to_string() } else { hint }), r)
    }

    fn module_call(&self, name: &Str, steps: &[Step], r: Range) -> Res<(Value, usize)> {
        let core = self.core;
        let md = &core.cfg.modules[self.m];
        let Some(c) = md.calls.get(name) else {
            return self.undeclared("module", format!("No module call named {} is declared in {}.", go_quote(name), self.module_name()), name, md.calls.keys(), "", r);
        };
        let outs = &core.cfg.modules[c.child].outputs;
        let hush = |()| silent(r);
        let one = |k: Key, o: &Str| {
            let mut p = self.path.clone();
            p.push((name.clone(), k));
            if core.phase() == Phase::Validate && p.last().is_some_and(|l| l.1 == Key::None) && (c.count.is_some() || c.for_each.is_some()) {
                return Ok(Value::unknown(Type::Dyn));
            }
            let mut v = core.output(c.child, &p, o).map_err(hush)?;
            // Validation knows of a module's outputs only what they declare.
            if core.phase() == Phase::Validate {
                v = v.undeprecated(true);
            }
            Ok(match &outs[o].deprecated {
                Some(why) if !core.cfg.hushed(self.m) => v.marked(Marks::deprecated(why, &format!("{}.{o}", mod_str(&p)))),
                _ => v,
            })
        };
        let missing = |o: &Str, r: Range| {
            let hint = suggest(o, outs.keys().map(|k| &**k));
            err("Unsupported attribute", format!("This object does not have an attribute named {}.{hint}", go_quote(o)), r)
        };
        let single = c.count.is_none() && c.for_each.is_none();
        match (single, steps) {
            (true, [Step::Attr(o, ar), ..]) => {
                return if outs.contains_key(o) { Ok((one(Key::None, o)?, 1)) } else { missing(o, *ar) };
            }
            (false, [Step::Index(k, _), Step::Attr(o, ar), ..]) if core.phase() != Phase::Validate => {
                let insts = core.instances(c.child).map_err(hush)?;
                let key = match (c.count.is_some(), k.as_str(), k.as_num().and_then(|n| n.to_i64())) {
                    (true, _, Some(i)) => Some(Key::Int(i)),
                    (false, Some(s), _) => Some(Key::Str(s.into())),
                    _ => None,
                };
                let exists = key.as_ref().is_some_and(|k| insts.iter().any(|(p, _)| p[..p.len() - 1] == self.path[..] && p[p.len() - 1].1 == *k));
                if let (true, Some(k)) = (exists, key) {
                    return if outs.contains_key(o) { Ok((one(k, o)?, 2)) } else { missing(o, *ar) };
                }
            }
            _ => {}
        }
        let whole = |k: Key| outs.keys().map(|o| Ok((o.clone(), one(k.clone(), o)?))).collect::<Res<BTreeMap<_, _>>>().map(Value::object);
        if single {
            return Ok((whole(Key::None)?, 0));
        }
        if core.phase() == Phase::Validate {
            return Ok((Value::unknown(Type::Dyn), 0));
        }
        let insts = core.instances(c.child).map_err(hush)?;
        let keys = insts.iter().filter(|(p, _)| p[..p.len() - 1] == self.path[..]).map(|(p, _)| p[p.len() - 1].1.clone());
        if keys.clone().any(|k| matches!(&k, Key::Str(s) if &**s == crate::state::UNKNOWN_KEY)) {
            return Ok((Value::unknown(Type::Dyn), 0));
        }
        if c.count.is_some() {
            return Ok((Value::tuple(keys.map(whole).collect::<Res<_>>()?), 0));
        }
        let m = keys.filter_map(|k| match &k {
            Key::Str(s) => Some((s.clone(), k.clone())),
            _ => None,
        }).map(|(s, k)| Ok((s, whole(k)?))).collect::<Res<_>>()?;
        Ok((Value::object(m), 0))
    }
}

impl Scope for At<'_> {
    fn passed(&self, v: Value, e: &Expr) -> Value {
        self.heed_all(v, e)
    }

    fn namespaced(&self, func: &str) -> Option<String> {
        self.core.namespaced(self.m, func)
    }

    fn check(&self, body: &Body, s: &Block) -> bool {
        if self.core.phase() != Phase::Validate {
            return true;
        }
        let mut all = Vec::new();
        crate::refcheck::gather(body, s, &[], &mut all);
        self.sound(&all)
    }

    fn resolve(&self, root: &Str, steps: &[Step], r: Range) -> Res<(Value, usize)> {
        let core = self.core;
        let md = &core.cfg.modules[self.m];
        let hush = |()| silent(r);
        let first = match steps.first() {
            Some(Step::Attr(n, _)) => Some(n),
            _ => None,
        };
        let need = |what: &str| err("Invalid reference", format!("The {} object cannot be accessed directly. Instead, access one of its attributes.", go_quote(what)), r);
        if self.test {
            match (&**root, first) {
                ("run", _) => return core.mocks.names.run(steps, r),
                ("output", Some(n)) if md.outputs.contains_key(n) => return Ok((core.output(self.m, self.path, n).map_err(hush)?, 1)),
                ("output", Some(n)) => return self.undeclared("output value", format!("An output value with the name {} has not been declared.", go_quote(n)), n, md.outputs.keys(), "", r),
                ("var", Some(n)) if !md.vars.contains_key(n) => {
                    if let Some(v) = core.mocks.names.vars.get(n) {
                        return Ok((v.clone(), 1));
                    }
                }
                _ => {}
            }
        }
        match (&**root, first) {
            ("var" | "local" | "module" | "path" | "terraform" | "each" | "count", None) => need(root),
            ("var", Some(n)) if md.vars.contains_key(n) => Ok((core.variable(self.m, self.path, n).map_err(hush)?, 1)),
            ("var", Some(n)) => self.undeclared("input variable", format!("An input variable with the name {} has not been declared.", go_quote(n)), n, md.vars.keys(), &format!(" This variable can be declared with a variable {} {{}} block.", go_quote(n)), r),
            ("local", Some(n)) if md.locals.contains_key(n) => Ok((core.local(self.m, self.path, n).map_err(hush)?, 1)),
            ("local", Some(n)) => self.undeclared("local value", format!("A local value with the name {} has not been declared.", go_quote(n)), n, md.locals.keys(), "", r),
            ("module", Some(n)) => self.module_call(n, &steps[1..], r).map(|(v, i)| (v, i + 1)),
            ("path", Some(n)) => {
                let slash = |p: &std::path::Path| p.display().to_string().replace('\\', "/");
                let dir = |p: &std::path::Path| if p.as_os_str().is_empty() { ".".into() } else { slash(p) };
                match &**n {
                    "module" => Ok((Value::str(dir(&md.dir)), 1)),
                    "root" => Ok((Value::str(dir(&core.cfg.modules[0].dir)), 1)),
                    "cwd" => Ok((Value::str(std::env::current_dir().map(|d| slash(&d)).unwrap_or_default()), 1)),
                    _ => err("Invalid \"path\" attribute", format!("The \"path\" object does not have an attribute named {}.{}", go_quote(n), suggest(n, ["cwd", "module", "root"].into_iter())), r),
                }
            }
            ("terraform", Some(n)) => match &**n {
                "env" => err("Invalid \"terraform\" attribute", "The terraform.env attribute was deprecated in v0.10 and removed in v0.12. The \"state environment\" concept was renamed to \"workspace\" in v0.12, and so the workspace name can now be accessed using the terraform.workspace attribute.", r),
                "workspace" => Ok((Value::str(&core.opts.workspace), 1)),
                "applying" => Ok((Value::bool(core.phase() == Phase::Apply).marked(EPHEMERAL), 1)),
                _ => err("Invalid \"terraform\" attribute", format!("The \"terraform\" object does not have an attribute named {}. The only supported attributes are terraform.workspace, the name of the currently-selected workspace, and terraform.applying, a boolean which is true only during apply.", go_quote(n)), r),
            },
            ("action", Some(_)) => err("Invalid reference", "Actions can not be referenced in this context. They can only be referenced from within a resource's lifecycle actions list.", r),
            ("count", Some(n)) if &**n == "index" => match &self.rep.count {
                Some(v) => Ok((v.clone(), 1)),
                None => err("Reference to \"count\" in non-counted context", "The \"count\" object can only be used in \"module\", \"resource\", and \"data\" blocks, and only when the \"count\" argument is set.", r),
            },
            ("count", Some(n)) => err("Invalid \"count\" attribute", format!("The \"count\" object does not have an attribute named {}. The only supported attribute is count.index, which is the index of each instance of a resource block that has the \"count\" argument set.", go_quote(n)), r),
            ("each", Some(n)) => match (&self.rep.each, &**n) {
                (Some((k, _)), "key") => Ok((k.clone(), 1)),
                (Some((_, v)), "value") => Ok((v.clone(), 1)),
                (Some(_), _) => err("Invalid \"each\" attribute", format!("The \"each\" object does not have an attribute named {}. The supported attributes are each.key and each.value, the current key and value pair of the \"for_each\" attribute set.", go_quote(n)), r),
                (None, "value") => err("each.value cannot be used in this context", "A reference to \"each.value\" has been used in a context in which it is unavailable, such as when the configuration no longer contains the value in its \"for_each\" expression. Remove this reference to each.value in your configuration to work around this error.", r),
                (None, _) => err("Reference to \"each\" in context without for_each", "The \"each\" object can be used only in \"module\" or \"resource\" blocks, and only when the \"for_each\" argument is set.", r),
            },
            ("self", _) => match &self.this {
                Some(v) => Ok((v.clone(), 0)),
                None => err("Invalid \"self\" reference", "The \"self\" object is not available in this context. This object can be used only in resource provisioner, connection, and postcondition blocks.", r),
            },
            ("caller", _) if !md.resources.keys().any(|k| &*k.ty == "caller") => match &self.caller {
                Some(v) => Ok((v.clone(), 0)),
                None => err("Invalid \"caller\" reference", "The \"caller\" object is not available in this context. This object can be used only in action blocks triggered from a resource instance.", r),
            },
            ("ephemeral", Some(ty)) => {
                let Some(Step::Attr(name, _)) = steps.get(1) else {
                    return err("Invalid reference", "The \"ephemeral\" object must be followed by two attribute names: the ephemeral resource type and the resource name.", r);
                };
                let k = (ty.clone(), name.clone());
                if !md.ephemerals.contains_key(&k) {
                    return err("Reference to undeclared resource", format!("An ephemeral resource {} {} has not been declared in {}.", go_quote(ty), go_quote(name), self.module_name()), r);
                }
                Ok((core.ephemeral(self.m, self.path, &k).map_err(hush)?, 2))
            }
            ("list", Some(ty)) if md.queries => {
                let Some(Step::Attr(name, _)) = steps.get(1) else {
                    return err("Invalid reference", "The \"list\" object must be followed by two attribute names: the list resource type and the resource name.", r);
                };
                match crate::query::value(core, ty, name) {
                    Some(v) => Ok((v, 2)),
                    None => self.undeclared("resource", format!("A list resource {} {} has not been declared in {}.", go_quote(ty), go_quote(name), self.module_name()), name, md.lists.iter().filter(|l| l.ty == *ty).map(|l| &l.name), "", r),
                }
            }
            _ => {
                let data = &**root == "data";
                let skip = (data || &**root == "resource") as usize;
                let at = |i: usize| match steps.get(i) {
                    Some(Step::Attr(n, _)) => Some(n),
                    _ => None,
                };
                let (ty, name) = if skip == 1 { (at(0), at(1)) } else { (Some(root), at(0)) };
                let (Some(ty), Some(name)) = (ty, name) else {
                    let d = if data { "The \"data\" object must be followed by two attribute names: the data source type and the resource name." } else { "A reference to a resource type must be followed by at least one attribute access, specifying the resource name." };
                    return err("Invalid reference", d, r);
                };
                let k = ResKey { data, ty: ty.clone(), name: name.clone() };
                if !md.resources.contains_key(&k) {
                    let kind = if data { "data" } else { "managed" };
                    let other = ResKey { data: true, ..k.clone() };
                    let tail = if !data && md.resources.contains_key(&other) { format!("\n\nDid you mean the data resource data.{ty}.{name}?") } else { String::new() };
                    return err("Reference to undeclared resource", format!("A {kind} resource {} {} has not been declared in {}.{tail}", go_quote(ty), go_quote(name), self.module_name()), r);
                }
                Ok((self.inspect(core.resource(self.m, self.path, &k), &k, &steps[1 + skip..]), 1 + skip))
            }
        }
    }

    fn call(&self, name: &str, args: &[Value]) -> Result<Value, FnErr> {
        if name.starts_with("provider::") {
            return self.core.provider_function(self.m, name, args);
        }
        let env = Env { base_dir: PathBuf::new(), plan_time: self.core.opts.plan_time, pure_only: self.core.phase() != Phase::Apply };
        call(name, args, &env, self)
    }
}
