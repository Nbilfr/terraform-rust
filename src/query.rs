//! `terraform query`: finds existing objects through `list` blocks.

use crate::session::Args;
use crate::config::{List, Resource};
use crate::core::{lock, Core, Phase, Rep, STOP};
use crate::decode::decode;
use crate::diag::{Diag, Diags};
use crate::decode::names;
use crate::graph::{provider_ref, walk, Walk};
use crate::hcl::{Body, Expr};
use crate::json::Json;
use crate::provider::{PDiag, Provider};
use crate::render::PStep;
use crate::schema::{Block, NestedBlock, Nesting};
use crate::session::Session;
use crate::state::{Key, State};
use crate::ui::{emit, obj};
use crate::value::{go_quote, Str, Type, Value};
use crate::wire::{dynamic_value, field, Msg};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Mutex;

/// How many results a list block asks for unless it says otherwise.
const LIMIT: i64 = 100;

struct Found {
    /// Where the block stands, then where its instance does.
    at: (usize, usize),
    addr: String,
    count: usize,
    config: String,
}

struct Query<'a> {
    core: &'a Core,
    found: Mutex<Vec<Found>>,
}

/// One instance of a list block, ready to run.
struct Job {
    key: Key,
    rep: Rep,
    at: usize,
}

fn lists(core: &Core) -> &[List] {
    &core.cfg.modules[0].lists
}

/// Which list blocks each one refers to, also by way of locals.
fn order(core: &Core) -> Result<Vec<Vec<usize>>, Diags> {
    let all = lists(core);
    let locals = &core.cfg.modules[0].locals;
    let deps: Vec<Vec<usize>> = all.iter().map(|l| {
        let mut out = BTreeSet::new();
        let mut left: Vec<&Expr> = l.res.count.iter().chain(&l.res.for_each).chain(&l.limit).chain(&l.include).collect();
        expressions(&l.res.body, &mut left);
        let mut seen: BTreeSet<Str> = BTreeSet::new();
        while let Some(e) = left.pop() {
            e.refs(&mut |root, steps, _| match (&**root, &names(steps)[..]) {
                ("list", [ty, name, ..]) => out.extend(all.iter().position(|x| x.ty == **ty && x.name == **name)),
                ("local", [n, ..]) if seen.insert((*n).clone()) => left.extend(locals.get(*n).map(|a| &a.expr)),
                _ => {}
            });
        }
        out.into_iter().collect()
    }).collect();
    if crate::graph::order(&deps).is_none() {
        let n = all.iter().map(|l| format!("list.{}.{}", l.ty, l.name)).collect::<Vec<_>>();
        return Err(Diag::error(format!("Cycle:\n  {}", n.join("\n  ")), "").into());
    }
    Ok(deps)
}

fn expressions<'b>(b: &'b Body, out: &mut Vec<&'b Expr>) {
    out.extend(b.attrs.iter().map(|a| &a.expr));
    b.blocks.iter().for_each(|b| expressions(&b.body, out));
}

impl Query<'_> {
    fn number(&self, e: &Expr, s: &crate::core::At) -> Result<Option<i64>, ()> {
        let bad = |d: &str| {
            self.core.report(Diag::error("Invalid limit argument", format!("The given \"limit\" argument value is unsuitable: {d}")).at(e.r));
            Err(())
        };
        let v = self.core.eval(e, s)?.unmark_deep();
        if !v.is_known() {
            return if self.core.phase() == Phase::Validate { Ok(None) } else { bad("value is not known.") };
        }
        if v.is_null() {
            return bad("the value is null. A number is required.");
        }
        match v.convert(&Type::Num).map(|n| n.as_num().and_then(|n| n.to_i64())) {
            Ok(Some(n)) if n < 0 => bad("must be greater than or equal to zero."),
            Ok(Some(n)) => Ok(Some(n)),
            Ok(None) => bad("a whole number is required."),
            Err(m) => bad(&format!("{m}.")),
        }
    }

    fn flag(&self, e: &Expr, s: &crate::core::At) -> Result<Option<bool>, ()> {
        let bad = |d: &str| {
            self.core.report(Diag::error("Invalid include_resource argument", format!("The given \"include_resource\" argument value is unsuitable: {d}")).at(e.r));
            Err(())
        };
        let v = self.core.eval(e, s)?.unmark_deep();
        if !v.is_known() {
            return if self.core.phase() == Phase::Validate { Ok(None) } else { bad("value is not known.") };
        }
        match v.convert(&Type::Bool).map(|b| b.as_bool()) {
            Ok(Some(b)) => Ok(Some(b)),
            Ok(None) => bad("the value is null. A bool is required."),
            Err(m) => bad(&format!("{m}.")),
        }
    }

    fn list(&self, i: usize, job: &Job) -> Result<(), ()> {
        let core = self.core;
        let l = &lists(core)[i];
        let r = &l.res;
        let name = format!("list.{}.{}{}", l.ty, l.name, job.key);
        let local = r.provider.clone().ok_or(())?;
        let prov = core.provider(&provider_ref(&core.cfg, 0, local.clone()))?;
        let Some(inner) = prov.section(9, &l.ty) else {
            core.report(Diag::error("Invalid list resource", format!("The provider {} does not support list resource {}.", prov.addr.display(), go_quote(&l.ty))).at(l.ty_r));
            return Err(());
        };
        let s = wrapped(&inner);
        let path = Vec::new();
        let scope = core.scope(0, &path, &job.rep);
        let config = decode(&r.body, &s, r.range, &scope, &Vec::new()).map_err(|d| d.into_iter().for_each(|d| core.report(d.on(&name))))?;
        let config = config.attr("config").filter(|c| !c.is_null()).unwrap_or_else(|| inner.empty());
        let plain = config.unmark_deep();
        let limit = l.limit.as_ref().map(|e| self.number(e, &scope)).transpose()?.unwrap_or(Some(LIMIT));
        let include = l.include.as_ref().map(|e| self.flag(e, &scope)).transpose()?.unwrap_or(Some(false));
        let writing = core.opts.generate.is_some();
        let place = Some((&r.body, r.range));
        if core.report_provider(prov.validate_list(&l.ty, &inner, &plain, include.map(|i| i || writing), limit), &name, place) {
            return Err(());
        }
        if core.phase() == Phase::Validate {
            return Ok(());
        }
        if !plain.wholly_known() {
            core.report(Diag::error("config is not known", ""));
            return Err(());
        }
        self.start(&name, &l.ty, &inner, &config);
        let sc = core.schema(&prov, &crate::config::ResKey { data: false, ty: l.ty.clone(), name: l.name.clone() }, Some(r.range))?;
        let (rows, d, end) = prov.list(&l.ty, &inner, &sc, &plain, include.unwrap_or(false) || writing, limit.unwrap_or(LIMIT));
        if let Err(e) = end {
            core.report(Diag::error(e, ""));
            return Err(());
        }
        if core.report_provider(d, &name, place) {
            return Err(());
        }
        let mut made = Vec::new();
        if writing {
            let label = match local {
                (n, Some(a)) => format!("{n}.{a}"),
                (n, None) => n.to_string(),
            };
            let stem = if job.key == Key::None { l.name.to_string() } else { format!("{}_{}", l.name, job.at) };
            for (n, row) in rows.iter().enumerate() {
                made.push(self.write(&prov, &sc, &l.ty, &format!("{stem}_{n}"), &label, row)?);
            }
        }
        self.finish(&name, &l.ty, &prov, &rows, &made);
        if crate::policy::active() {
            self.judge(&name, l, job, &prov, &sc, &rows, provider_ref(&core.cfg, 0, r.provider.clone().ok_or(())?));
        }
        let config = made.iter().map(|(r, i)| format!("{r}\n\n{i}\n")).collect::<Vec<_>>().join("\n");
        lock(&self.found).push(Found { at: (i, job.at), addr: name, count: rows.len(), config });
        let data = Value::tuple(rows.iter().map(|r| {
            Value::object([("display_name".into(), Value::str(&r.name)), ("identity".into(), r.identity.clone()), ("state".into(), r.object.clone().unwrap_or(Value::null(sc.ty())))].into())
        }).collect());
        let v = Value::object([("config".into(), plain.clone()), ("data".into(), data)].into());
        lock(&core.lists).entry((l.ty.clone(), l.name.clone())).or_default().insert(job.key.clone(), v);
        Ok(())
    }

    /// Hands what was found to the policy engine.
    #[allow(clippy::too_many_arguments)]
    fn judge(&self, name: &str, l: &List, job: &Job, prov: &Provider, sc: &Block, rows: &[Row], provider: crate::graph::ProvRef) {
        let (mut bare, mut failed) = (0, 0);
        for (n, row) in rows.iter().enumerate() {
            let generated = match row.object.as_ref().filter(|v| !v.is_null()) {
                None => {
                    bare += 1;
                    None
                }
                Some(have) => prov.configure_from(&l.ty, sc, &have.unmark_deep()).map_err(|_| failed += 1).ok(),
            };
            let target = match job.key {
                Key::None => format!("{}.{}_{n}", l.ty, l.name),
                _ => format!("{}.{}_{}_{n}", l.ty, l.name, job.at),
            };
            let identity = row.identity.entries().into_iter().flatten().filter_map(|(k, v)| Some((k.to_string(), v.as_str()?.to_string()))).collect();
            crate::policy::listed(crate::policy::Listed { block: name.into(), target, provider: provider.clone(), ty: l.ty.to_string(), generated, identity, at: l.res.range });
        }
        let skipped = |detail: String| self.core.report(Diag::warning("Policy evaluation skipped", detail));
        if bare > 0 {
            skipped(format!("{bare} resource(s) in list block {name} have no state (include_resource = false). Policy evaluation cannot be performed without resource state."));
        }
        if failed > 0 {
            skipped(format!("{failed} resource(s) in list block {name} could not generate config for policy evaluation."));
        }
    }

    fn write(&self, prov: &Provider, sc: &Block, ty: &str, name: &str, label: &str, row: &Row) -> Result<(String, String), ()> {
        let none = Value::null(sc.ty());
        let have = row.object.as_ref().unwrap_or(&none);
        let config = if have.is_null() { none.clone() } else {
            prov.configure_from(ty, sc, have).map_err(|d| {
                self.core.report_bare(d);
            })?
        };
        let text = crate::genconfig::resource(ty, name, sc, Some(label.into()), &config);
        Ok((text, crate::genconfig::import(&format!("{ty}.{name}"), label, &row.identity)))
    }

    fn start(&self, name: &str, ty: &str, s: &Block, config: &Value) {
        if !crate::ui::json() {
            return;
        }
        let mut o = vec![("address", Json::str(name)), ("resource_type", Json::str(ty))];
        if let Some(Json::Obj(c)) = Some(config.unmark_deep().to_plain_json()).filter(|c| !matches!(c, Json::Obj(o) if o.is_empty())) {
            o.push(("input_config", Json::Obj(c)));
        }
        let mut hidden: Vec<String> = crate::state::marked_paths(&s.mark_sensitive(config)).iter().map(|p| path_text(p)).collect();
        hidden.sort();
        hidden.dedup();
        if !hidden.is_empty() {
            o.push(("sensitive_attribute_paths", Json::Arr(hidden.into_iter().map(Json::str).collect())));
        }
        emit("info", &format!("{name}: Starting query..."), "list_start", vec![("list_start", obj(o))]);
    }

    fn finish(&self, name: &str, ty: &str, prov: &Provider, rows: &[Row], made: &[(String, String)]) {
        if crate::ui::json() {
            let version = prov.identity(ty).map_or(0, |s| s.version);
            for (i, r) in rows.iter().enumerate() {
                let mut o = vec![("address", Json::str(name)), ("display_name", Json::str(&r.name)), ("identity", r.identity.to_plain_json()), ("identity_version", Json::int(version)), ("resource_type", Json::str(ty))];
                if let Some(v) = r.object.as_ref().filter(|v| !v.is_null()) {
                    o.push(("resource_object", v.to_plain_json()));
                }
                if let Some((c, i)) = made.get(i) {
                    o.extend([("config", Json::str(c)), ("import_config", Json::str(i))]);
                }
                emit("info", &format!("{name}: Result found"), "list_resource_found", vec![("list_resource_found", obj(o))]);
            }
            emit("info", &format!("{name}: List complete"), "list_complete", vec![("list_complete", obj(vec![("address", Json::str(name)), ("resource_type", Json::str(ty)), ("total", Json::int(rows.len() as i64))]))]);
            return;
        }
        let ids: Vec<String> = rows.iter().map(|r| crate::imports::object_text(&r.identity)).collect();
        let width = ids.iter().map(|i| i.chars().count()).max().unwrap_or(0);
        let text = rows.iter().zip(&ids).map(|(r, i)| format!("{name}   {i:<width$}   {}", r.name)).collect::<Vec<_>>().join("\n");
        if !text.is_empty() {
            self.core.say_raw(&(text + "\n"));
        }
    }
}

/// The schema of a whole list block, given that of its settings.
fn wrapped(s: &Block) -> Block {
    let needed = s.attrs.values().any(|a| a.required) || s.blocks.values().any(|b| b.min > 0);
    let config = NestedBlock { nesting: Nesting::Single, block: s.clone(), min: needed as i64, max: needed as i64 };
    Block { blocks: [("config".into(), config)].into(), ..Block::default() }
}

/// Writes a path the way messages for machines have it.
pub fn path_text(p: &[PStep]) -> String {
    p.iter().map(|s| match s {
        PStep::Attr(n) => format!(".{n}"),
        PStep::Index(v) => match v.as_str() {
            Some(s) => format!("[{}]", go_quote(s)),
            None if v.ty == Type::Num => format!("[{}]", v.to_plain_json().compact()),
            None => "[...]".into(),
        },
    }).collect()
}

impl Provider {
    fn validate_list(&self, ty: &str, s: &Block, config: &Value, include: Option<bool>, limit: Option<i64>) -> Vec<PDiag> {
        let include = include.map_or(Value::unknown(Type::Bool), Value::bool);
        let limit = limit.map_or(Value::unknown(Type::Num), Value::int);
        let msg = Msg::new().str(1, ty).value(2, config, &s.ty()).value(3, &include, &Type::Bool).value(4, &limit, &Type::Num);
        inside_config(self.check("ValidateListResourceConfig", msg, 1))
    }

    /// Lists objects of a type until there are no more or `limit` is reached.
    fn list(&self, ty: &str, s: &Block, sc: &Block, config: &Value, include: bool, limit: i64) -> (Vec<Row>, Vec<PDiag>, Result<(), String>) {
        let (mut rows, mut all, mut wrong) = (Vec::new(), Vec::new(), None);
        if limit == 0 {
            return (rows, all, Ok(()));
        }
        let object = sc.ty();
        let msg = Msg::new().str(1, ty).value(2, config, &s.ty()).int(3, include as i64).int(4, limit);
        let end = self.stream("ListResource", &msg.0, &mut |e| {
            let d = inside_config(crate::provider::diags(e, 4));
            let (bad, warned) = (crate::provider::errors(&d), !d.is_empty());
            all.extend(d);
            if bad {
                return false;
            }
            let has = field(e, 1).is_some_and(|f| field(f.bytes(), 1).is_some());
            if !has && warned {
                return true;
            }
            let Some(identity) = self.read_id(ty, field(e, 1)) else {
                wrong = Some(format!("missing identity data in ListResource event for {ty}"));
                return false;
            };
            let object = match field(e, 3).filter(|_| include).map(|f| dynamic_value(f.bytes(), &object)).transpose() {
                Ok(v) => v,
                Err(m) => {
                    wrong = Some(m);
                    return false;
                }
            };
            rows.push(Row { name: field(e, 2).map_or(String::new(), |f| f.str().to_string()), identity, object });
            (rows.len() as i64) < limit
        });
        let end = wrong.map_or(end, Err);
        (rows, all, end)
    }
}

/// Settings sit in a nested block, which providers do not mention.
fn inside_config(d: Vec<PDiag>) -> Vec<PDiag> {
    d.into_iter().map(|mut d| {
        if !d.path.is_empty() {
            d.path.insert(0, PStep::Attr("config".into()));
        }
        d
    }).collect()
}

/// One object a provider listed.
pub struct Row {
    pub name: String,
    pub identity: Value,
    pub object: Option<Value>,
}

impl Walk for Query<'_> {
    type Part = Job;

    fn prepare(&self, i: usize) -> Result<Vec<Job>, ()> {
        let r: &Resource = &lists(self.core)[i].res;
        lock(&self.core.lists).entry((lists(self.core)[i].ty.clone(), lists(self.core)[i].name.clone())).or_default();
        let mut reps = self.core.expand(r.count.as_ref(), r.for_each.as_ref(), &self.core.scope(0, &Vec::new(), &Rep::default()))?;
        if self.core.phase() == Phase::Validate {
            reps.truncate(1);
        }
        Ok(reps.into_iter().enumerate().map(|(at, (key, rep))| Job { key, rep, at }).collect())
    }

    fn run(&self, i: usize, job: &Job) -> bool {
        !STOP.load(std::sync::atomic::Ordering::Relaxed) && self.list(i, job).is_ok()
    }

    fn finish(&self, _: usize, ok: bool) -> bool {
        ok
    }
}

/// Checks list blocks without asking providers for anything.
pub fn check(core: &Core) {
    match order(core) {
        Ok(deps) => {
            walk(&deps, 1, &Query { core, found: Mutex::default() });
        }
        Err(d) => core.report_all(d),
    }
}

/// The value a reference to a list block has.
pub fn value(core: &Core, ty: &Str, name: &Str) -> Option<Value> {
    let l = lists(core).iter().find(|l| l.ty == *ty && l.name == *name)?;
    if core.phase() == Phase::Validate {
        return Some(Value::unknown(Type::Dyn));
    }
    let all: BTreeMap<Key, Value> = lock(&core.lists).get(&(ty.clone(), name.clone())).cloned().unwrap_or_default();
    Some(if l.res.count.is_some() {
        Value::tuple(all.into_values().collect())
    } else if l.res.for_each.is_some() {
        Value::object(all.into_iter().filter_map(|(k, v)| match k { Key::Str(s) => Some((s, v)), _ => None }).collect())
    } else {
        all.into_values().next().unwrap_or(Value::unknown(Type::Dyn))
    })
}

pub fn run(s: &Session, a: &Args) -> Result<i32, Diags> {
    if !a.pos.is_empty() {
        return Err(crate::session::usage(Diag::error("Too many command line arguments", "To specify a working directory for the query, use the global -chdir flag.")));
    }
    let generate = a.get("generate-config-out").filter(|p| !p.is_empty()).map(String::from);
    crate::session::policy_paths(a, true).map_err(crate::session::usage)?;
    if let Some(p) = &generate {
        crate::genconfig::check_target(p)?;
    }
    let cfg = s.load(true)?;
    if let Some(done) = crate::cli::query_on_server(s, a, &cfg)? {
        return Ok(done);
    }
    let paths: Vec<&str> = a.all("policies").collect();
    crate::policy::start(&paths, crate::cli::entitlement(s), s.color, s.width, &s.data);
    let (vars, warnings) = s.vars(&cfg, a)?;
    if cfg.modules[0].lists.is_empty() {
        return Err(Diag::error("No resources to query", "The configuration does not contain any resources that can be queried.").into());
    }
    let state = State::default();
    let plugins = s.plugins(&cfg, &state)?;
    let core = Core::new(cfg, crate::core::Opts { generate, ..s.opts(vars) }, plugins, state)?;
    core.report_all(warnings);
    crate::commands::validate_all(&core);
    if core.failed() {
        s.show(std::mem::take(&mut *lock(&core.diags)));
        return Ok(1);
    }
    core.enter(Phase::Plan);
    lock(&core.diags).clear();
    let deps = order(&core)?;
    let q = Query { core: &core, found: Mutex::default() };
    crate::cli::attended(&core, || walk(&deps, core.opts.parallelism, &q));
    let mut found = std::mem::take(&mut *lock(&q.found));
    found.sort_by_key(|f| f.at);
    if let Some(p) = &core.opts.generate {
        let items: Vec<_> = found.iter().filter(|f| !f.config.is_empty()).map(|f| (None, format!("{}\n\n", f.config.trim_end()))).collect();
        if !items.is_empty() {
            crate::genconfig::write(p, &items)?;
        }
    }
    let empty: Vec<&str> = found.iter().filter(|f| f.count == 0).map(|f| &*f.addr).collect();
    if !empty.is_empty() && !crate::ui::json() {
        println!("{}", crate::render::color(&crate::render::wrap(&format!("[bold][yellow]Warning:[reset][bold] list block(s) [{}] returned 0 results.\n", empty.join(", ")), s.width - 1), s.color));
    }
    crate::policy::query(&core);
    let bad = s.show(std::mem::take(&mut *lock(&core.diags)));
    Ok((bad || STOP.load(std::sync::atomic::Ordering::Relaxed)) as i32)
}
