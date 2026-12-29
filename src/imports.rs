//! `import` blocks: what they point at and what they ask a provider for.

use crate::config::{address, Config, Import, ResKey, Resource};
use crate::core::{lock, Core, Phase, Rep};
use crate::diag::Diag;
use crate::hcl::{Ek, Expr, Step};
use crate::state::{Addr, Key, ModPath, Target};
use crate::value::{go_quote, Str, Value, V};
use std::collections::BTreeMap;

/// How an existing object is named to its provider.
#[derive(Clone, Debug)]
pub enum By {
    Id(String),
    Identity(Value),
}

impl std::fmt::Display for By {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            By::Id(i) => write!(f, "id={i}"),
            By::Identity(v) => write!(f, "identity={}", object_text(v)),
        }
    }
}

/// An identity on one line.
pub fn object_text(v: &Value) -> String {
    if !v.wholly_known() {
        return "<unknown>".into();
    }
    let Some(m) = v.entries() else { return "<null>".into() };
    if m.is_empty() {
        return "<empty>".into();
    }
    m.iter().map(|(k, v)| format!("{k}={}", plain(v))).collect::<Vec<_>>().join(",")
}

fn plain(v: &Value) -> String {
    if v.marks & crate::value::SENSITIVE != 0 {
        return "<sensitive>".into();
    }
    match &v.v {
        _ if v.is_null() => "<null>".into(),
        V::Str(s) => s.to_string(),
        V::Bool(b) => b.to_string(),
        V::Num(n) => n.to_string(),
        V::Seq(s) => format!("[{}]", s.iter().map(plain).collect::<Vec<_>>().join(",")),
        _ => "<unknown type>".into(),
    }
}

/// The resource a "to" argument names, whatever the instance keys, and
/// whether it ends with one.
pub fn target(e: &Expr) -> Option<(Vec<Str>, ResKey, bool)> {
    fn names(e: &Expr, out: &mut Vec<Str>) -> Option<bool> {
        let more = |s: &[Step], out: &mut Vec<Str>| {
            out.extend(s.iter().filter_map(|s| match s { Step::Attr(n, _) => Some(n.clone()), _ => None }));
            matches!(s.last(), Some(Step::Index(..)))
        };
        Some(match &e.k {
            Ek::Paren(e) | Ek::Wrap(e) => names(e, out)?,
            Ek::Ref(root, s) => {
                out.push(root.clone());
                more(s, out)
            }
            Ek::Index(b, _) => {
                names(b, out)?;
                true
            }
            Ek::Rel(b, s) => {
                names(b, out)?;
                more(s, out)
            }
            _ => return None,
        })
    }
    let mut n = Vec::new();
    let keyed = names(e, &mut n)?;
    let mut n = n.as_slice();
    let mut path = Vec::new();
    while let ["module", _] = n.iter().take(2).map(|s| &**s).collect::<Vec<_>>()[..] {
        path.push(n[1].clone());
        n = &n[2..];
    }
    match n {
        [d, ty, name] if &**d == "data" => Some((path, ResKey { data: true, ty: ty.clone(), name: name.clone() }, keyed)),
        [ty, name] => Some((path, ResKey { data: false, ty: ty.clone(), name: name.clone() }, keyed)),
        _ => None,
    }
}

/// Import blocks for one resource, those of enclosing modules first.
pub fn of<'c>(cfg: &'c Config, m: usize, k: &'c ResKey) -> impl Iterator<Item = (usize, &'c Import)> + 'c {
    let want = &cfg.modules[m].path;
    cfg.modules.iter().enumerate().flat_map(move |(i, md)| {
        md.imports.iter().filter(move |x| x.res == *k && md.path.len() + x.module.len() == want.len() && md.path.iter().chain(&x.module).eq(want)).map(move |x| (i, x))
    })
}

fn module_of(cfg: &Config, from: usize, i: &Import) -> Option<usize> {
    let path: Vec<Str> = cfg.modules[from].path.iter().chain(&i.module).cloned().collect();
    cfg.modules.iter().position(|m| m.path == path)
}

const MISSING: &str = "Configuration for import target does not exist";

/// Root-level targets whose configuration could be generated.
fn absent(cfg: &Config) -> impl Iterator<Item = &Import> {
    cfg.modules[0].imports.iter().filter(|i| i.module.is_empty() && !i.res.data && !cfg.modules[0].resources.contains_key(&i.res))
}

/// Adds stand-ins for resources whose configuration is to be generated.
pub fn stand_ins(cfg: &mut Config) {
    let new: Vec<_> = absent(cfg).map(|i| (i.res.clone(), Resource { provider: i.provider.clone(), generated: Some(Default::default()), ..Resource::bare(i.to.r) })).collect();
    cfg.modules[0].resources.extend(new);
}

/// Reports targets that have no configuration and will not get any.
pub fn unclaimed(core: &Core) {
    for i in absent(&core.cfg) {
        core.report(Diag::error(MISSING, format!("The configuration for the given import target {} does not exist. If you wish to automatically generate config for this resource, use the -generate-config-out option within terraform plan. Otherwise, make sure the target resource exists within your configuration. For example:\n\n  terraform plan -generate-config-out=generated.tf", i.res)).at(i.to.r));
    }
}

/// Reports import blocks whose provider contradicts that of their target.
pub fn providers(cfg: &Config) -> crate::diag::Diags {
    let all = cfg.modules.iter().enumerate().flat_map(|(from, md)| md.imports.iter().map(move |i| (from, i)));
    all.filter(|(from, i)| {
        let r = module_of(cfg, *from, i).and_then(|m| cfg.modules[m].resources.get(&i.res)).filter(|r| r.generated.is_none());
        i.provider.is_some() && r.is_some_and(|r| r.provider != i.provider)
    }).map(|(_, i)| Diag::error("Invalid import provider argument", "The provider argument can only be specified in import blocks that will generate configuration.\n\nUse the provider argument in the target resource block to configure the provider for a resource with explicit provider configuration.").at(i.provider_r)).collect()
}

/// Checks everything about import blocks that needs no real values.
pub fn check(core: &Core) {
    let cfg = &core.cfg;
    core.report_all(providers(cfg));
    for (from, md) in cfg.modules.iter().enumerate() {
        for i in md.imports.iter().filter(|i| !i.res.data) {
            let name = || address(&i.to).unwrap_or_else(|| format!("{}{}", i.module.iter().map(|m| format!("module.{m}.")).collect::<String>(), i.res));
            let Some(m) = module_of(cfg, from, i) else {
                core.report(Diag::error(MISSING, format!("The configuration for the given import target {} does not exist. All target instances must have an associated configuration to be imported.", name())).at(i.to.r));
                continue;
            };
            let res = cfg.modules[m].resources.get(&i.res).filter(|r| r.generated.is_none());
            match res {
                None if m != 0 => {
                    core.report(Diag::error(MISSING, format!("Resource {} not found. Only resources within the root module are eligible for config generation.", name())).at(i.to.r));
                    continue;
                }
                None if i.for_each.is_none() && i.keyed => {
                    core.report(Diag::error(MISSING, "The given import block is not compatible with config generation. The -generate-config-out option cannot be used with import blocks which use for_each, or resources which use for_each or count.").at(i.to.r));
                }
                _ => {}
            }
            // Values inside other modules depend on how they are called.
            if from != 0 || myself(core, i) {
                continue;
            }
            let mut out = BTreeMap::new();
            let _ = expand(core, 0, &Vec::new(), i, res, true, &mut out);
        }
    }
}

/// Reports an argument that refers to the very object being imported.
fn myself(core: &Core, i: &Import) -> bool {
    if !i.module.is_empty() {
        return false;
    }
    let mut hit = false;
    let each = i.for_each.iter().map(|e| (e, "Invalid for_each argument", "The for_each expression cannot reference the resource being imported."));
    for (e, s, d) in i.id.iter().map(|e| (e, "Invalid import id argument", "The import ID cannot reference the resource being imported.")).chain(each) {
        e.refs(&mut |root, steps, r| {
            let names = crate::decode::names(steps);
            if *root == i.res.ty && names.first().is_some_and(|n| **n == i.res.name) {
                core.report(Diag::error(s, d).at(r));
                hit = true;
            }
        });
    }
    hit
}

/// What to import for the instances of one resource.
pub fn resolve(core: &Core, m: usize, k: &ResKey) -> Result<BTreeMap<Addr, By>, ()> {
    let mut out = BTreeMap::new();
    let res = core.cfg.modules[m].resources.get(k).filter(|r| r.generated.is_none());
    for (from, i) in of(&core.cfg, m, k) {
        for (path, _) in core.instances(from)?.iter() {
            expand(core, from, path, i, res, false, &mut out)?;
        }
    }
    let st = lock(&core.state);
    out.retain(|a, _| !st.resources.contains_key(a));
    Ok(out)
}

fn expand(core: &Core, from: usize, path: &ModPath, i: &Import, res: Option<&Resource>, unknown: bool, out: &mut BTreeMap<Addr, By>) -> Result<(), ()> {
    let none = Rep::default();
    let reps = match &i.for_each {
        Some(f) if unknown && !core.eval(f, &core.scope(from, path, &none))?.wholly_known() => return Ok(()),
        Some(_) => core.expand(None, i.for_each.as_ref(), &core.scope(from, path, &none))?,
        None => vec![(Key::None, none)],
    };
    for (_, rep) in reps {
        let s = core.scope(from, path, &rep);
        // An index may only refer to the repetition of the import block.
        let text = located(&i.to, &|e| {
            let mut bad = false;
            e.refs(&mut |root, _, r| {
                if &**root != "each" {
                    core.report(Diag::error("Unknown variable", format!("There is no variable named \"{root}\".Only \"each.key\" and \"each.value\" can be used in import address index expressions.")).at(r));
                    bad = true;
                }
            });
            if bad { Err(()) } else { core.eval(e, &s) }
        })?;
        let Some(mut a) = text.and_then(|t| Target::parse(&t).ok()).and_then(|t| t.instance()) else {
            core.report(Diag::error("Invalid import 'to' expression", format!("The import block 'to' argument {} does not resolve to a single resource instance.", i.res)).at(i.to.r));
            return Err(());
        };
        a.module = path.iter().cloned().chain(a.module).collect();
        let (each, count) = res.map_or((false, false), |r| (r.for_each.is_some(), r.count.is_some()));
        let wrong = match a.key {
            Key::Str(_) if !each => "The target resource does not use for_each.",
            Key::Int(_) if !count => "The target resource does not use count.",
            Key::None if each => "The target resource is using for_each.",
            Key::None if count => "The target resource is using count.",
            _ => "",
        };
        if !wrong.is_empty() {
            core.report(Diag::error("Invalid import 'to' expression", wrong).at(i.to.r));
            return Err(());
        }
        if let Some(by) = by(core, from, i, &s, unknown)? {
            out.entry(a).or_insert(by);
        }
    }
    Ok(())
}

/// Like [`address`], for expressions that may contain computed keys.
fn located(e: &Expr, eval: &dyn Fn(&Expr) -> Result<Value, ()>) -> Result<Option<String>, ()> {
    let key = |v: &Value| match &v.v {
        V::Str(s) => Some(format!("[{}]", go_quote(s))),
        V::Num(n) => Some(format!("[{n}]")),
        _ => None,
    };
    Ok(match &e.k {
        Ek::Paren(e) | Ek::Wrap(e) => located(e, eval)?,
        Ek::Index(b, k) => {
            let Some(b) = located(b, eval)? else { return Ok(None) };
            key(&eval(k)?).map(|k| b + &k)
        }
        Ek::Rel(b, steps) => {
            let Some(mut out) = located(b, eval)? else { return Ok(None) };
            for s in steps {
                match s {
                    Step::Attr(n, _) => out += &format!(".{n}"),
                    Step::Index(v, _) => match key(v) {
                        Some(k) => out += &k,
                        None => return Ok(None),
                    },
                }
            }
            Some(out)
        }
        _ => address(e),
    })
}

fn by(core: &Core, from: usize, i: &Import, s: &crate::core::At, unknown: bool) -> Result<Option<By>, ()> {
    let (e, what) = match (&i.id, &i.identity) {
        (Some(e), _) => (e, "id"),
        (_, Some(e)) => (e, "identity"),
        _ => return Err(()),
    };
    let bad = |d: &str| {
        core.report(Diag::error(format!("Invalid import {what} argument"), d).at(e.r));
        Err(())
    };
    let v = core.eval(e, s)?;
    let word = if what == "id" { "ID" } else { "identity" };
    if v.is_null() {
        return bad(&format!("The import {word} cannot be null."));
    }
    let v = if what == "id" {
        v.convert(&crate::value::Type::Str).map_err(|m| core.report(Diag::error("Incorrect value type", format!("Invalid expression value: {m}.")).at(e.r)))?
    } else {
        let m = module_of(&core.cfg, from, i).ok_or(())?;
        let p = core.provider(&crate::graph::resource_provider_of(&core.cfg, m, &i.res, i.provider.as_ref()))?;
        let Some(shape) = p.identity(&i.res.ty) else {
            // Without an identity schema only an object converts at all.
            v.convert(&crate::value::Type::object(Default::default())).map_err(|m| core.report(Diag::error("Incorrect value type", format!("Invalid expression value: {m}.")).at(e.r)))?;
            return bad(&format!("The provider {} does not support importing {} by identity; use the \"id\" argument instead.", p.addr, i.res.ty));
        };
        v.convert(&shape.config).map_err(|m| core.report(Diag::error("Incorrect value type", format!("Invalid expression value: {m}.")).at(e.r)))?
    };
    if !v.wholly_known() {
        if unknown {
            return Ok(None);
        }
        return bad(&format!("The import block \"{what}\" argument depends on resource attributes that cannot be determined until apply, so Terraform cannot plan to import this resource."));
    }
    let marks = v.deep_marks();
    if core.phase() != Phase::Validate {
        for (bit, name) in [(crate::value::SENSITIVE, "sensitive"), (crate::value::EPHEMERAL, "ephemeral")] {
            if marks & bit != 0 && what == "identity" {
                core.report(Diag::error("Invalid import identity", format!("Import identity for {} must not contain {name} values\n", i.res)));
                return Err(());
            }
        }
    }
    let v = v.unmark_deep();
    match v.as_str() {
        Some("") => bad("The import ID value evaluates to an empty string, please provide a non-empty value."),
        Some(x) => Ok(Some(By::Id(x.into()))),
        None => Ok(Some(By::Identity(v))),
    }
}
