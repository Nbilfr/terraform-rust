//! Evaluation before anything is installed: module sources, versions and
//! provider requirements may use constant variables and locals.

use crate::config::{Config, Module};
use crate::core::{lock, Core, Opts, Rep};
use crate::diag::Diag;
use crate::hcl::{Ek, Expr};
use crate::state::State;
use crate::value::{Str, Type, Value};
use std::collections::BTreeMap;

/// Values given to a module's constant variables.
pub type Given<'a> = &'a dyn Fn(&Module) -> Result<BTreeMap<Str, Value>, Vec<Diag>>;

/// One module, reduced to what is settled this early.
pub struct Early(Core);

impl Early {
    pub fn new(m: &Module, given: Given) -> Result<Early, Vec<Diag>> {
        let mut vars = if m.vars.values().any(|v| v.constant) { given(m)? } else { BTreeMap::new() };
        for v in m.vars.values() {
            if !v.constant || (v.default.is_none() && !vars.contains_key(&v.name)) {
                vars.insert(v.name.clone(), Value::unknown(crate::value::strip_optional(&v.ty)));
            }
        }
        let mini = Config { modules: vec![Module { vars: m.vars.clone(), locals: m.locals.clone(), dir: m.dir.clone(), ..Module::default() }], warnings: Vec::new() };
        let opts = Opts {
            parallelism: 1, minimal: false, refresh: false, destroy: false, refresh_only: false, targets: Vec::new(), excludes: Vec::new(), replace: Vec::new(), invoke: None, generate: None,
            workspace: "default".into(), color: false, vars, plan_time: crate::funcs::now(),
        };
        Ok(Early(Core::new(mini, opts, BTreeMap::new(), State::default())?))
    }

    pub fn eval(&self, e: &Expr) -> Result<Value, Vec<Diag>> {
        let (path, rep) = (Vec::new(), Rep::default());
        self.0.eval(e, &self.0.scope(0, &path, &rep)).map_err(|()| std::mem::take(&mut *lock(&self.0.diags)))
    }

    /// Evaluates a setting that must be a string known before installation.
    pub fn text(&self, e: &Expr, what: &str) -> Result<String, Vec<Diag>> {
        let bad = |s: String, d: String| Err(vec![Diag::error(s, d).at(e.r)]);
        let mut other = None;
        e.refs(&mut |root, _, r| {
            if !matches!(&**root, "var" | "local") && !(&**root == "path" && what == "module source") {
                other = Some(r);
            }
        });
        if let Some(r) = other {
            return Err(vec![Diag::error(format!("Invalid {what}"), format!("The {what} can only reference constant input variables and local values.")).at(r)]);
        }
        let v = self.eval(e)?;
        if !v.wholly_known() {
            return bad(format!("Unknown {what}"), "Only literal values and const variables can be evaluated during init.".into());
        }
        if v.deep_marks() != 0 {
            return bad(format!("Unknown {what}"), format!("The {what} cannot be derived from a sensitive or ephemeral value."));
        }
        match v.convert(&Type::Str) {
            Ok(v) if v.is_null() => bad(format!("Unsuitable {what}"), "Unsuitable value: null value is not allowed.".into()),
            Ok(v) => Ok(v.as_str().unwrap_or("").into()),
            Err(m) => bad(format!("Unsuitable {what}"), format!("Unsuitable value: {m}")),
        }
    }
}

/// Whether an expression needs more than functions and literals.
pub fn dynamic(e: &Expr) -> bool {
    let mut any = false;
    e.refs(&mut |_, _, _| any = true);
    any
}

/// Replaces an expression by the text it stands for.
pub fn fixed(e: &Expr, text: &str) -> Expr {
    Expr { k: Ek::Lit(Value::str(text)), r: e.r }
}
