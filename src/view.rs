//! Describes plans and states for people.

use crate::core::{Change, Core, Drift, Reason};
use crate::diag::Diag;
use crate::plan::{load, OutputChange};
use crate::render::{color, console, output, resource, wrap, Action, Opts};
use crate::state::{mod_str, Key};
use crate::value::{go_quote, Value, SENSITIVE};
use std::collections::BTreeSet;
use std::fmt::Write;

pub fn rule(on: bool, width: usize) -> String {
    color(&format!("[dark_gray]{}[reset]", "─".repeat(width.saturating_sub(1).max(1))), on)
}

pub struct View<'a> {
    pub core: &'a Core,
    pub color: bool,
    pub width: usize,
    pub errored: bool,
    pub automation: bool,
}

fn header(addr: &crate::state::Addr) -> String {
    format!("{} {} {}", if addr.res.data { "data" } else { "resource" }, go_quote(&addr.res.ty), go_quote(&addr.res.name))
}

fn comment(c: &Change) -> String {
    let addr = &c.addr;
    let name = c.deposed.as_ref().map_or(addr.to_string(), |k| format!("{addr} (deposed object {k})"));
    let index = match &addr.key {
        Key::Int(i) => i.to_string(),
        Key::Str(s) => go_quote(s),
        Key::None => String::new(),
    };
    let mut o = match (c.action, &c.reason) {
        (Action::Create, _) => format!("[bold]  # {name}[reset] will be created"),
        (Action::Read, r) => {
            let why = match r {
                Reason::ConfigUnknown => "\n  # (config refers to values not yet known)",
                Reason::DepPending => "\n  # (depends on a resource or a module with changes pending)",
                _ => "",
            };
            format!("[bold]  # {name}[reset] will be read during apply{why}")
        }
        (Action::Update, _) => format!("[bold]  # {name}[reset] will be updated in-place"),
        (Action::CreateThenDelete | Action::DeleteThenCreate, r) => match r {
            Reason::Tainted => format!("[bold]  # {name}[reset] is tainted, so must be [bold][red]replaced[reset]"),
            Reason::Requested => format!("[bold]  # {name}[reset] will be [bold][red]replaced[reset], as requested"),
            Reason::Triggers => format!("[bold]  # {name}[reset] will be [bold][red]replaced[reset] due to changes in replace_triggered_by"),
            _ => format!("[bold]  # {name}[reset] must be [bold][red]replaced[reset]"),
        },
        (Action::ForgetThenCreate | Action::CreateThenForget, _) => format!("[bold] # {name}[reset] must be replaced, but the existing object will not be destroyed\n # (destroy = false is set in the configuration)"),
        (Action::Forget, _) => {
            let left = if c.deposed.is_some() {
                format!("[bold] # {name}[reset] will be removed from Terraform state, but [bold][red]will not be destroyed[reset]\n[bold] # (left over from a partially-failed replacement of this instance)")
            } else {
                format!("[bold] # {name}[reset] will no longer be managed by Terraform, but [bold][red]will not be destroyed[reset]")
            };
            left + "\n # (destroy = false is set in the configuration)"
        }
        (Action::Delete, r) => {
            let mut o = format!("[bold]  # {name}[reset] will be [bold][red]destroyed[reset]");
            match r {
                Reason::NoConfig => match &c.prev {
                    Some(p) => { let _ = write!(o, "\n  # (because {p} was moved to {addr}, which is not in configuration)"); }
                    None => { let _ = write!(o, "\n  # (because {}.{} is not in configuration)", addr.res.ty, addr.res.name); }
                },
                Reason::NoModule => { let _ = write!(o, "\n  # (because {} is not in configuration)", mod_str(&addr.module)); }
                Reason::WrongRepetition => o += match addr.key {
                    Key::None => "\n  # (because resource uses count or for_each)",
                    Key::Int(_) => "\n  # (because resource does not use count)",
                    Key::Str(_) => "\n  # (because resource does not use for_each)",
                },
                Reason::CountIndex => { let _ = write!(o, "\n  # (because index [{index}] is out of range for count)"); }
                Reason::EachKey => { let _ = write!(o, "\n  # (because key [{index}] is not in for_each map)"); }
                _ => {}
            }
            if c.deposed.is_some() {
                o += "\n  # (left over from a partially-failed replacement of this instance)";
            }
            o
        }
        (Action::NoOp, _) => match (&c.prev, &c.import) {
            (Some(p), _) => format!("[bold]  # {p}[reset] has moved to [bold]{name}[reset]"),
            _ => format!("[bold]  # {name}[reset] will be imported{}", if c.generated.is_some() { "\n  #[reset] (config will be generated)" } else { "" }),
        },
    };
    o.push('\n');
    if c.action != Action::NoOp {
        if let Some(p) = &c.prev {
            let _ = writeln!(o, "  # [reset](moved from {p})");
        }
        if let Some(i) = &c.import {
            let _ = match i {
                crate::imports::By::Id(i) => writeln!(o, "  # [reset](imported from \"{i}\")"),
                crate::imports::By::Identity(_) => writeln!(o, "  # [reset](will be imported first)"),
            };
        }
    }
    if c.import.is_some() && c.action.is_replace() && !c.action.leaves() {
        o += "  # [reset][yellow]Warning: this will destroy the imported resource[reset]\n";
    }
    o
}

impl View<'_> {
    fn wrap(&self, s: &str) -> String {
        wrap(s, self.width - 1) + "\n"
    }

    fn c(&self, s: &str) -> String {
        color(s, self.color)
    }

    fn change(&self, c: &Change) -> String {
        let o = Opts { color: self.color, show_unchanged: c.import.is_some(), ..Opts::default() };
        // What is only forgotten stays as it is.
        let after = if c.action == Action::Forget { &c.before } else { &c.after };
        format!("{}{} {} {}", self.c(&comment(c)), self.c(c.action.symbol()), header(&c.addr), resource(&c.schema, &c.before, after, &c.replace).render(0, o))
    }

    fn drift(&self, all: &[&Drift]) -> String {
        let mut o = self.c("\n[bold][cyan]Note:[reset][bold] Objects have changed outside of Terraform\n") + "\n";
        o += &wrap("Terraform detected the following changes made outside of Terraform since the last \"terraform apply\" which may have affected this plan:\n", self.width - 1);
        for d in all {
            let gone = d.after.is_null();
            let action = if gone { Action::Delete } else { Action::Update };
            let what = if gone { "has been deleted" } else { "has changed" };
            let _ = write!(o, "\n{}{} {} {}\n", self.c(&format!("[bold]  # {}[reset] {what}\n", d.addr)), self.c(action.symbol()), header(&d.addr), resource(&d.schema, &d.before, &d.after, &[]).render(0, Opts { color: self.color, ..Opts::default() }));
        }
        o += &self.wrap(if self.core.opts.refresh_only {
            "\n\nThis is a refresh-only plan, so Terraform will not take any actions to undo these. If you were expecting these changes then you can apply this plan to record the updated values in the Terraform state without changing any remote objects."
        } else {
            "\n\nUnless you have made equivalent changes to your configuration, or ignored the relevant attributes using ignore_changes, the following plan may include actions to undo or respond to these changes."
        });
        o
    }

    /// Drift worth mentioning: in a normal plan, only that which something
    /// about to change depends on.
    fn relevant<'d>(&self, drift: &'d [Drift], changes: &[&Change]) -> Vec<&'d Drift> {
        let core = self.core;
        let mut out: Vec<&Drift> = drift.iter().filter(|d| {
            if core.opts.refresh_only {
                return true;
            }
            changes.iter().any(|c| {
                let i = core.module_of(&c.addr.module).and_then(|m| core.graph.index.get(&(m, c.addr.res.clone())));
                i.is_some_and(|i| core.graph.direct[*i].iter().any(|d2| {
                    let (m, k) = &core.graph.res[*d2];
                    *k == d.addr.res && core.module_of(&d.addr.module) == Some(*m)
                }))
            })
        }).collect();
        out.sort_by(|a, b| a.addr.cmp(&b.addr));
        out
    }

    pub fn plan(&self, outputs: &[OutputChange]) -> String {
        let core = self.core;
        if core.unplanned.load(std::sync::atomic::Ordering::Relaxed) {
            return String::new();
        }
        let all = crate::core::lock(&core.changes);
        let mut changes: Vec<&Change> = all.values().filter(|c| c.action != Action::NoOp || c.prev.is_some() || c.import.is_some()).collect();
        changes.sort_by(|a, b| (&a.addr.module, !a.addr.res.data, &a.addr, &a.deposed).cmp(&(&b.addr.module, !b.addr.res.data, &b.addr, &b.deposed)));
        let drift = crate::core::lock(&core.drift);
        let drs = self.relevant(&drift, &changes);
        let outs = self.outputs(outputs);
        let mut o = String::new();
        let concise = CONCISE.load(std::sync::atomic::Ordering::Relaxed);
        let drifted = !drs.is_empty() && !(concise && !changes.is_empty());
        if drifted {
            o += &self.drift(&drs);
        }
        let hr = || rule(self.color, self.width) + "\n";
        let acts = crate::actions::sorted(core);
        if changes.is_empty() && outs.is_empty() && acts.is_empty() {
            if self.errored {
                if drifted {
                    o += &hr();
                }
                return o + &self.c("\n[reset][bold][red]Planning failed.[reset][bold] Terraform encountered an error while generating this plan.[reset]\n\n");
            }
            if core.opts.refresh_only {
                if !drifted {
                    o += &self.c("\n[reset][bold][green]No changes.[reset][bold] Your infrastructure still matches the configuration.[reset]\n\n");
                    o += &self.wrap("Terraform has checked that the real remote objects still match the result of your most recent changes, and found no differences.");
                }
                return o;
            }
            if drifted {
                o += &hr();
            }
            if core.opts.destroy {
                o += &self.c("\n[reset][bold][green]No changes.[reset][bold] No objects need to be destroyed.[reset]\n\n");
                return o + &self.wrap("Either you have not created any objects yet or the existing objects were already deleted outside of Terraform.");
            }
            o += &self.c("\n[reset][bold][green]No changes.[reset][bold] Your infrastructure matches the configuration.[reset]\n\n");
            return o + &self.wrap("Terraform has compared your real infrastructure against your configuration and found no differences, so no changes are needed.");
        }
        if drifted {
            o += &hr();
        }
        let n = |a: Action| changes.iter().filter(|c| c.action == a).count();
        let real = changes.iter().any(|c| c.action != Action::NoOp);
        if real {
            o += &self.wrap("\nTerraform used the selected providers to generate the following execution plan. Resource actions are indicated with the following symbols:");
            for (a, d) in [
                (Action::Create, "  [green]+[reset] create"),
                (Action::Update, "  [yellow]~[reset] update in-place"),
                (Action::Delete, "  [red]-[reset] destroy"),
                (Action::DeleteThenCreate, "[red]-[reset]/[green]+[reset] destroy and then create replacement"),
                (Action::CreateThenDelete, "[green]+[reset]/[red]-[reset] create replacement and then destroy"),
                (Action::ForgetThenCreate, "[red].[reset]/[green]+[reset] forget and then create replacement"),
                (Action::CreateThenForget, "[green]+[reset]/[red].[reset] create replacement and then forget"),
                (Action::Read, " [cyan]<=[reset] read (data resources)"),
            ] {
                if n(a) > 0 {
                    o += &(self.c(d) + "\n");
                }
            }
        }
        if !changes.is_empty() || !acts.is_empty() {
            o += if self.errored { "\nTerraform planned the following actions, but then encountered a problem:\n" } else { "\nTerraform will perform the following actions:\n" };
            for c in &changes {
                if concise {
                    // Only what will happen to which object.
                    for l in self.change(c).lines().filter(|l| headline(l)) {
                        o += l;
                        o.push('\n');
                    }
                } else {
                    let _ = write!(o, "\n{}\n", self.change(c));
                }
                o += &self.triggered(c, &acts);
            }
            o += &self.c("\n[bold]Plan:[reset] ");
            let imports = changes.iter().filter(|c| c.import.is_some()).count();
            if imports > 0 {
                let _ = write!(o, "{imports} to import, ");
            }
            let replaced = n(Action::DeleteThenCreate) + n(Action::CreateThenDelete);
            let left = n(Action::ForgetThenCreate) + n(Action::CreateThenForget);
            let _ = writeln!(o, "{} to add, {} to change, {} to destroy.{}", n(Action::Create) + replaced + left, n(Action::Update), n(Action::Delete) + replaced, if acts.is_empty() { String::new() } else { format!(" Actions: {} to invoke.", acts.len()) });
        }
        let cli: Vec<String> = acts.iter().filter_map(|i| match &i.by {
            crate::actions::By::Cli(by) => Some(format!("{}{}\n{}", self.c("  [bold]# ") + &i.act.to_string() + &self.c("[reset] will be invoked"), by.as_ref().map_or(String::new(), |b| format!(" (called from {b})")), crate::actions::render(i, self.color))),
            _ => None,
        }).collect();
        if !cli.is_empty() {
            let _ = write!(o, "\nTerraform will invoke the following action(s):\n\n{}\n", cli.join("\n"));
        }
        if !outs.is_empty() {
            let _ = write!(o, "\nChanges to Outputs:\n{outs}\n");
            if !real {
                o += &self.wrap("\nYou can apply this plan to save these new output values to the Terraform state, without changing any real infrastructure.");
            }
        }
        o
    }

    /// The actions a change triggers, shown below it.
    fn triggered(&self, c: &Change, acts: &[crate::actions::Invocation]) -> String {
        use crate::actions::By;
        let mut o = String::new();
        if c.deposed.is_some() {
            return o;
        }
        for (before, word) in [(true, "before"), (false, "after")] {
            let own: String = acts.iter().filter(|i| matches!(&i.by, By::Trigger { res, event, .. } if *res == c.addr && event.is_before() == before)).map(|i| crate::actions::render(i, self.color)).collect();
            if !own.is_empty() {
                let _ = writeln!(o, "\n{}\n{own}", self.c(&format!("    [bold]# Actions to be invoked {word} this change in order:[reset]")));
            }
        }
        o
    }

    fn outputs(&self, outs: &[OutputChange]) -> String {
        if self.core.opts.refresh_only && outs.iter().all(|o| o.before.is_some() == o.after.is_some()) && outs.is_empty() {
            return String::new();
        }
        let mut outs: Vec<&OutputChange> = outs.iter().collect();
        outs.sort_by(|a, b| a.name.cmp(&b.name));
        let w = outs.iter().map(|o| o.name.len()).max().unwrap_or(0);
        let lines: Vec<String> = outs.iter().filter_map(|o| {
            let d = output(o.before.as_ref(), o.after.as_ref());
            (d.action != Action::NoOp).then(|| format!("{} {:w$} = {}", self.c(d.action.symbol()), o.name, d.render(0, Opts { color: self.color, ..Opts::default() })))
        }).collect();
        lines.join("\n")
    }

    /// Whether applying would record anything new.
    pub fn applyable(&self, outputs: &[OutputChange]) -> bool {
        let core = self.core;
        let any = crate::core::lock(&core.changes).values().any(|c| c.action != Action::NoOp || c.prev.is_some() || c.import.is_some());
        let outs = outputs.iter().any(|o| output(o.before.as_ref(), o.after.as_ref()).action != Action::NoOp);
        any || outs || !crate::core::lock(&core.invocations).is_empty() || (core.opts.refresh_only && !crate::core::lock(&core.drift).is_empty())
    }

    /// The whole state, as `terraform show` prints it.
    pub fn state(&self) -> Result<String, Vec<Diag>> {
        let core = self.core;
        let st = crate::core::lock(&core.state).clone();
        if st.is_empty() {
            return Ok("The state file is empty. No resources are represented.\n".into());
        }
        let mut o = String::new();
        let opts = Opts { color: self.color, show_unchanged: true, hide_symbols: true, ..Opts::default() };
        let mut first = true;
        let mut items: Vec<_> = st.resources.iter().collect();
        items.sort_by_key(|(a, _)| (a.module.clone(), !a.res.data, (*a).clone()));
        let mut seen: BTreeSet<&crate::state::ModPath> = BTreeSet::new();
        for (a, inst) in items {
            let pr = crate::graph::ProvRef::from_state(&core.cfg, &inst.provider);
            let got = pr.ok_or(()).and_then(|p| core.provider(&p)).and_then(|p| Ok((core.schema(&p, &a.res, None)?, p)));
            let Ok((s, p)) = got else { return Err(std::mem::take(&mut *crate::core::lock(&core.diags))) };
            for (k, obj) in inst.current.iter().map(|c| (None, c)).chain(inst.deposed.iter().map(|(k, c)| (Some(k), c))) {
                let Ok(v) = load(core, &p, &s, &a.to_string(), a, obj) else {
                    return Err(std::mem::take(&mut *crate::core::lock(&core.diags)));
                };
                if seen.insert(&a.module) && !first {
                    o.push('\n');
                }
                if !first {
                    o.push('\n');
                }
                first = false;
                let tail = match k {
                    Some(k) => format!(" (deposed object {k})"),
                    None if obj.tainted => " (tainted)".into(),
                    None => String::new(),
                };
                let _ = write!(o, "# {a}:{tail}\n{} {}\n", header(a), resource(&s, &v, &v, &[]).render(0, opts));
            }
        }
        if !st.outputs.is_empty() {
            o += "\n\nOutputs:\n\n";
            for (k, v) in &st.outputs {
                let _ = writeln!(o, "{k} = {}", crate::render::typed(v).render(0, opts));
            }
        }
        Ok(o)
    }
}

/// Root outputs in the format of `terraform output`.
pub fn output_values(outs: &std::collections::BTreeMap<crate::value::Str, Value>) -> String {
    outs.iter().map(|(k, v)| format!("{k} = {}\n", if v.marks & SENSITIVE != 0 { "<sensitive>".into() } else { console(v, 0) })).collect()
}

/// Set by `-concise`, which is not part of the original program.
pub static CONCISE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether a line of a rendered change is one of its `# ...` comments.
fn headline(line: &str) -> bool {
    let mut plain = String::new();
    let mut chars = line.chars();
    while let Some(c) = chars.next() {
        if c == '\x1b' {
            chars.find(|c| *c == 'm');
        } else {
            plain.push(c);
        }
    }
    plain.starts_with("  # ")
}
