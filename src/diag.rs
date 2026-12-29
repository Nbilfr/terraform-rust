//! Diagnostics and how they are shown on the terminal.

use std::collections::BTreeMap;
use crate::hcl::{self, line_col, Range, SynErr};
use crate::json::Json;
use crate::render::{color, wrap};
use std::sync::{Mutex, OnceLock, PoisonError};

/// Signatures of every built-in function, in the documented JSON format.
pub const FUNCTIONS: &str = include_str!("data/functions.json");

#[derive(Clone, Debug, PartialEq)]
pub struct Diag {
    pub error: bool,
    pub summary: String,
    pub detail: String,
    pub range: Option<Range>,
    /// More of the source to show along with `range`.
    pub around: Option<Range>,
    /// Address of the object the problem belongs to.
    pub addr: Option<String>,
    /// What each reference in the failing expression stood for.
    pub values: Vec<(String, String)>,
    /// The function whose call failed.
    pub call: Option<String>,
    /// The condition of the configuration that did not hold, if this is one.
    pub rule: Option<Box<(crate::state::ModPath, crate::analysis::Checked)>>,
    /// Set for failed test assertions.
    pub compared: Option<Box<Compared>>,
    /// Shown as written, without a heading or a frame.
    pub bare: bool,
    /// The deprecated object whose value was used.
    pub origin: Option<String>,
    /// The policy a problem reported by the policy engine comes from.
    pub policy: Option<Box<crate::policy::Note>>,
    /// A second report of the same problem, shown as well as the first.
    pub again: u8,
}

/// Both sides of the comparison a test assertion made.
#[derive(Clone, Debug, PartialEq)]
pub struct Compared {
    pub sides: Option<(String, String)>,
    /// The two have different types.
    pub warning: bool,
    pub verbose: bool,
}

pub type Diags = Vec<Diag>;

impl Diag {
    pub fn error(summary: impl Into<String>, detail: impl Into<String>) -> Diag {
        Diag { error: true, summary: summary.into(), detail: detail.into(), range: None, around: None, addr: None, values: Vec::new(), call: None, rule: None, compared: None, bare: false, origin: None, policy: None, again: 0 }
    }

    pub fn warning(summary: impl Into<String>, detail: impl Into<String>) -> Diag {
        Diag { error: false, ..Diag::error(summary, detail) }
    }

    /// A message that is its own heading.
    pub fn bare(text: impl Into<String>) -> Diag {
        Diag { bare: true, ..Diag::error(text, "") }
    }

    pub fn at(mut self, r: Range) -> Diag {
        self.range = Some(r);
        self
    }

    /// Adds the values that were involved.
    pub fn with(mut self, values: Vec<(String, String)>) -> Diag {
        self.values = values;
        self
    }

    pub fn on(mut self, addr: impl Into<String>) -> Diag {
        self.addr = Some(addr.into());
        self
    }
}

impl From<SynErr> for Diag {
    fn from(e: SynErr) -> Diag {
        Diag::error(e.summary, e.detail).at(e.range)
    }
}

impl From<SynErr> for Vec<Diag> {
    fn from(e: SynErr) -> Vec<Diag> {
        vec![e.into()]
    }
}

impl From<Diag> for Vec<Diag> {
    fn from(d: Diag) -> Vec<Diag> {
        vec![d]
    }
}

pub fn has_errors(d: &[Diag]) -> bool {
    d.iter().any(|d| d.error)
}

/// Header of the top-level block around an offset, like `resource "a" "b"`.
pub fn context(r: Range) -> Option<String> {
    // A range that starts together with a block is about the block itself.
    let at = r.start.checked_sub(1)?;
    hcl::outline(r.file).into_iter().find(|b| b.0 <= at && at < b.1).map(|b| b.2)
}

fn snippet(r: Range, around: Option<Range>, on: bool) -> String {
    let Some(src) = hcl::source(r.file) else { return String::new() };
    let t = &*src.text;
    if t.is_empty() {
        return format!("  on {} line 1:\n  (source code not available)\n", src.name);
    }
    if src.hidden.load(std::sync::atomic::Ordering::Relaxed) {
        return format!("  on {} line {}:\n  (source code not available)\n", src.name, line_col(t, r.start).0);
    }
    let clamp = |mut i: usize| {
        i = i.min(t.len());
        while !t.is_char_boundary(i) {
            i -= 1;
        }
        i
    };
    let (s, e) = (clamp(r.start as usize), clamp(r.end.max(r.start) as usize));
    let wide = around.filter(|a| a.file == r.file).map_or((s, e), |a| (s.min(clamp(a.start as usize)), e.max(clamp(a.end as usize))));
    let from = t[..wide.0].rfind('\n').map_or(0, |i| i + 1);
    let to = t[wide.1..].find('\n').map_or(t.len(), |i| wide.1 + i);
    let (line, _) = line_col(t, s as u32);
    let (first, _) = line_col(t, wide.0 as u32);
    let ctx = context(r).map_or(String::new(), |c| format!(", in {c}"));
    let mut out = format!("  on {} line {line}{ctx}:\n", src.name);
    let (u, z) = if on { ("\x1b[4m", "\x1b[0m") } else { ("", "") };
    let code = format!("{}{u}{}{z}{}", &t[from..s], &t[s..e], t[e..to].trim_end_matches('\r'));
    let last = code.split('\n').count() - 1;
    for (i, l) in code.split('\n').enumerate() {
        out += &format!("{:4}: {}{}\n", first + i, l.trim_end_matches('\r'), if on && i == last { "\x1b[0m" } else { "" });
    }
    out
}

/// Parameters of the provider functions met so far, by full name.
static PROVIDED: Mutex<BTreeMap<String, Json>> = Mutex::new(BTreeMap::new());

/// Records the parameters of a provider function, for diagnostics about it.
pub fn declare(name: &str, params: &[String], variadic: Option<&str>) {
    let named = |n: &str| format!("{{\"name\":{}}}", crate::value::go_quote(n));
    let fixed = params.iter().map(|p| named(p)).collect::<Vec<_>>().join(",");
    let rest = variadic.map_or_else(String::new, |v| format!(",\"variadic_parameter\":{}", named(v)));
    if let Ok(json) = Json::parse(&format!("{{\"parameters\":[{fixed}]{rest}}}")) {
        PROVIDED.lock().unwrap_or_else(PoisonError::into_inner).insert(name.to_string(), json);
    }
}

/// Parameters of a function as written in its documentation.
pub fn signature(name: &str) -> Option<Json> {
    if name.starts_with("provider::") {
        return PROVIDED.lock().unwrap_or_else(PoisonError::into_inner).get(name).cloned();
    }
    static ALL: OnceLock<Json> = OnceLock::new();
    let all = ALL.get_or_init(|| Json::parse(FUNCTIONS).unwrap_or(Json::Null));
    all.get("function_signatures")?.get(name.strip_prefix("core::").unwrap_or(name)).cloned()
}

fn facts(d: &Diag, on: bool) -> String {
    // Nothing is said about values where the source cannot be shown.
    if d.range.and_then(|r| hcl::source(r.file)).is_some_and(|s| s.hidden.load(std::sync::atomic::Ordering::Relaxed)) {
        return String::new();
    }
    // Nothing is said about values where the source cannot be shown.
    if d.range.and_then(|r| hcl::source(r.file)).is_some_and(|s| s.hidden.load(std::sync::atomic::Ordering::Relaxed)) {
        return String::new();
    }
    let sig = d.call.as_ref().and_then(|c| Some((c, signature(c)?)));
    let sides = d.compared.as_ref().and_then(|c| Some((c, c.sides.as_ref()?)));
    if d.values.is_empty() && sig.is_none() && sides.is_none() {
        return String::new();
    }
    let paint = |code: &'static str, s: &str| if on { format!("\x1b[{code}m{s}\x1b[0m") } else { s.to_string() };
    let mut out = format!("    {}\n", paint("90", "├────────────────"));
    let bar = paint("90", "│");
    if let Some((name, sig)) = sig {
        let text = |p: &Json| p.get("name").and_then(Json::as_str).unwrap_or("").to_string();
        let mut params: Vec<String> = sig.get("parameters").map(Json::as_arr).unwrap_or(&[]).iter().map(text).collect();
        params.extend(sig.get("variadic_parameter").map(|p| text(p) + "..."));
        out += &format!("    {bar} while calling {}({})\n", paint("1", name), params.join(", "));
    }
    if let Some((c, (a, b))) = sides {
        if c.verbose {
            for (n, s) in [("LHS", a), ("RHS", b)] {
                out += &format!("    {bar} {}:\n", paint("1", n));
                s.lines().for_each(|l| out += &format!("    {bar}   {l}\n"));
            }
        }
        if c.warning {
            out += &format!("    {bar} {}: LHS and RHS values are of different types\n", paint("1", "Warning"));
        }
        if a != b {
            out += &format!("    {bar} {}:\n    {bar} {}\n    {bar} {}\n", paint("1", "Diff"), paint("31;1", "--- actual"), paint("32;1", "+++ expected"));
            let (mut gone, mut new) = (Vec::new(), Vec::new());
            let flush = |gone: &mut Vec<&str>, new: &mut Vec<&str>, out: &mut String| {
                gone.drain(..).for_each(|l| *out += &format!("    {bar} {} {l}\n", paint("31", "-")));
                new.drain(..).for_each(|l| *out += &format!("    {bar} {} {l}\n", paint("32", "+")));
            };
            let (mut x, mut y) = (a.lines(), b.lines());
            loop {
                match (x.next(), y.next()) {
                    (None, None) => break,
                    (Some(l), Some(r)) if l == r => {
                        flush(&mut gone, &mut new, &mut out);
                        out += &format!("    {bar}   {l}\n");
                    }
                    (l, r) => {
                        gone.extend(l);
                        new.extend(r);
                    }
                }
            }
            flush(&mut gone, &mut new, &mut out);
        }
        out.push('\n');
        if !c.verbose {
            return out;
        }
    }
    for (k, v) in &d.values {
        out += &format!("    {bar} {} {v}\n", paint("1", k));
    }
    out
}

fn policy_snippet(p: &crate::policy::Note, on: bool) -> String {
    let Some(s) = &p.snippet else { return format!("  on {} line {}:\n  (source code not available)\n\n", p.file, p.range[0]) };
    let context = s.context.as_ref().map_or(String::new(), |c| format!(", in {c}"));
    let mut out = format!("  on {} line {}{context}:\n", p.file, p.range[0]);
    let clamp = |i: i64| {
        let mut i = usize::try_from(i).unwrap_or(0).min(s.code.len());
        while !s.code.is_char_boundary(i) {
            i -= 1;
        }
        i
    };
    let from = clamp(s.from);
    let to = clamp(s.to).max(from);
    let code = match on {
        true => format!("{}\x1b[4m{}\x1b[0m{}", &s.code[..from], &s.code[from..to], &s.code[to..]),
        false => s.code.clone(),
    };
    for (i, l) in code.split('\n').enumerate() {
        out += &format!("{:4}: {l}\n", s.start_line + i as i64);
    }
    if let Some(values) = s.values.as_ref().filter(|v| !v.is_empty()) {
        let paint = |code: &str, s: &str| if on { format!("\x1b[{code}m{s}\x1b[0m") } else { s.to_string() };
        out += &format!("    {}\n", paint("90", "├────────────────"));
        for (k, v) in values {
            out += &format!("    {} {} {v}\n", paint("90", "│"), paint("1", k));
        }
    }
    out + "\n"
}

pub fn render(d: &Diag, on: bool, width: usize) -> String {
    if d.bare {
        return if on { format!("\x1b[31m{}\x1b[0m\x1b[0m\n", d.summary) } else { format!("{}\n", d.summary) };
    }
    let mut body = String::new();
    if let Some(p) = &d.policy {
        body += &policy_snippet(p, on);
    }
    if let Some(a) = &d.addr {
        body += &format!("  with {a},\n");
    }
    if let Some(r) = d.range {
        let text = snippet(r, d.around, on);
        body += &match &d.policy {
            Some(_) => text.replacen("  on ", "  while evaluating policy for ", 1),
            None => text,
        };
        body += &facts(d, on);
        if let Some(o) = &d.origin {
            body += &format!("\n  The deprecation originates from {o}\n");
        }
        body.push('\n');
    }
    if !d.detail.is_empty() {
        body += &wrap(&d.detail, if on { width.saturating_sub(3) } else { width.saturating_sub(1) }.max(20));
        body.push('\n');
    }
    let (word, c) = if d.error { ("Error", "red") } else { ("Warning", "yellow") };
    if !on {
        return format!("\n{word}: {}\n\n{body}", d.summary);
    }
    let bar = |s: &str| color(&format!("[{c}]{s}[reset]"), true);
    let text = format!("{}\x1b[1m{}\x1b[0m\n\n\x1b[0m{body}", color(&format!("[bold][{c}]{word}: [reset]"), true), d.summary);
    let mut out = bar("╷") + "\n";
    for l in text.lines() {
        out += &color(&format!("[{c}]│[reset] "), true);
        out += l;
        out.push('\n');
    }
    out + &bar("╵") + "\n"
}

/// A problem in a frame, but without colours.
pub fn framed(d: &Diag, width: usize) -> String {
    let t = render(d, true, width);
    let mut out = String::new();
    let mut rest = &*t;
    while let Some(i) = rest.find('\x1b') {
        out += &rest[..i];
        rest = rest[i..].split_once('m').map_or("", |x| x.1);
    }
    out += rest;
    out.lines().map(|l| l.trim_end().to_string() + "\n").collect()
}

/// The order problems are shown in: warnings first, then by place.
fn rank(d: &Diag) -> (bool, Option<(usize, String, u32, u32)>) {
    let at = d.range.map(|r| {
        let name = hcl::source(r.file).map_or(String::new(), |s| s.name.clone());
        (name.matches(std::path::MAIN_SEPARATOR).count(), name, r.start, r.end)
    });
    (d.error, at)
}

/// Sorts problems and drops those reported twice by accident.
pub fn ordered(mut diags: Diags) -> Diags {
    diags.sort_by_cached_key(rank);
    let mut out = Diags::new();
    for d in diags {
        // The same action may warn each time it runs.
        let action = !d.error && d.addr.as_deref().is_some_and(|a| a.contains("action."));
        if action || !out.contains(&d) {
            out.push(d);
        }
    }
    out
}

/// Folds repeated warnings into the first of each kind.
pub fn consolidate(mut diags: Diags) -> Diags {
    diags.sort_by_cached_key(rank);
    let mut out: Vec<(Diag, usize)> = Vec::new();
    for d in diags {
        // The same action may warn each time it runs.
        let action = !d.error && d.addr.as_deref().is_some_and(|a| a.contains("action."));
        // Each failing `check` block is worth seeing in full.
        let check = !d.error && d.rule.as_ref().is_some_and(|r| matches!(r.1, crate::analysis::Checked::Check(_)));
        if !action && out.iter().any(|(o, _)| *o == d) {
            continue;
        }
        let twin = if d.error || d.range.is_none() || check { None } else { out.iter_mut().find(|(o, _)| !o.error && o.summary == d.summary && !o.rule.as_ref().is_some_and(|r| matches!(r.1, crate::analysis::Checked::Check(_)))) };
        match twin {
            Some((_, n)) => *n += 1,
            None => out.push((d, 0)),
        }
    }
    out.into_iter().map(|(mut d, n)| {
        if n > 0 {
            d.detail += &format!("{}(and {}{} similar warning{} elsewhere)", if d.detail.is_empty() { "" } else { "\n\n" }, if n == 1 { "one" } else { "" }, if n == 1 { " more".into() } else { format!("{n} more") }, if n == 1 { "" } else { "s" });
        }
        d
    }).collect()
}

/// Where a range starts, for mentioning it within a message.
pub fn place(r: Range) -> String {
    hcl::source(r.file).map_or(String::new(), |s| {
        let (l, c) = line_col(&s.text, r.start);
        format!("{}:{l},{c}", s.name)
    })
}

/// The whole range as the configuration language writes it.
pub fn span(r: Range) -> String {
    hcl::source(r.file).map_or(String::new(), |s| {
        let (end, n) = line_col(&s.text, r.end);
        let from = place(r);
        if line_col(&s.text, r.start).0 == end { format!("{from}-{n}") } else { format!("{from}-{end},{n}") }
    })
}
