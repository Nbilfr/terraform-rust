//! HCL native syntax: a scannerless recursive-descent parser.
//!
//! Source ranges are byte offsets into a registered file; lines and columns are
//! only computed when a diagnostic is actually rendered.

use crate::num::Num;
use crate::value::{Str, Type, Value};
use std::sync::{Arc, RwLock};
use unicode_normalization::UnicodeNormalization;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Range {
    pub file: u32,
    pub start: u32,
    pub end: u32,
}

impl Range {
    pub fn to(self, end: Range) -> Range {
        Range { end: end.end, ..self }
    }
}

pub struct Source {
    pub name: String,
    pub text: Arc<str>,
    /// Problems name the place in this file, but do not quote it.
    pub hidden: std::sync::atomic::AtomicBool,
}

static SOURCES: RwLock<Vec<Arc<Source>>> = RwLock::new(Vec::new());

pub fn add_source(name: &str, text: &str) -> u32 {
    let mut s = SOURCES.write().unwrap_or_else(|e| e.into_inner());
    s.push(Arc::new(Source { name: name.into(), text: text.into(), hidden: Default::default() }));
    (s.len() - 1) as u32
}

pub fn source(id: u32) -> Option<Arc<Source>> {
    SOURCES.read().unwrap_or_else(|e| e.into_inner()).get(id as usize).cloned()
}

#[derive(Clone, Debug)]
pub struct SynErr {
    pub summary: String,
    pub detail: String,
    pub range: Range,
}

type Res<T> = Result<T, SynErr>;

#[derive(Clone, Debug)]
pub struct Expr {
    pub k: Ek,
    pub r: Range,
}

#[derive(Clone, Debug)]
pub enum Step {
    Attr(Str, Range),
    Index(Value, Range),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Gt,
    Le,
    Ge,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
}

#[derive(Clone, Debug)]
pub enum Ek {
    Lit(Value),
    /// Concatenation of parts, always producing a string.
    Template(Vec<Expr>),
    /// `"${expr}"` alone, which keeps the type of the inner expression.
    Wrap(Box<Expr>),
    /// Joins the results of a `%{ for }` directive.
    Join(Box<Expr>),
    Ref(Str, Vec<Step>),
    Rel(Box<Expr>, Vec<Step>),
    Index(Box<Expr>, Box<Expr>),
    Splat { src: Box<Expr>, each: Box<Expr>, attr_only: bool },
    /// The current element inside a splat expression.
    SplatItem,
    Call { name: Str, name_r: Range, args: Vec<Expr>, expand: bool },
    Cond(Box<Expr>, Box<Expr>, Box<Expr>),
    Bin(Op, Box<Expr>, Box<Expr>),
    Not(Box<Expr>),
    Neg(Box<Expr>),
    Paren(Box<Expr>),
    Tuple(Vec<Expr>),
    Object(Vec<(Expr, Expr)>),
    For(Box<ForExpr>),
}

#[derive(Clone, Debug)]
pub struct ForExpr {
    pub key_var: Option<Str>,
    pub val_var: Str,
    pub coll: Expr,
    /// Present for the object form.
    pub key: Option<Expr>,
    pub val: Expr,
    pub cond: Option<Expr>,
    pub group: bool,
}

#[derive(Clone, Debug)]
pub struct Attr {
    pub name: Str,
    pub name_r: Range,
    pub expr: Expr,
}

#[derive(Clone, Debug)]
pub struct Block {
    pub ty: Str,
    pub ty_r: Range,
    pub labels: Vec<(Str, Range)>,
    pub body: Body,
}

impl Block {
    /// The block header, which is what diagnostics usually point at.
    pub fn header(&self) -> Range {
        self.labels.last().map_or(self.ty_r, |l| self.ty_r.to(l.1))
    }
}

#[derive(Clone, Debug, Default)]
pub struct Body {
    pub attrs: Vec<Attr>,
    pub blocks: Vec<Block>,
    /// The closing brace, or the end of the file.
    pub end: Range,
    /// The opening brace, if there is one.
    pub open: Range,
}

impl Body {
    pub fn attr(&self, name: &str) -> Option<&Attr> {
        self.attrs.iter().find(|a| &*a.name == name)
    }
}

impl Expr {
    fn new(k: Ek, r: Range) -> Expr {
        Expr { k, r }
    }

    /// Visits every reference that is not a local iteration variable.
    pub fn refs<'a>(&'a self, f: &mut dyn FnMut(&'a Str, &'a [Step], Range)) {
        self.walk_refs(&mut Vec::new(), f)
    }

    fn walk_refs<'a>(
        &'a self,
        bound: &mut Vec<&'a Str>,
        f: &mut dyn FnMut(&'a Str, &'a [Step], Range),
    ) {
        match &self.k {
            Ek::Lit(_) | Ek::SplatItem => {}
            Ek::Ref(root, steps) => {
                if !bound.contains(&root) {
                    f(root, steps, self.r)
                }
            }
            Ek::Template(es) | Ek::Tuple(es) | Ek::Call { args: es, .. } => {
                es.iter().for_each(|e| e.walk_refs(bound, f))
            }
            Ek::Wrap(e) | Ek::Join(e) | Ek::Rel(e, _) | Ek::Not(e) | Ek::Neg(e) | Ek::Paren(e) => {
                e.walk_refs(bound, f)
            }
            Ek::Index(a, b) | Ek::Bin(_, a, b) => {
                a.walk_refs(bound, f);
                b.walk_refs(bound, f);
            }
            Ek::Splat { src, each, .. } => {
                src.walk_refs(bound, f);
                each.walk_refs(bound, f);
            }
            Ek::Cond(a, b, c) => [a, b, c].into_iter().for_each(|e| e.walk_refs(bound, f)),
            Ek::Object(items) => {
                for (k, v) in items {
                    // A bare word in key position is a literal, not a reference.
                    if k.keyword().is_none() {
                        k.walk_refs(bound, f);
                    }
                    v.walk_refs(bound, f);
                }
            }
            Ek::For(fe) => {
                fe.coll.walk_refs(bound, f);
                let n = bound.len();
                bound.extend(fe.key_var.iter());
                bound.push(&fe.val_var);
                for e in fe.key.iter().chain([&fe.val]).chain(fe.cond.iter()) {
                    e.walk_refs(bound, f);
                }
                bound.truncate(n);
            }
        }
    }

    /// Visits this expression and everything inside it.
    pub fn visit<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        f(self);
        match &self.k {
            Ek::Lit(_) | Ek::SplatItem | Ek::Ref(..) => {}
            Ek::Template(es) | Ek::Tuple(es) | Ek::Call { args: es, .. } => es.iter().for_each(|e| e.visit(f)),
            Ek::Wrap(e) | Ek::Join(e) | Ek::Rel(e, _) | Ek::Not(e) | Ek::Neg(e) | Ek::Paren(e) => e.visit(f),
            Ek::Index(a, b) | Ek::Bin(_, a, b) => [a, b].into_iter().for_each(|e| e.visit(f)),
            Ek::Splat { src, each, .. } => [src, each].into_iter().for_each(|e| e.visit(f)),
            Ek::Cond(a, b, c) => [a, b, c].into_iter().for_each(|e| e.visit(f)),
            Ek::Object(items) => items.iter().for_each(|(k, v)| {
                k.visit(f);
                v.visit(f);
            }),
            Ek::For(fe) => [&fe.coll, &fe.val].into_iter().chain(&fe.key).chain(&fe.cond).for_each(|e| e.visit(f)),
        }
    }

    /// A bare identifier such as `string` in `type = string`.
    pub fn keyword(&self) -> Option<&Str> {
        match &self.k {
            Ek::Ref(root, steps) if steps.is_empty() => Some(root),
            _ => None,
        }
    }
}

const MAX_DEPTH: usize = 200;

struct P<'a> {
    src: &'a str,
    s: &'a [u8],
    i: usize,
    file: u32,
    /// Newlines are insignificant inside parentheses and brackets.
    multiline: bool,
    depth: usize,
    quoted_names: bool,
    errs: Vec<SynErr>,
    /// Set after a syntax error, which may cause others.
    lost: bool,
    /// Set when the last value could not be read to its end.
    broken: bool,
    /// Where top-level blocks begin and end, with their headers.
    tops: Vec<(u32, u32, String)>,
}

/// Where top-level blocks begin and end, with their headers. The one that a
/// syntax error is in goes on to the end of the file.
pub fn outline(file: u32) -> Vec<(u32, u32, String)> {
    let Some(s) = source(file) else { return Vec::new() };
    let mut p = P::new(&s.text, file, 0);
    let _ = p.body(None);
    p.tops
}

pub fn is_ident_start(c: char) -> bool {
    c.is_alphabetic() || c == '_'
}

pub fn is_ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '-'
}

pub fn valid_identifier(s: &str) -> bool {
    s.chars().next().is_some_and(is_ident_start) && s.chars().all(is_ident_char)
}

pub fn parse_body(file: u32) -> Res<Body> {
    let (body, errs) = parse_loose(file);
    errs.into_iter().next().map_or(Ok(body), Err)
}

/// Reads as much of a file as can be understood, and says what cannot.
pub fn parse_loose(file: u32) -> (Body, Vec<SynErr>) {
    let src = source(file).expect("source registered before parsing");
    let mut p = P::new(&src.text, file, 0);
    if p.src.starts_with('\u{feff}') {
        p.i = 3;
    }
    match p.body(None) {
        Ok(b) => (b, p.errs),
        Err(e) => {
            p.errs.push(e);
            (Body::default(), p.errs)
        }
    }
}

/// Parses a CLI configuration file, whose older syntax lets argument names be
/// quoted.
pub fn parse_settings(file: u32) -> Res<Body> {
    let src = source(file).expect("source registered before parsing");
    let mut p = P::new(&src.text, file, if src.text.starts_with('\u{feff}') { 3 } else { 0 });
    p.quoted_names = true;
    let b = p.body(None)?;
    p.errs.into_iter().next().map_or(Ok(b), Err)
}

/// Parses a standalone expression, as used by `-var` and the console.
pub fn parse_expr(file: u32) -> Res<Expr> {
    let src = source(file).expect("source registered before parsing");
    let mut p = P::new(&src.text, file, 0);
    p.multiline = true;
    let e = p.expr()?;
    p.ws();
    if p.i < p.s.len() {
        return Err(p.err_here(
            "Extra characters after expression",
            "An expression was successfully parsed, but extra characters were found after it.",
        ));
    }
    Ok(e)
}

/// Parses a source that consists of nothing but an address.
pub fn parse_address(file: u32) -> Res<(Str, Vec<Step>)> {
    parse_steps(file, false)
}

/// The same, where `[*]` may stand for every key and gives an unknown one.
pub fn parse_partial_address(file: u32) -> Res<(Str, Vec<Step>)> {
    parse_steps(file, true)
}

fn parse_steps(file: u32, splat: bool) -> Res<(Str, Vec<Step>)> {
    let src = source(file).expect("source registered before parsing");
    let mut p = P::new(&src.text, file, 0);
    p.multiline = true;
    let Some((root, _)) = p.ident() else { return Err(p.err_here("Variable name required", "Must begin with a variable name.")) };
    let mut steps = Vec::new();
    loop {
        p.ws();
        let start = p.i;
        if p.eof() {
            return Ok((root, steps));
        }
        if p.eat(".") {
            let Some((n, _)) = p.ident() else {
                let what = if p.peek() == b'*' { "Splat expressions (.*) may not be used here." } else { "Dot must be followed by attribute name." };
                return Err(p.err_here("Attribute name required", what));
            };
            steps.push(Step::Attr(n, p.range(start)));
            continue;
        }
        if !p.eat("[") {
            return Err(p.err_here("Invalid character", "Expected an attribute access or an index operator."));
        }
        p.ws();
        let key = match p.peek() {
            b'"' | b'0'..=b'9' => p.expr()?,
            b'*' if splat => {
                p.eat("*");
                Expr::new(Ek::Lit(Value::unknown(crate::value::Type::Dyn)), p.range(start))
            }
            b'*' => return Err(p.err_here("Attribute name required", "Splat expressions ([*]) may not be used here.")),
            _ => return Err(p.err_here("Index value required", "Index brackets must contain either a literal number or a literal string.")),
        };
        let Ek::Lit(v) = key.k else { return Err(p.err_here("Index value required", "Index brackets must contain either a literal number or a literal string.")) };
        if !p.eat("]") {
            return Err(p.err_here("Unclosed index brackets", "Index key must be followed by a closing bracket."));
        }
        steps.push(Step::Index(v, p.range(start)));
    }
}

/// Parses a whole file as a template, for `templatefile`.
pub fn parse_template(file: u32) -> Res<Expr> {
    let src = source(file).expect("source registered before parsing");
    let mut p = P::new(&src.text, file, 0);
    let parts = p.template_parts(End::Eof)?;
    let r = p.range(0);
    Ok(finish_template(build_template(&mut parts.into_iter().peekable(), r, None)?.0, r))
}

#[derive(Clone, Copy, PartialEq)]
enum End {
    Quote,
    Eof,
}

enum Part {
    Lit(String, Range),
    Interp(Expr),
    If(Expr, Range),
    Else(Range),
    EndIf(Range),
    For(Option<Str>, Str, Expr, Range),
    EndFor(Range),
}

fn finish_template(mut parts: Vec<Expr>, r: Range) -> Expr {
    let lone_interp =
        parts.len() == 1 && !matches!(parts[0].k, Ek::Lit(_) | Ek::Join(_) | Ek::Template(_));
    if lone_interp {
        let inner = parts.remove(0);
        return Expr::new(Ek::Wrap(Box::new(inner)), r);
    }
    if parts.is_empty() {
        return Expr::new(Ek::Lit(Value::str("")), r);
    }
    if parts.len() == 1 {
        if let Ek::Lit(_) = parts[0].k {
            return Expr::new(parts.remove(0).k, r);
        }
    }
    Expr::new(Ek::Template(parts), r)
}

#[derive(PartialEq)]
enum Stop {
    End,
    Else,
    EndIf,
    EndFor,
}

type Parts = std::iter::Peekable<std::vec::IntoIter<Part>>;

fn build_template(it: &mut Parts, whole: Range, open: Option<Range>) -> Res<(Vec<Expr>, Stop)> {
    let mut out = Vec::new();
    let unexpected = |what: &str, range| {
        Err(SynErr {
            summary: format!("Unexpected {what} directive"),
            detail: format!("The control directives within this template are not balanced: {what} has no matching opening directive."),
            range,
        })
    };
    while let Some(part) = it.next() {
        match part {
            Part::Lit(s, r) => out.push(Expr::new(Ek::Lit(Value::str(s)), r)),
            Part::Interp(e) => out.push(e),
            Part::If(cond, r) => {
                let (yes, stop) = build_template(it, whole, Some(r))?;
                let mut no = Vec::new();
                match stop {
                    Stop::Else => {
                        let (n, stop) = build_template(it, whole, Some(r))?;
                        if stop != Stop::EndIf {
                            return unexpected("else", r);
                        }
                        no = n;
                    }
                    Stop::EndIf => {}
                    _ => return unexpected("endfor", r),
                }
                let k = Ek::Cond(
                    Box::new(cond),
                    Box::new(Expr::new(Ek::Template(yes), r)),
                    Box::new(Expr::new(Ek::Template(no), r)),
                );
                // Templates inside a directive always concatenate as strings.
                out.push(Expr::new(Ek::Template(vec![Expr::new(k, r)]), r));
            }
            Part::For(key_var, val_var, coll, r) => {
                let (body, stop) = build_template(it, whole, Some(r))?;
                if stop != Stop::EndFor {
                    return unexpected("endif", r);
                }
                let val = Expr::new(Ek::Template(body), r);
                let fe = ForExpr { key_var, val_var, coll, key: None, val, cond: None, group: false };
                let f = Expr::new(Ek::For(Box::new(fe)), r);
                out.push(Expr::new(Ek::Join(Box::new(f)), r));
            }
            Part::Else(r) => return if open.is_some() { Ok((out, Stop::Else)) } else { unexpected("else", r) },
            Part::EndIf(r) => {
                return if open.is_some() { Ok((out, Stop::EndIf)) } else { unexpected("endif", r) }
            }
            Part::EndFor(r) => {
                return if open.is_some() { Ok((out, Stop::EndFor)) } else { unexpected("endfor", r) }
            }
        }
    }
    match open {
        Some(range) => Err(SynErr {
            summary: "Unclosed template directive".into(),
            detail: "This template directive has no matching end directive.".into(),
            range,
        }),
        None => Ok((out, Stop::End)),
    }
}

impl<'a> P<'a> {
    fn new(src: &'a str, file: u32, i: usize) -> P<'a> {
        P { src, s: src.as_bytes(), i, file, multiline: false, depth: 0, quoted_names: false, errs: Vec::new(), lost: false, broken: false, tops: Vec::new() }
    }

    fn range(&self, start: usize) -> Range {
        Range { file: self.file, start: start as u32, end: self.i as u32 }
    }

    fn at(&self, start: usize, end: usize) -> Range {
        Range { file: self.file, start: start as u32, end: end as u32 }
    }

    fn here(&self) -> Range {
        let n = self.src[self.i..].chars().next().map_or(0, char::len_utf8);
        self.at(self.i, self.i + n)
    }

    fn err(&self, summary: &str, detail: impl Into<String>, range: Range) -> SynErr {
        SynErr { summary: summary.into(), detail: detail.into(), range }
    }

    fn err_here(&self, summary: &str, detail: impl Into<String>) -> SynErr {
        self.err(summary, detail, self.here())
    }

    fn peek(&self) -> u8 {
        self.s.get(self.i).copied().unwrap_or(0)
    }

    fn looking(&self, t: &str) -> bool {
        self.s[self.i..].starts_with(t.as_bytes())
    }

    fn eof(&self) -> bool {
        self.i >= self.s.len()
    }

    /// Skips spaces and comments, plus newlines when they are insignificant.
    fn ws(&mut self) {
        loop {
            match self.peek() {
                b' ' | b'\t' => self.i += 1,
                b'\r' if self.s.get(self.i + 1) == Some(&b'\n') && !self.multiline => return,
                b'\n' | b'\r' if self.multiline => self.i += 1,
                b'#' => self.line_comment(),
                b'/' if self.looking("//") => self.line_comment(),
                b'/' if self.looking("/*") => {
                    self.i = self.src[self.i + 2..].find("*/").map_or(self.s.len(), |n| self.i + n + 4)
                }
                _ => return,
            }
        }
    }

    fn line_comment(&mut self) {
        self.i = self.src[self.i..].find('\n').map_or(self.s.len(), |n| self.i + n);
    }

    fn ws_nl(&mut self) {
        let saved = std::mem::replace(&mut self.multiline, true);
        self.ws();
        self.multiline = saved;
    }

    fn eat(&mut self, t: &str) -> bool {
        self.ws();
        let hit = self.looking(t);
        if hit {
            self.i += t.len();
        }
        hit
    }

    fn ident(&mut self) -> Option<(Str, Range)> {
        self.ws();
        let start = self.i;
        let rest = &self.src[start..];
        if !rest.chars().next().is_some_and(is_ident_start) {
            return None;
        }
        self.i += rest.find(|c| !is_ident_char(c)).unwrap_or(rest.len());
        let name: String = self.src[start..self.i].nfc().collect();
        Some((name.into(), self.range(start)))
    }

    fn peek_word(&mut self, w: &str) -> bool {
        self.ws();
        let save = self.i;
        let hit = self.ident().is_some_and(|(n, _)| &*n == w);
        self.i = save;
        hit
    }

    /// Notes a problem. Later ones may only be consequences of the first.
    fn problem(&mut self, e: SynErr) {
        if !self.lost {
            self.errs.push(e);
        }
    }

    /// Goes on to the end of the line that a broken item ends on.
    fn skip_item(&mut self) {
        self.lost = true;
        let mut open = 0usize;
        while !self.eof() {
            match self.peek() {
                b'\n' if open == 0 => return,
                b'{' | b'[' | b'(' => open += 1,
                b'}' | b']' | b')' => open = open.saturating_sub(1),
                _ => {}
            }
            self.pass();
        }
    }

    /// Goes on past the brace that closes the current block.
    fn skip_block(&mut self) {
        self.lost = true;
        let mut open = 0usize;
        while !self.eof() {
            match self.peek() {
                b'}' if open == 0 => {
                    self.i += 1;
                    return;
                }
                b'{' => open += 1,
                b'}' => open -= 1,
                _ => {}
            }
            self.pass();
        }
    }

    /// Passes one character, comment or string.
    fn pass(&mut self) {
        let start = self.i;
        match self.peek() {
            b'#' => self.line_comment(),
            b'/' if self.looking("//") || self.looking("/*") => self.ws(),
            b'"' => {
                let (depth, multiline) = (self.depth, self.multiline);
                if self.quoted().is_err() {
                    (self.depth, self.multiline) = (depth, multiline);
                    self.i = start;
                    self.line_comment();
                }
            }
            _ => self.i += self.here().end as usize - self.i,
        }
        if self.i == start {
            self.i += 1;
        }
    }

    /// Reads the name of an argument or block.
    fn name(&mut self) -> Res<Option<(Str, Range)>> {
        self.ws();
        if !self.quoted_names || self.peek() != b'"' {
            return Ok(self.ident());
        }
        let e = self.quoted()?;
        Ok(match &e.k {
            Ek::Lit(v) => v.as_str().map(|s| (Str::from(s), e.r)),
            _ => None,
        })
    }

    /// Reads the value of an argument. A broken one stands for anything.
    fn value(&mut self) -> Expr {
        let (start, depth, multiline) = (self.i, self.depth, self.multiline);
        self.expr().unwrap_or_else(|e| {
            (self.depth, self.multiline) = (depth, multiline);
            self.problem(e);
            self.lost = true;
            self.broken = true;
            Expr::new(Ek::Lit(Value::unknown(Type::Dyn)), self.range(start))
        })
    }

    fn body(&mut self, open: Option<Range>) -> Res<Body> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err(self.err_here("Configuration too deeply nested", "Blocks are nested too deeply."));
        }
        const NEEDED: &str = "Argument or block definition required";
        let mut body = Body::default();
        loop {
            self.ws_nl();
            if self.eof() {
                if let Some(r) = open {
                    self.problem(self.err("Unclosed configuration block", "There is no closing brace for this block before the end of the file. This may be caused by incorrect brace nesting elsewhere in this file.", r));
                    self.lost = true;
                }
                body.end = self.here();
                break;
            }
            if open.is_some() && self.peek() == b'}' {
                body.end = self.here();
                self.i += 1;
                break;
            }
            let Some((name, name_r)) = self.name()? else {
                let e = match self.peek() {
                    b'"' => self.err("Invalid argument name", "Argument names must not be quoted.", self.here()),
                    _ => self.err(NEEDED, "An argument or block definition is required here.", self.here()),
                };
                self.problem(e);
                body.end = self.here();
                self.skip_block();
                break;
            };
            self.ws();
            if self.peek() == b'=' && !self.looking("==") {
                self.i += 1;
                let expr = self.value();
                if let Some(prev) = body.attr(&name) {
                    let at = crate::core::place(prev.name_r);
                    self.errs.push(self.err("Attribute redefined", format!("The argument \"{name}\" was already set at {at}. Each argument may be set only once."), name_r));
                } else {
                    body.attrs.push(Attr { name, name_r, expr });
                }
                self.ws();
                let ended = self.eof() || matches!(self.peek(), b'\n' | b'\r');
                if std::mem::take(&mut self.broken) {
                    self.skip_item();
                } else if !ended {
                    let e = if self.peek() == b',' {
                        self.err_here("Unexpected comma after argument", "Argument definitions must be separated by newlines, not commas. An argument definition must end with a newline.")
                    } else {
                        self.err_here("Missing newline after argument", "An argument definition must end with a newline.")
                    };
                    self.problem(e);
                    self.skip_item();
                }
                continue;
            }
            if !matches!(self.peek(), b'"' | b'{') && !self.src[self.i..].starts_with(is_ident_start) {
                self.errs.push(self.err(NEEDED, format!("An argument or block definition is required here. To set an argument, use the equals sign \"=\" to introduce the argument value."), name_r));
                self.skip_item();
                continue;
            }
            let block = self.block(name, name_r)?;
            body.blocks.push(block);
            self.ws();
            if !self.eof() && !matches!(self.peek(), b'\n' | b'\r') {
                self.problem(self.err_here("Missing newline after block definition", "A block definition must end with a newline."));
                self.skip_item();
            }
        }
        self.depth -= 1;
        Ok(body)
    }

    /// Reads the only argument of a block that is written on a single line.
    fn single(&mut self, open: Range) -> Res<Body> {
        const NEEDED: &str = "Argument or block definition required";
        const BAD: &str = "Invalid single-argument block definition";
        let mut body = Body::default();
        match self.name()? {
            None => {
                self.errs.push(self.err_here(NEEDED, "An argument or block definition is required here."));
                self.skip_item();
            }
            Some((name, name_r)) => {
                self.ws();
                if self.peek() == b'=' && !self.looking("==") {
                    self.i += 1;
                    let expr = self.value();
                    if std::mem::take(&mut self.broken) {
                        self.skip_item();
                    }
                    body.attrs.push(Attr { name, name_r, expr });
                } else if matches!(self.peek(), b'"' | b'{') || self.src[self.i..].starts_with(is_ident_start) {
                    self.errs.push(self.err("Argument definition required", format!("A single-line block definition can contain only a single argument. If you meant to define argument {}, use an equals sign to assign it a value. To define a nested block, place it on a line of its own within its parent block.", crate::value::go_quote(&name)), name_r.to(self.here())));
                    self.skip_item();
                } else {
                    self.errs.push(self.err(NEEDED, "An argument or block definition is required here. To set an argument, use the equals sign \"=\" to introduce the argument value.", name_r));
                    self.skip_item();
                }
            }
        }
        self.ws();
        body.end = self.here();
        if self.peek() == b'}' {
            self.i += 1;
            return Ok(body);
        }
        if !self.lost {
            let e = if self.eof() {
                self.err("Unclosed configuration block", "There is no closing brace for this block before the end of the file. This may be caused by incorrect brace nesting elsewhere in this file.", open)
            } else {
                self.err_here(BAD, match self.peek() {
                    b',' => "Single-line block syntax can include only one argument definition. To define multiple arguments, use the multi-line block syntax with one argument definition per line.",
                    b'\n' | b'\r' => "An argument definition on the same line as its containing block creates a single-line block definition, which must also be closed on the same line. Place the block's closing brace immediately after the argument definition.",
                    _ => "A single-line block definition must end with a closing brace immediately after its single argument definition.",
                })
            };
            self.errs.push(e);
            self.skip_block();
        }
        Ok(body)
    }

    fn block(&mut self, ty: Str, ty_r: Range) -> Res<Block> {
        const BAD: &str = "Invalid block definition";
        let mut labels = Vec::new();
        loop {
            self.ws();
            match self.peek() {
                b'{' => {
                    let open = self.here();
                    let top = self.depth == 1;
                    if top {
                        let name = labels.iter().fold(ty.to_string(), |s, (l, _): &(Str, Range)| s + " " + &crate::value::go_quote(l));
                        self.tops.push((ty_r.start, u32::MAX, name));
                    }
                    self.i += 1;
                    self.ws();
                    let mut body = if self.eof() || matches!(self.peek(), b'\n' | b'\r' | b'}') { self.body(Some(open))? } else { self.single(open)? };
                    body.open = open;
                    if let (true, Some(t)) = (top, self.tops.last_mut()) {
                        t.1 = self.i as u32;
                    }
                    return Ok(Block { ty, ty_r, labels, body });
                }
                b'"' => {
                    let start = self.i;
                    let e = self.quoted()?;
                    if let Ek::Lit(v) = &e.k {
                        labels.push((v.as_str().unwrap_or("").into(), e.r));
                    } else {
                        self.problem(self.err("Invalid string literal", "Template sequences are not allowed in this string. To include a literal \"$\", double it (as \"$$\") to escape it.", self.range(start)));
                        labels.push(("".into(), e.r));
                    }
                }
                _ => {
                    if let Some(l) = self.ident() {
                        labels.push(l);
                        continue;
                    }
                    match self.peek() {
                        b'=' => self.errs.push(self.err_here(BAD, "The equals sign \"=\" indicates an argument definition, and must not be used when defining a block.")),
                        b'\n' | b'\r' => self.errs.push(self.err_here(BAD, "A block definition must have block content delimited by \"{\" and \"}\", starting on the same line as the block header.")),
                        _ => self.problem(self.err_here(BAD, "Either a quoted string block label or an opening brace (\"{\") is expected here.")),
                    }
                    self.skip_item();
                    return Ok(Block { ty, ty_r, labels, body: Body { open: ty_r, end: ty_r, ..Body::default() } });
                }
            }
        }
    }

    fn expr(&mut self) -> Res<Expr> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err(self.err_here("Expression too deeply nested", "Expressions are nested too deeply."));
        }
        let cond = self.binary(0)?;
        let out = if self.eat("?") {
            let yes = self.expr()?;
            if !self.eat(":") {
                return Err(self.err_here(
                    "Missing false expression in conditional",
                    "The conditional operator (...?...:...) requires a false expression, delimited by a colon.",
                ));
            }
            let no = self.expr()?;
            let r = cond.r.to(no.r);
            Expr::new(Ek::Cond(Box::new(cond), Box::new(yes), Box::new(no)), r)
        } else {
            cond
        };
        self.depth -= 1;
        Ok(out)
    }

    fn binary(&mut self, level: usize) -> Res<Expr> {
        const LEVELS: [&[(&str, Op)]; 6] = [
            &[("||", Op::Or)],
            &[("&&", Op::And)],
            &[("==", Op::Eq), ("!=", Op::Ne)],
            &[(">=", Op::Ge), ("<=", Op::Le), (">", Op::Gt), ("<", Op::Lt)],
            &[("+", Op::Add), ("-", Op::Sub)],
            &[("*", Op::Mul), ("/", Op::Div), ("%", Op::Mod)],
        ];
        let Some(ops) = LEVELS.get(level) else { return self.unary() };
        let mut lhs = self.binary(level + 1)?;
        'next: loop {
            self.ws();
            for (tok, op) in *ops {
                if self.looking(tok) {
                    self.i += tok.len();
                    let rhs = self.binary(level + 1)?;
                    let r = lhs.r.to(rhs.r);
                    lhs = Expr::new(Ek::Bin(*op, Box::new(lhs), Box::new(rhs)), r);
                    continue 'next;
                }
            }
            return Ok(lhs);
        }
    }

    fn unary(&mut self) -> Res<Expr> {
        self.ws();
        let start = self.i;
        let c = self.peek();
        if c == b'-' || (c == b'!' && !self.looking("!=")) {
            self.i += 1;
            self.depth += 1;
            if self.depth > MAX_DEPTH {
                return Err(self.err_here("Expression too deeply nested", "Expressions are nested too deeply."));
            }
            let e = Box::new(self.unary()?);
            self.depth -= 1;
            return Ok(Expr::new(if c == b'-' { Ek::Neg(e) } else { Ek::Not(e) }, self.range(start)));
        }
        let term = self.term()?;
        self.postfix(term)
    }

    /// Runs `f` with newlines ignored, as inside brackets.
    fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        let saved = std::mem::replace(&mut self.multiline, true);
        let out = f(self);
        self.multiline = saved;
        out
    }

    fn postfix(&mut self, mut e: Expr) -> Res<Expr> {
        loop {
            self.ws();
            let start = self.i;
            match self.peek() {
                b'.' if !self.looking("...") => {
                    self.i += 1;
                    self.ws();
                    if self.eat("*") {
                        // An attribute-only splat consumes the attributes after it.
                        let mut each = Expr::new(Ek::SplatItem, self.range(start));
                        while self.peek() == b'.' && !self.looking("...") {
                            self.i += 1;
                            let step = self.attr_step()?;
                            each = push_step(each, step, self.range(start));
                        }
                        let r = e.r.to(self.range(start));
                        e = Expr::new(Ek::Splat { src: Box::new(e), each: Box::new(each), attr_only: true }, r);
                    } else {
                        let step = self.attr_step()?;
                        let r = e.r.to(self.range(start));
                        e = push_step(e, step, r);
                    }
                }
                b'[' => {
                    self.i += 1;
                    let splat = self.nested(|p| {
                        let save = p.i;
                        if p.eat("*") && p.eat("]") {
                            return Ok(true);
                        }
                        p.i = save;
                        Ok(false)
                    })?;
                    if splat {
                        // A full splat consumes every following traversal step.
                        let item = Expr::new(Ek::SplatItem, self.range(start));
                        let each = self.splat_tail(item)?;
                        let r = e.r.to(self.range(start));
                        e = Expr::new(Ek::Splat { src: Box::new(e), each: Box::new(each), attr_only: false }, r);
                        continue;
                    }
                    e = self.index(e, start)?;
                }
                _ => return Ok(e),
            }
        }
    }

    fn splat_tail(&mut self, mut each: Expr) -> Res<Expr> {
        loop {
            let start = self.i;
            if self.peek() == b'.' && !self.looking("...") && !self.looking(".*") {
                self.i += 1;
                let step = self.attr_step()?;
                each = push_step(each, step, self.range(start));
            } else if self.peek() == b'[' && !self.looking("[*]") {
                self.i += 1;
                each = self.index(each, start)?;
            } else {
                return Ok(each);
            }
        }
    }

    fn index(&mut self, coll: Expr, start: usize) -> Res<Expr> {
        let key = self.nested(|p| {
            let k = p.expr()?;
            if !p.eat("]") {
                return Err(p.err_here(
                    "Missing close bracket on index",
                    "The index operator must end with a closing bracket (\"]\").",
                ));
            }
            Ok(k)
        })?;
        let r = coll.r.to(self.range(start));
        if let Ek::Lit(v) = &key.k {
            return Ok(push_step(coll, Step::Index(v.clone(), self.range(start)), r));
        }
        Ok(Expr::new(Ek::Index(Box::new(coll), Box::new(key)), r))
    }

    fn attr_step(&mut self) -> Res<Step> {
        self.ws();
        let start = self.i;
        if self.peek().is_ascii_digit() {
            // Legacy index syntax: foo.0.bar
            while self.peek().is_ascii_digit() {
                self.i += 1;
            }
            let n = Num::parse(&self.src[start..self.i]).unwrap_or(Num::Int(0));
            return Ok(Step::Index(Value::num(n), self.range(start)));
        }
        match self.ident() {
            Some((n, r)) => Ok(Step::Attr(n, r)),
            None => Err(self.err_here("Invalid attribute name", "An attribute name is required after a dot.")),
        }
    }

    fn term(&mut self) -> Res<Expr> {
        self.ws();
        let start = self.i;
        match self.peek() {
            b'(' => {
                self.i += 1;
                let e = self.nested(|p| {
                    let e = p.expr()?;
                    if !p.eat(")") {
                        return Err(p.err_here(
                            "Unbalanced parentheses",
                            "Expected a closing parenthesis to terminate the expression.",
                        ));
                    }
                    Ok(e)
                })?;
                Ok(Expr::new(Ek::Paren(Box::new(e)), self.range(start)))
            }
            b'[' => {
                self.i += 1;
                self.nested(|p| p.tuple(start))
            }
            b'{' => {
                self.i += 1;
                self.nested(|p| p.object(start))
            }
            b'"' => self.quoted(),
            b'<' if self.looking("<<") => self.heredoc(),
            b'0'..=b'9' => self.number(),
            _ => {
                let Some((name, name_r)) = self.ident() else {
                    return Err(if self.eof() {
                        self.err_here("Missing expression", "Expected the start of an expression, but found the end of the file.")
                    } else {
                        self.err_here("Invalid expression", "Expected the start of an expression, but found an invalid expression token.")
                    });
                };
                let lit = match &*name {
                    "true" => Some(Value::bool(true)),
                    "false" => Some(Value::bool(false)),
                    "null" => Some(Value::null(Type::Dyn)),
                    _ => None,
                };
                if let Some(v) = lit {
                    return Ok(Expr::new(Ek::Lit(v), name_r));
                }
                self.maybe_call(name, name_r)
            }
        }
    }

    fn maybe_call(&mut self, name: Str, name_r: Range) -> Res<Expr> {
        let mut full = name.to_string();
        let start = name_r.start as usize;
        self.ws();
        while self.looking("::") {
            self.i += 2;
            let Some((n, _)) = self.ident() else {
                return Err(self.err_here("Missing function name", "Function scope resolution symbol :: must be followed by a function name in this scope."));
            };
            full = format!("{full}::{n}");
            self.ws();
        }
        let name_r = self.at(start, start + full.len().max(1));
        if self.peek() != b'(' {
            if full.contains("::") {
                return Err(self.err_here("Missing open parenthesis", "Function selector must be followed by an open parenthesis to begin the function call."));
            }
            return Ok(Expr::new(Ek::Ref(name, Vec::new()), name_r));
        }
        self.i += 1;
        let (args, expand) = self.nested(|p| {
            let (mut args, mut expand) = (Vec::new(), false);
            loop {
                if p.eat(")") {
                    return Ok((args, expand));
                }
                args.push(p.expr()?);
                if p.eat("...") {
                    expand = true;
                    if !p.eat(")") {
                        return Err(p.err_here("Missing closing parenthesis", "An expanded function argument (with ...) must be immediately followed by closing parentheses."));
                    }
                    return Ok((args, expand));
                }
                if p.eat(",") {
                    continue;
                }
                if !p.eat(")") {
                    return Err(p.err_here("Missing argument separator", "A comma is required to separate each function argument from the next."));
                }
                return Ok((args, expand));
            }
        })?;
        Ok(Expr::new(Ek::Call { name: full.into(), name_r, args, expand }, self.range(start)))
    }

    fn number(&mut self) -> Res<Expr> {
        let start = self.i;
        let digits = |p: &mut Self| while p.peek().is_ascii_digit() { p.i += 1 };
        digits(self);
        if self.peek() == b'.' && self.s.get(self.i + 1).is_some_and(u8::is_ascii_digit) {
            self.i += 1;
            digits(self);
        }
        if matches!(self.peek(), b'e' | b'E') {
            let save = self.i;
            self.i += 1;
            if matches!(self.peek(), b'+' | b'-') {
                self.i += 1;
            }
            if self.peek().is_ascii_digit() {
                digits(self);
            } else {
                self.i = save;
            }
        }
        match Num::parse(&self.src[start..self.i]) {
            Some(n) => Ok(Expr::new(Ek::Lit(Value::num(n)), self.range(start))),
            None => Err(self.err("Invalid number literal", "Failed to recognize the value of this number literal.", self.range(start))),
        }
    }

    fn tuple(&mut self, start: usize) -> Res<Expr> {
        if self.peek_word("for") {
            return self.for_expr(start, "]");
        }
        let mut items = Vec::new();
        while !self.eat("]") {
            items.push(self.expr()?);
            if !self.eat(",") {
                if self.eat("]") {
                    break;
                }
                return Err(self.err_here("Missing item separator", "Expected a comma to mark the beginning of the next item."));
            }
        }
        Ok(Expr::new(Ek::Tuple(items), self.range(start)))
    }

    fn object(&mut self, start: usize) -> Res<Expr> {
        if self.peek_word("for") {
            // `for = x` is an ordinary attribute named "for".
            let save = self.i;
            self.ident();
            self.ws();
            let plain = matches!(self.peek(), b'=' | b':');
            self.i = save;
            if !plain {
                return self.for_expr(start, "}");
            }
        }
        let mut items = Vec::new();
        loop {
            self.ws();
            if self.eat("}") {
                break;
            }
            let key = self.expr()?;
            if !self.eat("=") && !self.eat(":") {
                return Err(self.err_here("Missing attribute value", "Expected an attribute value, introduced by an equals sign (\"=\")."));
            }
            // Within an object, a newline ends the item, so it is significant here.
            self.multiline = false;
            let val = self.expr();
            self.ws();
            let sep = matches!(self.peek(), b',' | b'\n' | b'\r');
            self.multiline = true;
            items.push((key, val?));
            if self.peek() == b',' {
                self.i += 1;
            }
            self.ws();
            if !sep && self.peek() != b'}' {
                return Err(self.err_here("Missing attribute separator", "Expected a newline or comma to mark the beginning of the next attribute."));
            }
        }
        Ok(Expr::new(Ek::Object(items), self.range(start)))
    }

    fn for_expr(&mut self, start: usize, close: &str) -> Res<Expr> {
        self.ident();
        let bad = |p: &Self, d: &str| Err(p.err_here("Invalid 'for' expression", d));
        let Some((first, _)) = self.ident() else {
            return bad(self, "For expression requires variable name after 'for'.");
        };
        let (mut key_var, mut val_var) = (None, first);
        if self.eat(",") {
            let Some((v, _)) = self.ident() else {
                return bad(self, "For expression requires value variable name after comma.");
            };
            key_var = Some(std::mem::replace(&mut val_var, v));
        }
        if !self.peek_word("in") {
            return bad(self, "For expression requires the 'in' keyword after its name declarations.");
        }
        self.ident();
        let coll = self.expr()?;
        if !self.eat(":") {
            return bad(self, "For expression requires a colon after the collection expression.");
        }
        let mut val = self.expr()?;
        let mut key = None;
        let mut group = false;
        if self.eat("=>") {
            if close == "]" {
                return bad(self, "Key expression is not valid when building a tuple.");
            }
            key = Some(std::mem::replace(&mut val, self.expr()?));
            group = self.eat("...");
        } else if close == "}" {
            return bad(self, "Key expression is required when building an object.");
        }
        let mut cond = None;
        if self.peek_word("if") {
            self.ident();
            cond = Some(self.expr()?);
        }
        if !self.eat(close) {
            return bad(self, "Extra characters after the end of the 'for' expression.");
        }
        let fe = ForExpr { key_var, val_var, coll, key, val, cond, group };
        Ok(Expr::new(Ek::For(Box::new(fe)), self.range(start)))
    }

    fn quoted(&mut self) -> Res<Expr> {
        let start = self.i;
        self.i += 1;
        let parts = self.template_parts(End::Quote)?;
        let r = self.range(start);
        Ok(finish_template(build_template(&mut parts.into_iter().peekable(), r, None)?.0, r))
    }

    /// Reads literal text and `${}`/`%{}` sequences up to the terminator.
    fn template_parts(&mut self, end: End) -> Res<Vec<Part>> {
        let mut out: Vec<Part> = Vec::new();
        let mut lit = String::new();
        let mut lit_start = self.i;
        let open = self.i.saturating_sub(1);
        let mut trim_next = false;
        loop {
            let Some(c) = self.src[self.i..].chars().next() else {
                if end == End::Quote {
                    return Err(self.err("Unterminated template string", "No closing marker was found for the string.", self.at(open, open + 1)));
                }
                break;
            };
            if end == End::Quote {
                match c {
                    '"' => {
                        self.i += 1;
                        break;
                    }
                    '\n' => return Err(self.err("Invalid multi-line string", "Quoted strings may not be split over multiple lines. To produce a multi-line string, either use the \\n escape to represent a newline character or use the \"heredoc\" multi-line template syntax.", self.at(open, self.i))),
                    '\\' => {
                        self.escape(&mut lit)?;
                        trim_next = false;
                        continue;
                    }
                    _ => {}
                }
            }
            if self.looking("$${") || self.looking("%%{") {
                lit.push_str(&self.src[self.i + 1..self.i + 3]);
                self.i += 3;
                trim_next = false;
                continue;
            }
            if !self.looking("${") && !self.looking("%{") {
                if !(trim_next && c.is_whitespace()) {
                    lit.push(c);
                    trim_next = false;
                }
                self.i += c.len_utf8();
                continue;
            }
            let start = self.i;
            self.i += 2;
            if self.peek() == b'~' {
                self.i += 1;
                lit.truncate(lit.trim_end().len());
            }
            if !lit.is_empty() {
                out.push(Part::Lit(std::mem::take(&mut lit), self.at(lit_start, start)));
            }
            let part = self.nested(|p| if c == '$' { p.expr().map(Part::Interp) } else { p.directive(start) })?;
            self.nested(|p| {
                p.ws();
                Ok(())
            })?;
            trim_next = self.peek() == b'~';
            if trim_next {
                self.i += 1;
            }
            if self.peek() != b'}' {
                return Err(self.err_here(
                    "Extra characters after interpolation expression",
                    "Expected a closing brace to end the interpolation expression, but found extra characters.",
                ));
            }
            self.i += 1;
            lit_start = self.i;
            out.push(part);
        }
        if !lit.is_empty() {
            let e = if end == End::Quote { self.i - 1 } else { self.i };
            out.push(Part::Lit(lit, self.at(lit_start, e)));
        }
        Ok(out)
    }

    fn directive(&mut self, start: usize) -> Res<Part> {
        let Some((kw, _)) = self.ident() else {
            return Err(self.err_here("Invalid template directive", "A template directive keyword (\"if\", \"for\", etc) is expected at the beginning of a %{ sequence."));
        };
        Ok(match &*kw {
            "if" => {
                let e = self.expr()?;
                Part::If(e, self.range(start))
            }
            "else" => Part::Else(self.range(start)),
            "endif" => Part::EndIf(self.range(start)),
            "endfor" => Part::EndFor(self.range(start)),
            "for" => {
                let bad = |p: &Self, d: &str| Err(p.err_here("Invalid 'for' directive", d));
                let Some((first, _)) = self.ident() else {
                    return bad(self, "For directive requires variable name after 'for'.");
                };
                let (mut k, mut v) = (None, first);
                if self.eat(",") {
                    let Some((n, _)) = self.ident() else {
                        return bad(self, "For directive requires value variable name after comma.");
                    };
                    k = Some(std::mem::replace(&mut v, n));
                }
                if !self.peek_word("in") {
                    return bad(self, "For directive requires 'in' keyword after names.");
                }
                self.ident();
                let coll = self.expr()?;
                Part::For(k, v, coll, self.range(start))
            }
            _ => return Err(self.err("Invalid template control keyword", format!("\"{kw}\" is not a valid template control keyword."), self.range(start))),
        })
    }

    fn escape(&mut self, out: &mut String) -> Res<()> {
        let start = self.i;
        let c = self.src[self.i + 1..].chars().next().unwrap_or('\n');
        self.i += 1 + c.len_utf8().min(self.s.len() - self.i - 1);
        let hex = match c {
            'n' => return Ok(out.push('\n')),
            'r' => return Ok(out.push('\r')),
            't' => return Ok(out.push('\t')),
            '"' | '\\' => return Ok(out.push(c)),
            'u' => 4,
            'U' => 8,
            _ => {
                return Err(self.err(
                    "Invalid escape sequence",
                    format!("The symbol {:?} is not a valid escape sequence selector.", c.to_string()),
                    self.range(start),
                ))
            }
        };
        let cp = self.src.get(self.i..self.i + hex).filter(|h| h.bytes().all(|b| b.is_ascii_hexdigit()));
        let cp = cp.and_then(|h| u32::from_str_radix(h, 16).ok()).and_then(char::from_u32);
        match cp {
            Some(c) => {
                self.i += hex;
                out.push(c);
                Ok(())
            }
            None => Err(self.err("Invalid escape sequence", format!("The \\{c} escape sequence must be followed by {hex} hexadecimal digits."), self.range(start))),
        }
    }

    fn heredoc(&mut self) -> Res<Expr> {
        let start = self.i;
        self.i += 2;
        let flush = self.peek() == b'-';
        if flush {
            self.i += 1;
        }
        let Some((tag, _)) = self.ident() else {
            return Err(self.err_here("Invalid heredoc", "A heredoc introducer must be followed by a delimiter word."));
        };
        if self.peek() == b'\r' {
            self.i += 1;
        }
        if self.peek() != b'\n' {
            return Err(self.err_here("Invalid heredoc", "The heredoc delimiter must be immediately followed by a newline."));
        }
        self.i += 1;
        let body = self.i;
        // Find the line holding only the delimiter.
        let mut line = body;
        let end = loop {
            if line >= self.s.len() {
                return Err(self.err("Unterminated template string", "No closing marker was found for the string.", self.range(start)));
            }
            let stop = self.src[line..].find('\n').map_or(self.s.len(), |n| line + n);
            if self.src[line..stop].trim() == &*tag {
                break line;
            }
            line = stop + 1;
        };
        let mut sub = P::new(&self.src[..end], self.file, body);
        let mut parts = sub.template_parts(End::Eof)?;
        // Newlines after the tag belong to the body rather than the heredoc.
        self.i = end + self.src[end..].find(&*tag).unwrap_or(0) + tag.len();
        for p in &mut parts {
            if let Part::Lit(s, _) = p {
                if s.contains('\r') {
                    *s = s.replace("\r\n", "\n");
                }
            }
        }
        if flush {
            strip_indent(&mut parts);
        }
        let r = self.range(start);
        let built = build_template(&mut parts.into_iter().peekable(), r, None)?.0;
        Ok(finish_template(built, r))
    }
}

/// Removes the smallest common indentation from a `<<-` heredoc.
fn strip_indent(parts: &mut [Part]) {
    let mut min = usize::MAX;
    let mut line_start = true;
    for p in parts.iter() {
        if let Part::Lit(s, _) = p {
            for (i, l) in s.split('\n').enumerate() {
                if i > 0 {
                    line_start = true;
                }
                let indent = l.len() - l.trim_start_matches([' ', '\t']).len();
                let is_last = i == s.matches('\n').count();
                // Blank lines do not count, unless an interpolation follows.
                if line_start && (indent < l.len() || (is_last && !l.is_empty())) {
                    min = min.min(indent);
                }
                if !l.is_empty() || !is_last {
                    line_start = false;
                }
            }
        } else {
            if line_start {
                min = 0;
            }
            line_start = false;
        }
    }
    if min == 0 || min == usize::MAX {
        return;
    }
    let mut line_start = true;
    for p in parts.iter_mut() {
        if let Part::Lit(s, _) = p {
            let mut out = String::with_capacity(s.len());
            for (i, l) in s.split('\n').enumerate() {
                if i > 0 {
                    out.push('\n');
                    line_start = true;
                }
                let indent = l.len() - l.trim_start_matches([' ', '\t']).len();
                out.push_str(if line_start { &l[indent.min(min)..] } else { l });
                line_start = false;
            }
            *s = out;
        } else {
            line_start = false;
        }
    }
}

fn push_step(e: Expr, step: Step, r: Range) -> Expr {
    match e.k {
        Ek::Ref(root, mut steps) => {
            steps.push(step);
            Expr::new(Ek::Ref(root, steps), r)
        }
        Ek::Rel(src, mut steps) => {
            steps.push(step);
            Expr::new(Ek::Rel(src, steps), r)
        }
        _ => Expr::new(Ek::Rel(Box::new(e), vec![step]), r),
    }
}

/// One-based line and column of a byte offset.
pub fn line_col(text: &str, off: u32) -> (usize, usize) {
    use unicode_segmentation::UnicodeSegmentation;
    let off = (off as usize).min(text.len());
    let start = text[..off].rfind('\n').map_or(0, |i| i + 1);
    let line = text[..start].matches('\n').count() + 1;
    (line, text[start..off].graphemes(true).count() + 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn body(s: &str) -> Res<Body> {
        parse_body(add_source("t.tf", s))
    }

    fn expr(s: &str) -> Expr {
        parse_expr(add_source("e", s)).unwrap()
    }

    fn lit(e: &Expr) -> &str {
        match &e.k {
            Ek::Lit(v) => v.as_str().unwrap(),
            k => panic!("not a literal: {k:?}"),
        }
    }

    #[test]
    fn parses_blocks_labels_and_nesting() {
        let b = body("# c\nresource \"a\" \"b\" {\n  x = 1 // t\n  nested { y = [1,\n 2] }\n}\nlocals { z = 3 }\n").unwrap();
        assert_eq!(b.blocks.len(), 2);
        assert_eq!(&*b.blocks[0].labels[1].0, "b");
        assert_eq!(b.blocks[0].body.blocks[0].body.attrs.len(), 1);
    }

    #[test]
    fn heredocs_strip_common_indent() {
        let b = body("a = <<-EOT\n    one\n      two\n    EOT\nb = <<X\n  raw\nX\n").unwrap();
        assert_eq!(lit(&b.attrs[0].expr), "one\n  two\n");
        assert_eq!(lit(&b.attrs[1].expr), "  raw\n");
    }

    #[test]
    fn templates_escape_and_wrap() {
        assert_eq!(lit(&expr(r#""a$${b}\t\u00e9""#)), "a${b}\té");
        assert!(matches!(expr(r#""${a}""#).k, Ek::Wrap(_)));
        assert!(matches!(expr(r#""x${a}""#).k, Ek::Template(_)));
        assert!(matches!(expr(r#""%{ if a }x%{ else }y%{ endif }""#).k, Ek::Template(_)));
        assert!(parse_expr(add_source("e", r#""%{ if a }x""#)).is_err());
    }

    #[test]
    fn precedence_and_traversals() {
        let Ek::Bin(Op::Add, _, r) = expr("1 + 2 * 3").k else { panic!() };
        assert!(matches!(r.k, Ek::Bin(Op::Mul, ..)));
        let Ek::Ref(root, steps) = expr("a.b[0].c").k else { panic!() };
        assert_eq!((&*root, steps.len()), ("a", 3));
        assert!(matches!(expr("a[*].b").k, Ek::Splat { attr_only: false, .. }));
        assert!(matches!(expr("{ for k, v in x : k => v... if v }").k, Ek::For(_)));
    }

    #[test]
    fn iteration_variables_are_not_references() {
        let e = expr("[for v in var.x : v.y + local.z]");
        let mut seen = Vec::new();
        e.refs(&mut |r, _, _| seen.push(r.to_string()));
        assert_eq!(seen, ["var", "local"]);
    }

    #[test]
    fn malformed_input_is_an_error_not_a_panic() {
        for s in ["a = ", "a = [1", "b {", "a = \"x", "a = 1 b = 2", "}", "a = <<E\nx", "a = \"\\q\"",
                  "a = {b}", "x \"${y}\" {}", "a = 1\na = 2", "a = \"\\", "a = \"${", "é"] {
            assert!(body(s).is_err(), "{s:?}");
        }
        let deep = || body(&format!("a = {}", "(".repeat(5000))).is_err();
        assert!(crate::with_big_stack(deep));
    }
}
