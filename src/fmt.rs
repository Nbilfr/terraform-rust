//! `terraform fmt`: canonical whitespace for native syntax.

use crate::diag::{Diag, Diags};
use crate::hcl::{self, is_ident_char, is_ident_start};
use crate::session::{Args, Session};
use std::path::{Path, PathBuf};

#[derive(Clone, Copy, PartialEq, Debug)]
enum K {
    Nil, Ident, Num, Open, OBrace, CBrace, OBrack, CBrack, OParen, CParen,
    OQuote, CQuote, Quoted, OHeredoc, Text, CHeredoc, Interp, Control, SeqEnd,
    Comment, Newline, Comma, Dot, Ellipsis, DColon, Equal, Colon, Question, Arith, Cmp, Logic, Bang, Minus, Arrow,
}

#[derive(Clone, Debug)]
struct Tok {
    k: K,
    text: String,
    spaces: usize,
}

fn tok(k: K, text: &str) -> Tok {
    Tok { k, text: text.into(), spaces: 0 }
}

struct Lexer<'a> {
    s: &'a str,
    i: usize,
    out: Vec<Tok>,
}

impl Lexer<'_> {
    fn rest(&self) -> &str {
        &self.s[self.i..]
    }

    fn push(&mut self, k: K, n: usize, spaces: usize) {
        let t = self.s[self.i..self.i + n].to_string();
        self.i += n;
        self.out.push(Tok { k, text: t, spaces });
    }

    /// Normal mode. Stops after the brace that closes a template sequence.
    fn code(&mut self, nested: bool) {
        let mut depth = 0;
        loop {
            let from = self.i;
            self.i += self.rest().len() - self.rest().trim_start_matches([' ', '\t']).len();
            let sp = self.i - from;
            let r = self.rest();
            let Some(c) = r.chars().next() else { return };
            let line = |r: &str| r.find('\n').map_or(r.len(), |i| i + 1);
            match c {
                '\n' => self.push(K::Newline, 1, sp),
                '\r' => self.push(K::Newline, if r.starts_with("\r\n") { 2 } else { 1 }, sp),
                '#' => self.push(K::Comment, line(r), sp),
                '/' if r.starts_with("//") => self.push(K::Comment, line(r), sp),
                '/' if r.starts_with("/*") => self.push(K::Comment, r.find("*/").map_or(r.len(), |i| i + 2), sp),
                '"' => {
                    self.push(K::OQuote, 1, sp);
                    self.template(None);
                }
                '<' if r.starts_with("<<") && r[2..].trim_start_matches('-').starts_with(is_ident_start) => {
                    let n = line(r);
                    let mark = r[2..n].trim_start_matches('-').trim().to_string();
                    self.push(K::OHeredoc, n, sp);
                    self.template(Some(&mark));
                }
                '{' => {
                    depth += 1;
                    self.push(K::OBrace, 1, sp);
                }
                '}' if nested && depth == 0 => return self.push(K::SeqEnd, 1, sp),
                '~' if nested && depth == 0 && r.starts_with("~}") => return self.push(K::SeqEnd, 2, sp),
                '}' => {
                    depth -= 1;
                    self.push(K::CBrace, 1, sp);
                }
                c if is_ident_start(c) => self.push(K::Ident, r.find(|c| !is_ident_char(c)).unwrap_or(r.len()), sp),
                c if c.is_ascii_digit() => {
                    let b = r.as_bytes();
                    let mut n = 0;
                    while n < b.len() && (b[n].is_ascii_digit() || (b[n] == b'.' && b.get(n + 1).is_some_and(u8::is_ascii_digit)) || (matches!(b[n], b'e' | b'E') && b.get(n + 1).is_some_and(|c| c.is_ascii_digit() || matches!(c, b'+' | b'-'))) || (matches!(b[n], b'+' | b'-') && matches!(b[n - 1], b'e' | b'E'))) {
                        n += 1;
                    }
                    self.push(K::Num, n, sp);
                }
                _ => {
                    const OPS: [(&str, K); 29] = [
                        ("...", K::Ellipsis), ("::", K::DColon), ("==", K::Cmp), ("!=", K::Cmp), (">=", K::Cmp), ("<=", K::Cmp), ("=>", K::Arrow), ("&&", K::Logic), ("||", K::Logic),
                        ("[", K::OBrack), ("]", K::CBrack), ("(", K::OParen), (")", K::CParen), (",", K::Comma), (".", K::Dot), ("=", K::Equal), (":", K::Colon), ("?", K::Question),
                        ("+", K::Arith), ("*", K::Arith), ("/", K::Arith), ("%", K::Arith), ("-", K::Minus), ("!", K::Bang), (">", K::Cmp), ("<", K::Cmp), ("&", K::Logic), ("|", K::Logic), (";", K::Comma),
                    ];
                    match OPS.iter().find(|(o, _)| r.starts_with(o)) {
                        Some((o, k)) => self.push(*k, o.len(), sp),
                        None => self.push(K::Open, c.len_utf8(), sp),
                    }
                }
            }
        }
    }

    /// Quoted text, or a heredoc up to its closing marker.
    fn template(&mut self, mark: Option<&str>) {
        let kind = if mark.is_some() { K::Text } else { K::Quoted };
        let mut start = self.i;
        let mut line_start = mark.is_some();
        loop {
            let flush = |l: &mut Self, start: usize| {
                if l.i > start {
                    let t = l.s[start..l.i].to_string();
                    l.out.push(Tok { k: kind, text: t, spaces: 0 });
                }
            };
            let src = self.s;
            let r = &src[self.i..];
            if let (Some(m), true) = (mark, line_start) {
                let end = r.find('\n').unwrap_or(r.len());
                let (found, n) = (r[..end].trim() == m, r[..end].trim_end().len());
                if found {
                    flush(self, start);
                    return self.push(K::CHeredoc, n, 0);
                }
            }
            line_start = false;
            let Some(c) = r.chars().next() else { return flush(self, start) };
            if mark.is_none() && c == '"' {
                flush(self, start);
                return self.push(K::CQuote, 1, 0);
            }
            if r.starts_with("$${") || r.starts_with("%%{") {
                self.i += 3;
            } else if r.starts_with("${") || r.starts_with("%{") {
                let k = if c == '$' { K::Interp } else { K::Control };
                let n = if r[2..].starts_with('~') { 3 } else { 2 };
                flush(self, start);
                self.push(k, n, 0);
                self.code(true);
                start = self.i;
            } else if mark.is_none() && c == '\\' {
                self.i += 1 + r[1..].chars().next().map_or(0, char::len_utf8);
            } else {
                line_start = c == '\n';
                self.i += c.len_utf8();
            }
        }
    }
}

fn change(k: K) -> i32 {
    match k {
        K::OBrace | K::OBrack | K::OParen | K::Control | K::Interp => 1,
        K::CBrace | K::CBrack | K::CParen | K::SeqEnd => -1,
        _ => 0,
    }
}

fn is_newline(t: &Tok) -> bool {
    t.k == K::Newline || (t.k == K::Comment && t.text.ends_with('\n'))
}

/// Simplifies `"${x}"` to `x` where that means the same.
fn unwrap(e: Vec<Tok>) -> Vec<Tok> {
    let n = e.len();
    if n < 5 || e[0].k != K::OQuote || e[1].k != K::Interp || e[n - 2].k != K::SeqEnd || e[n - 1].k != K::CQuote {
        return e;
    }
    let mut quotes = 0;
    for t in &e[2..n - 2] {
        match t.k {
            K::OQuote => quotes += 1,
            K::CQuote => quotes -= 1,
            K::Interp | K::SeqEnd | K::Quoted if quotes == 0 => return e,
            _ => {}
        }
    }
    let inner = &e[2..n - 2];
    let from = inner.iter().position(|t| t.k != K::Newline).unwrap_or(inner.len());
    let to = inner.iter().rposition(|t| t.k != K::Newline).map_or(from, |i| i + 1);
    let mut t = inner[from..to].to_vec();
    let (mut depth, mut outer) = (0, t.first().is_some_and(|t| t.k == K::OParen));
    for (i, x) in t.iter().enumerate() {
        depth += (x.k == K::OParen) as i32 - (x.k == K::CParen) as i32;
        if depth == 0 && i + 1 < t.len() {
            outer = false;
        }
    }
    if t.iter().any(|t| t.k == K::Newline) && !outer {
        t.insert(0, tok(K::OParen, "("));
        t.push(tok(K::CParen, ")"));
    }
    t
}

/// Updates type constraints written the way they were before 0.12.
fn type_expr(e: Vec<Tok>) -> Vec<Tok> {
    let of = |c: &str, t: &str| vec![tok(K::Ident, c), tok(K::OParen, "("), tok(K::Ident, t), tok(K::CParen, ")")];
    match &e[..] {
        [t] if t.k == K::Ident && matches!(&*t.text, "list" | "map" | "set") => of(&t.text, "any"),
        [a, t, b] if a.k == K::OQuote && t.k == K::Quoted && b.k == K::CQuote => match &*t.text {
            "string" => vec![tok(K::Ident, "string")],
            "list" | "map" => of(&t.text, "string"),
            _ => e,
        },
        _ => e,
    }
}

/// Rewrites the attributes and block headers of one body.
fn body(toks: &[Tok], mut i: usize, path: &mut Vec<String>, out: &mut Vec<Tok>) -> usize {
    while i < toks.len() {
        let t = &toks[i];
        if t.k == K::CBrace {
            return i;
        }
        if t.k != K::Ident {
            out.push(t.clone());
            i += 1;
            continue;
        }
        if toks.get(i + 1).is_some_and(|n| n.k == K::Equal) {
            out.extend([t.clone(), toks[i + 1].clone()]);
            let start = i + 2;
            let (mut depth, mut end) = (0, start);
            while end < toks.len() && !(depth == 0 && (is_newline(&toks[end]) || toks[end].k == K::CBrace)) {
                depth += change(toks[end].k) + (toks[end].k == K::OQuote) as i32 - (toks[end].k == K::CQuote) as i32;
                end += 1;
            }
            // A comment before the end of the line is not part of the value.
            let mut stop = end;
            while stop > start && toks[stop - 1].k == K::Comment {
                stop -= 1;
            }
            let e = toks[start..stop].to_vec();
            out.extend(if path.len() == 1 && path[0] == "variable" && t.text == "type" { type_expr(e) } else { unwrap(e) });
            out.extend_from_slice(&toks[stop..end]);
            i = end;
            continue;
        }
        out.push(t.clone());
        i += 1;
        while i < toks.len() && toks[i].k != K::OBrace {
            if toks[i].k == K::Ident {
                out.extend([tok(K::OQuote, "\""), tok(K::Quoted, &toks[i].text), tok(K::CQuote, "\"")]);
            } else {
                out.push(toks[i].clone());
            }
            i += 1;
        }
        if i < toks.len() {
            out.push(toks[i].clone());
            path.push(t.text.clone());
            i = body(toks, i + 1, path, out);
            path.pop();
            if i < toks.len() {
                out.push(toks[i].clone());
                i += 1;
            }
        }
    }
    i
}

fn space_after(s: &Tok, before: K, after: &Tok) -> bool {
    use K::*;
    match (s.k, after.k) {
        (_, Newline) => false,
        (Ident, OParen | DColon) | (DColon, Ident) => false,
        (Dot, _) | (_, Dot | Comma | Ellipsis) => false,
        (Comma, _) => true,
        (Quoted | Text | OQuote | OHeredoc, _) | (_, Quoted | Text | CQuote | CHeredoc) => false,
        (Ident, _) if s.text == "in" && before == Ident => true,
        (Ident | Num, OBrack) => false,
        (k, OBrack) if change(k) < 0 => false,
        (Bang, _) => false,
        (Minus, _) => !matches!(before, Nil | OParen | OBrace | OBrack | Equal | Colon | Comma | Question | Arith | Minus | Cmp | Logic | Bang),
        (OBrace, CBrace) => false,
        (OBrace, _) | (_, CBrace) => true,
        (Interp | Control, OBrace) | (CBrace, SeqEnd) => true,
        (SeqEnd, Interp | Control) => false,
        (k, _) if change(k) > 0 => false,
        (_, k) if change(k) < 0 => false,
        _ => true,
    }
}

#[derive(Default)]
struct Line {
    lead: Vec<Tok>,
    assign: Vec<Tok>,
    comment: Vec<Tok>,
}

fn columns(t: &[Tok]) -> usize {
    use unicode_segmentation::UnicodeSegmentation;
    t.iter().map(|t| t.spaces + t.text.graphemes(true).count()).sum()
}

/// Formats valid source text.
pub fn format(src: &str) -> String {
    let bom = src.starts_with('\u{feff}');
    let src = src.trim_start_matches('\u{feff}');
    let mut l = Lexer { s: src, i: 0, out: Vec::new() };
    l.code(false);
    let mut toks = Vec::new();
    body(&l.out, 0, &mut Vec::new(), &mut toks);
    let mut lines = vec![Line::default()];
    for t in toks {
        let end = is_newline(&t);
        if let Some(l) = lines.last_mut() {
            l.lead.push(t);
        }
        if end {
            lines.push(Line::default());
        }
    }
    for l in &mut lines {
        if l.lead.len() > 1 && l.lead.last().is_some_and(|t| t.k == K::Comment) {
            l.comment = l.lead.split_off(l.lead.len() - 1);
        }
        if let Some(i) = l.lead.iter().skip(1).position(|t| t.k == K::Equal).map(|i| i + 1) {
            if l.lead[i..].iter().map(|t| change(t.k)).sum::<i32>() == 0 {
                l.assign = l.lead.split_off(i);
            }
        }
    }
    let mut indents: Vec<i32> = Vec::new();
    for l in &mut lines {
        let Some(first) = l.lead.first() else { continue };
        if first.k == K::Newline {
            l.lead[0].spaces = 0;
            continue;
        }
        let end = l.lead.iter().position(|t| t.k == K::OHeredoc).map_or(l.lead.len(), |i| i + 1);
        let net: i32 = l.lead[..end].iter().chain(&l.assign).map(|t| change(t.k)).sum();
        if net > 0 {
            l.lead[0].spaces = 2 * indents.len();
            indents.push(net);
            continue;
        }
        let mut closed = -net;
        while closed > 0 {
            let Some(top) = indents.last_mut() else { break };
            if closed < *top {
                *top -= closed;
                break;
            }
            closed -= *top;
            indents.pop();
        }
        l.lead[0].spaces = 2 * indents.len();
    }
    for l in &mut lines {
        if let Some(a) = l.assign.first_mut() {
            a.spaces = 1;
        }
        for cell in [&mut l.lead, &mut l.assign] {
            let mut before = K::Nil;
            for i in 1..cell.len() {
                cell[i].spaces = space_after(&cell[i - 1], before, &cell[i]) as usize;
                before = cell[i - 1].k;
            }
        }
    }
    // Neighboring lines with the same kind of cell line up.
    let mut align = |cell: fn(&mut Line) -> &mut Vec<Tok>, width: fn(&Line) -> usize| {
        let mut from = 0;
        while from < lines.len() {
            let n = lines[from..].iter_mut().position(|l| cell(l).is_empty()).unwrap_or(lines.len() - from);
            let w = lines[from..from + n].iter().map(width).max().unwrap_or(0);
            for l in &mut lines[from..from + n] {
                let s = w - width(l) + 1;
                cell(l)[0].spaces = s;
            }
            from += n + 1;
        }
    };
    align(|l| &mut l.assign, |l| columns(&l.lead));
    align(|l| &mut l.comment, |l| columns(&l.lead) + columns(&l.assign));
    let mut out = String::with_capacity(src.len() + 64);
    if bom {
        out.push('\u{feff}');
    }
    for t in lines.iter().flat_map(|l| l.lead.iter().chain(&l.assign).chain(&l.comment)) {
        out.extend(std::iter::repeat_n(' ', t.spaces));
        out += &t.text;
    }
    out
}

/// The unified diff of the `diff` program, which upstream runs too.
fn diff(old: &str, new: &str, name: &str) -> Result<Vec<u8>, String> {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let file = |text: &str| -> Result<PathBuf, String> {
        let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!("tffmt-{}-{n}", std::process::id()));
        std::fs::write(&p, text).map_err(|e| e.to_string())?;
        Ok(p)
    };
    let (a, b) = (file(old)?, file(new)?);
    let got = std::process::Command::new("diff").arg(format!("--label=old/{name}")).arg(format!("--label=new/{name}")).arg("-u").args([&a, &b]).output();
    let _ = std::fs::remove_file(&a);
    let _ = std::fs::remove_file(&b);
    let out = got.map_err(|e| match e.kind() {
        std::io::ErrorKind::NotFound => format!("exec: \"diff\": executable file not found in {}", if cfg!(windows) { "%PATH%" } else { "$PATH" }),
        _ => e.to_string(),
    })?;
    let mut data = out.stdout;
    data.extend(out.stderr);
    match data.is_empty() && !out.status.success() {
        true => Err(out.status.to_string()),
        false => Ok(data),
    }
}

const EXTENSIONS: [&str; 5] = [".tf", ".tfvars", ".tftest.hcl", ".tfmock.hcl", ".tfquery.hcl"];

struct Run<'a> {
    a: &'a Args,
    s: &'a Session,
    dirty: bool,
    diags: Diags,
}

impl Run<'_> {
    fn text(&mut self, name: &str, text: &str) -> Option<String> {
        let id = hcl::add_source(name, text);
        if let Err(e) = hcl::parse_body(id) {
            self.diags.push(e.into());
            return None;
        }
        let new = format(text);
        self.dirty |= new != text;
        Some(new)
    }

    fn show_diff(&mut self, old: &str, new: &str, name: &str) {
        match diff(old, new, name) {
            Ok(d) => {
                let _ = std::io::Write::write_all(&mut std::io::stdout(), &d);
            }
            Err(e) => self.diags.push(Diag::error(format!("Failed to generate diff for {name}: {e}"), "")),
        }
    }

    fn file(&mut self, p: &Path) {
        let name = p.strip_prefix(".").unwrap_or(p).display().to_string();
        let text = match std::fs::read(p).map(String::from_utf8) {
            Ok(Ok(t)) => t,
            Ok(Err(_)) => return self.diags.push(Diag::error("Invalid character encoding", format!("The file {name} is not valid UTF-8."))),
            Err(e) => return self.diags.push(Diag::error("Failed to read file", format!("Failed to read file {name}: {e}"))),
        };
        let Some(new) = self.text(&name, &text) else { return };
        if new == text {
            return;
        }
        if self.a.on("list", true) {
            println!("{name}");
        }
        if self.a.on("write", true) && !self.a.on("check", false) {
            if let Err(e) = crate::registry::write_atomic(p, new.as_bytes()) {
                self.diags.push(Diag::error("Failed to write file", format!("Failed to write {name}: {e}")));
            }
        }
        if self.a.on("diff", false) {
            self.show_diff(&text, &new, &name.replace('\\', "/"));
        }
    }

    fn dir(&mut self, d: &Path) {
        let mut items: Vec<PathBuf> = match std::fs::read_dir(d) {
            Ok(r) => r.flatten().map(|e| e.path()).collect(),
            Err(e) => return self.diags.push(Diag::error("Failed to read directory", format!("There is no configuration directory at {}: {e}", d.display()))),
        };
        items.sort();
        for p in items {
            let n = p.file_name().unwrap_or_default().to_string_lossy().into_owned();
            if n.starts_with('.') || n.ends_with('~') || n.starts_with('#') {
                continue;
            }
            if p.is_dir() {
                if self.a.on("recursive", false) {
                    self.dir(&p);
                }
            } else if EXTENSIONS.iter().any(|e| n.ends_with(e)) {
                self.file(&p);
            }
        }
    }
}

pub fn command(s: &Session, a: &Args) -> Result<i32, Diags> {
    let mut r = Run { a, s, dirty: false, diags: Vec::new() };
    if a.pos == ["-"] {
        let mut t = String::new();
        std::io::Read::read_to_string(&mut std::io::stdin(), &mut t).map_err(|e| Diag::error("Failed to read input", e.to_string()))?;
        if let Some(new) = r.text("<stdin>", &t) {
            if a.on("diff", false) && new != t {
                r.show_diff(&t, &new, "<stdin>");
            } else if !a.on("check", false) {
                print!("{new}");
            }
        }
    } else {
        let here = [".".to_string()];
        for p in if a.pos.is_empty() { &here[..] } else { &a.pos } {
            let path = Path::new(p);
            if path.is_dir() {
                r.dir(path);
            } else if !path.exists() {
                r.diags.push(Diag::error(format!("No file or directory at {p}"), ""));
            } else if EXTENSIONS.iter().any(|e| p.ends_with(e)) {
                r.file(path);
            } else {
                r.diags.push(Diag::error("Only .tf, .tfvars, .tftest.hcl, .tfquery.hcl, and .tfmock.hcl files can be processed with terraform fmt", ""));
            }
        }
    }
    let dirty = r.dirty;
    if r.s.show(r.diags) {
        return Ok(2);
    }
    Ok(if dirty && a.on("check", false) { 3 } else { 0 })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn formats_like_the_original() {
        let src = "resource  foo \"b\"{\na=\"${var.x}\" # one\nlonger   =   [1,2 , -3]#two\n\n  x = {\n b=1-2\n}\nb {}\ny=f( a [0] ,  \"q ${ z }\")\nh = <<-E\n  keep   this\n  E\n}\nvariable \"v\" {\ntype=\"list\"\n}\n";
        let want = "resource \"foo\" \"b\" {\n  a      = var.x      # one\n  longer = [1, 2, -3] #two\n\n  x = {\n    b = 1 - 2\n  }\n  b {}\n  y = f(a[0], \"q ${z}\")\n  h = <<-E\n  keep   this\n  E\n}\nvariable \"v\" {\n  type = list(string)\n}\n";
        assert_eq!(format(src), want);
        assert_eq!(format(want), want);
        assert_eq!(format("a = [for x in [1] : !x]\r\n"), "a = [for x in [1] : !x]\r\n");
    }
}
