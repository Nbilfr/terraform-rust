//! Functions that translate between text formats: YAML, character encodings,
//! password hashes and RSA ciphertext.

use crate::{codepages, gobase64};
use crate::eval::FnErr;
use crate::num::Num;
use crate::value::{go_quote, Str, Type, Value, V};
use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine;
use std::collections::BTreeMap;
use yaml_rust2::parser::{Event, Parser, Tag};
use yaml_rust2::scanner::{Marker, TScalarStyle};

type R<T = Value> = Result<T, FnErr>;

fn bad<T>(i: usize, m: impl Into<String>) -> R<T> {
    Err(FnErr::arg(i, m))
}

// ---- YAML output ----

pub fn yaml_encode(v: &Value) -> R {
    let mut out = String::new();
    // A document that is only a plain scalar is left open-ended.
    let plain = v.is_null() || matches!(v.ty, Type::Num | Type::Bool);
    node(v, 0, true, &mut out)?;
    if !out.ends_with('\n') {
        out.push('\n');
    }
    if plain {
        out.push_str("...\n");
    }
    Ok(Value::str(out))
}

/// Characters the emitter leaves alone inside quotes and blocks.
fn printable(c: char) -> bool {
    matches!(c, '\n' | ' '..='~' | '\u{a0}'..='\u{d7ff}' | '\u{e000}'..='\u{fffd}') && c != '\u{feff}'
}

fn is_break(c: char) -> bool {
    matches!(c, '\r' | '\n' | '\u{85}' | '\u{2028}' | '\u{2029}')
}

fn quoted(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        if printable(c) && !is_break(c) && !matches!(c, '"' | '\\') {
            out.push(c);
            continue;
        }
        out.push('\\');
        match c {
            '\0' => out.push('0'),
            '\x07' => out.push('a'),
            '\x08' => out.push('b'),
            '\t' => out.push('t'),
            '\n' => out.push('n'),
            '\x0b' => out.push('v'),
            '\x0c' => out.push('f'),
            '\r' => out.push('r'),
            '\x1b' => out.push('e'),
            '"' | '\\' => out.push(c),
            '\u{85}' => out.push('N'),
            '\u{a0}' => out.push('_'),
            '\u{2028}' => out.push('L'),
            '\u{2029}' => out.push('P'),
            c => out.push_str(&match c as u32 {
                n @ 0..=0xff => format!("x{n:02X}"),
                n @ 0..=0xffff => format!("u{n:04X}"),
                n => format!("U{n:08X}"),
            }),
        }
    }
    out.push('"');
    out
}

/// Whether text can be written as a `|` block without changing its meaning.
fn block_allowed(s: &str) -> bool {
    let c: Vec<char> = s.chars().collect();
    let space_break = c.windows(2).any(|w| w[0] == ' ' && is_break(w[1]));
    !s.ends_with(' ') && !space_break && c.iter().all(|c| printable(*c))
}

fn literal(s: &str, indent: usize, out: &mut String) {
    out.push('|');
    if s.starts_with(' ') || s.chars().next().is_some_and(is_break) {
        out.push('2');
    }
    let mut tail = s.chars().rev();
    match (tail.next().is_some_and(is_break), tail.next()) {
        (false, _) => out.push('-'),
        (true, None) => out.push('+'),
        (true, Some(c)) if is_break(c) => out.push('+'),
        _ => {}
    }
    out.push('\n');
    for l in s.split_inclusive('\n') {
        if l != "\n" {
            out.push_str(&" ".repeat(indent));
        }
        out.push_str(l);
    }
    if !s.ends_with('\n') {
        out.push('\n');
    }
}

/// Writes one value with the cursor just after its parent's indicator.
/// `indent` is the column that the children of this value start at.
fn node(v: &Value, indent: usize, root: bool, out: &mut String) -> R<()> {
    let pad = " ".repeat(indent);
    match &v.v {
        _ if !v.is_known() => return Err(FnErr::new("cannot serialize unknown value as YAML")),
        V::Null => out.push_str("null"),
        V::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        V::Num(n) => out.push_str(&n.to_string()),
        V::Str(s) if s.contains('\n') && block_allowed(s) => literal(s, if root { 2 } else { indent }, out),
        V::Str(s) => out.push_str(&quoted(s)),
        _ if v.entries().is_some() => {
            let m = v.entries().into_iter().flatten();
            let mut any = false;
            for (k, x) in m {
                if any {
                    out.push_str(&pad);
                }
                any = true;
                let key = quoted(k);
                // Longer keys do not qualify as "simple" and need a marker.
                let simple = k.len() <= 128 && !k.contains(is_break);
                if !simple {
                    out.push_str("? ");
                }
                if !simple && k.contains('\n') && block_allowed(k) {
                    literal(k, indent + 2, out);
                } else {
                    out.push_str(&key);
                    if !simple {
                        out.push('\n');
                    }
                }
                if !simple {
                    out.push_str(&pad);
                }
                out.push(':');
                let nested = !x.is_null() && match (x.entries(), x.seq()) {
                    (Some(m), _) => !m.is_empty(),
                    (None, l) => !l.is_empty(),
                };
                match (nested, x.entries().is_some(), simple) {
                    (false, ..) => {
                        out.push(' ');
                        node(x, indent + 2, false, out)?;
                    }
                    (true, _, false) => {
                        out.push(' ');
                        node(x, indent + 2, false, out)?;
                    }
                    (true, true, true) => {
                        out.push_str(&format!("\n{pad}  "));
                        node(x, indent + 2, false, out)?;
                    }
                    // Lists directly under a key are not indented further.
                    (true, false, true) => {
                        out.push_str(&format!("\n{pad}"));
                        node(x, indent, false, out)?;
                    }
                }
                if !out.ends_with('\n') {
                    out.push('\n');
                }
            }
            if !any {
                out.push_str("{}");
            }
        }
        _ => {
            for (i, x) in v.seq().iter().enumerate() {
                if i > 0 {
                    out.push_str(&pad);
                }
                out.push_str("- ");
                node(x, indent + 2, false, out)?;
                if !out.ends_with('\n') {
                    out.push('\n');
                }
            }
            if v.seq().is_empty() {
                out.push_str("[]");
            }
        }
    }
    Ok(())
}

// ---- YAML input ----

struct Yaml<'a> {
    p: Parser<std::str::Chars<'a>>,
    anchors: BTreeMap<usize, Option<Value>>,
    /// Values produced so far, to stop alias expansion from exploding.
    size: usize,
}

const LONG: &str = "tag:yaml.org,2002:";

fn at<T>(m: Marker, msg: impl std::fmt::Display) -> R<T> {
    Err(FnErr::new(format!("on line {}, column {}: {msg}", m.line(), m.col() + 1)))
}

pub fn yaml_decode(src: &str) -> R {
    let mut y = Yaml { p: Parser::new_from_str(src), anchors: BTreeMap::new(), size: 0 };
    y.next()?;
    match y.next()? {
        (Event::DocumentStart, _) => {}
        // Nothing but blanks and comments.
        (Event::StreamEnd, _) => return Ok(Value::null(Type::Dyn)),
        (_, m) => return at(m, "missing start of document"),
    }
    let (e, m) = y.next()?;
    let v = y.value(e, m, 0)?;
    y.next()?;
    match y.next()? {
        (Event::StreamEnd, _) => Ok(v),
        (Event::DocumentStart, m) => at(m, "only a single document is allowed"),
        (_, m) => at(m, "unexpected extra content after value"),
    }
}

fn weight(v: &Value) -> usize {
    1 + v.seq().iter().map(weight).sum::<usize>() + v.entries().map_or(0, |m| m.values().map(weight).sum())
}

impl Yaml<'_> {
    fn next(&mut self) -> R<(Event, Marker)> {
        // Errors are placed and worded as libyaml does: without the context,
        // and counting lines from zero except where scanning failed.
        self.p.next_token().or_else(|e| {
            let (m, info) = (*e.marker(), e.info());
            let parsing = info.strip_prefix("while parsing ").and_then(|t| t.split_once(", "));
            match parsing {
                Some((_, problem)) => Err(FnErr::new(format!("on line {}, column {}: {problem}", m.line().saturating_sub(1).max(1), m.col() + 1))),
                None => Err(FnErr::new(format!("on line {}, column 1: {info}", m.line()))),
            }
        })
    }

    fn value(&mut self, e: Event, m: Marker, depth: usize) -> R {
        if depth > 1000 {
            return at(m, "nesting is too deep");
        }
        self.size += 1;
        let (v, anchor) = match e {
            Event::Scalar(s, style, anchor, tag) => {
                let v = match scalar(&s, style, tag.as_ref()).or_else(|e| at(m, e))? {
                    Some(v) => v,
                    None => Value::str("<<"),
                };
                (v, anchor)
            }
            Event::Alias(id) => match self.anchors.get(&id) {
                Some(Some(v)) => {
                    let v = v.clone();
                    self.size += weight(&v);
                    if self.size > 5_000_000 {
                        return at(m, "aliases expand to too many values");
                    }
                    return Ok(v);
                }
                _ => return at(m, "cannot refer to an anchor from inside its own definition"),
            },
            Event::SequenceStart(anchor, tag) => {
                if let Some(t) = tag.as_ref().map(tag_name).filter(|t| t != "!!seq") {
                    return at(m, format!("can't interpret sequence as {t}"));
                }
                self.anchors.insert(anchor, None);
                let mut out = Vec::new();
                loop {
                    match self.next()? {
                        (Event::SequenceEnd, _) => break,
                        (e, m) => out.push(self.value(e, m, depth + 1)?),
                    }
                }
                (Value::tuple(out), anchor)
            }
            Event::MappingStart(anchor, tag) => {
                if let Some(t) = tag.as_ref().map(tag_name).filter(|t| t != "!!map") {
                    return at(m, format!("can't interpret mapping as {t}"));
                }
                self.anchors.insert(anchor, None);
                (self.mapping(depth)?, anchor)
            }
            _ => return at(m, "unexpected end of document"),
        };
        if anchor > 0 {
            self.anchors.insert(anchor, Some(v.clone()));
        }
        Ok(v)
    }

    fn mapping(&mut self, depth: usize) -> R {
        let mut out: BTreeMap<Str, Value> = BTreeMap::new();
        loop {
            let (e, m) = self.next()?;
            let (s, style, anchor, tag) = match e {
                Event::MappingEnd => return Ok(Value::object(out)),
                Event::Scalar(s, style, anchor, tag) => (s, style, anchor, tag),
                _ => return at(m, "only strings are allowed as mapping keys"),
            };
            let key = scalar(&s, style, tag.as_ref()).or_else(|e| at(m, e))?;
            let (e, vm) = self.next()?;
            let Some(key) = key else {
                let v = self.value(e, vm, depth + 1)?;
                // A list of mappings is also a valid thing to merge.
                let Some(from) = v.entries().filter(|_| !v.is_null()) else {
                    return at(m, format!("cannot merge {} into mapping", v.ty.friendly()));
                };
                out.extend(from.iter().map(|(k, v)| (k.clone(), v.clone())));
                continue;
            };
            if key.is_null() {
                return at(m, "mapping key cannot be null");
            }
            let key = key.convert(&Type::Str).map_err(FnErr::new)?;
            if anchor > 0 {
                self.anchors.insert(anchor, Some(key.clone()));
            }
            let v = self.value(e, vm, depth + 1)?;
            out.insert(key.as_str().unwrap_or("").into(), v);
        }
    }
}

fn tag_name(t: &Tag) -> String {
    match &*t.handle {
        LONG | "!!" => format!("!!{}", t.suffix),
        h => format!("{h}{}", t.suffix).replace(LONG, "!!"),
    }
}

fn integer(s: &str) -> Option<Value> {
    let (neg, d) = match s.as_bytes().first()? {
        b'-' => (true, &s[1..]),
        b'+' => (false, &s[1..]),
        _ => (false, s),
    };
    let radix = |p: &str, r: u32| s.strip_prefix(p).filter(|d| !d.is_empty() && d.chars().all(|c| c.is_digit(r))).and_then(|d| i64::from_str_radix(d, r).ok());
    if let Some(n) = radix("0o", 8).or(radix("0x", 16)) {
        return Some(Value::int(n));
    }
    if d.is_empty() || !d.bytes().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let n = Num::parse(d)?;
    Some(Value::num(if neg { n.neg() } else { n }))
}

fn float(s: &str) -> Option<Value> {
    let d = s.strip_prefix(['-', '+']).unwrap_or(s);
    let (mantissa, exp) = d.split_once(['e', 'E']).map_or((d, None), |(m, e)| (m, Some(e)));
    let digits = |x: &str| x.bytes().all(|c| c.is_ascii_digit());
    let (whole, frac) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    if !digits(whole) || !digits(frac) || (whole.is_empty() && frac.is_empty()) {
        return None;
    }
    if exp.is_some_and(|e| { let e = e.strip_prefix(['-', '+']).unwrap_or(e); e.is_empty() || !digits(e) }) {
        return None;
    }
    let text = format!("{}.{}{}", if whole.is_empty() { "0" } else { whole }, if frac.is_empty() { "0" } else { frac }, exp.map_or(String::new(), |e| format!("e{}", e.trim_start_matches('+'))));
    let n = Num::parse(&text)?;
    Some(Value::num(if s.starts_with('-') { n.neg() } else { n }))
}

/// Dates become RFC 3339 text, because the language has no type for them.
fn timestamp(s: &str) -> Option<String> {
    let (y, rest) = s.split_once('-')?;
    let (mo, rest) = rest.split_once('-')?;
    let cut = rest.find(['T', 't', ' ']).unwrap_or(rest.len());
    let (d, clock) = rest.split_at(cut);
    let two = |x: &str| (matches!(x.len(), 1 | 2) && x.bytes().all(|c| c.is_ascii_digit())).then(|| format!("{x:0>2}"));
    if y.len() != 4 || !y.bytes().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let date = format!("{y}-{}-{}", two(mo)?, two(d)?);
    let full = if clock.is_empty() {
        format!("{date}T00:00:00Z")
    } else {
        let zoned = !clock.starts_with(' ');
        let clock = &clock[1..];
        let z = if zoned { clock.find(['Z', '+', '-'])? } else { clock.len() };
        let mut hms = clock[..z].split(':');
        let (h, mi, se) = (hms.next()?, hms.next()?, hms.next()?);
        let (se, frac) = se.split_once('.').map_or((se, String::new()), |(a, b)| (a, format!(".{b}")));
        if hms.next().is_some() {
            return None;
        }
        format!("{date}T{}:{}:{}{frac}{}", two(h)?, two(mi)?, two(se)?, if zoned { &clock[z..] } else { "Z" })
    };
    let t = crate::funcs::parse_time(&full).ok()?;
    Some(crate::funcs::show_time(t.unix, t.offset))
}

/// Resolves a scalar; `None` is the `<<` merge key.
fn scalar(s: &str, style: TScalarStyle, tag: Option<&Tag>) -> Result<Option<Value>, String> {
    let tag = tag.map(tag_name).unwrap_or_default();
    let fail = || Err(format!("cannot parse {} as {tag}", go_quote(s)));
    let boolean = match s {
        "y" | "Y" | "yes" | "Yes" | "YES" | "true" | "True" | "TRUE" | "on" | "On" | "ON" => Some(true),
        "n" | "N" | "no" | "No" | "NO" | "false" | "False" | "FALSE" | "off" | "Off" | "OFF" => Some(false),
        _ => None,
    };
    let number = || {
        let plain = s.replace('_', "");
        integer(&plain).or_else(|| float(&plain))
    };
    Ok(Some(match &*tag {
        "!!str" => Value::str(s),
        "!!binary" => match B64.decode(s) {
            Ok(_) => Value::str(s),
            Err(_) => return Err(format!("cannot parse {} as !!binary: not valid base64", go_quote(s))),
        },
        "" | "!" | "!!bool" | "!!int" | "!!float" | "!!null" | "!!timestamp" => {
            if style != TScalarStyle::Plain || tag == "!" {
                return Ok(Some(Value::str(s)));
            }
            match s {
                "" | "~" | "null" | "Null" | "NULL" => return Ok(Some(Value::null(Type::Dyn))),
                "<<" if tag.is_empty() => return Ok(None),
                ".nan" | ".NaN" | ".NAN" => return Err("floating point NaN is not supported".into()),
                ".inf" | ".Inf" | ".INF" | "+.inf" | "+.Inf" | "+.INF" => return Ok(Some(Value::num(crate::num::Num::Inf(false)))),
                "-.inf" | "-.Inf" | "-.INF" => return Ok(Some(Value::num(crate::num::Num::Inf(true)))),
                _ => {}
            }
            if let (Some(b), "" | "!!bool") = (boolean, &*tag) {
                return Ok(Some(Value::bool(b)));
            }
            if matches!(&*tag, "" | "!!timestamp") {
                if let Some(t) = timestamp(s) {
                    return Ok(Some(Value::str(t)));
                }
            }
            match &*tag {
                "" => integer(s).or_else(|| float(s)).unwrap_or_else(|| Value::str(s)),
                "!!int" | "!!float" => match number() {
                    Some(n) => n,
                    None => return fail(),
                },
                "!!null" => Value::null(Type::Dyn),
                _ => return fail(),
            }
        }
        _ => return Err(format!("unsupported tag {}", go_quote(&tag))),
    }))
}

// ---- Character encodings ----

enum Charset {
    Utf8,
    /// Byte order, and whether a byte order mark is used.
    Utf16 { big: bool, mark: bool },
    Ascii,
    /// One byte per character, looked up in a table.
    Page(&'static [u16; 256]),
    /// GB 2312 in seven bits, switched with `~{` and `~}`.
    Hz,
    Multi(&'static encoding_rs::Encoding),
}

/// The encoding an IANA name stands for, and what messages call it.
fn charset(name: &str) -> R<(Charset, &'static str)> {
    let low = name.to_ascii_lowercase();
    let unknown = || bad(1, format!("{} is not a supported IANA encoding name or alias in this Terraform version", go_quote(name)));
    let Ok(at) = codepages::NAMES.binary_search_by(|(n, _)| (*n).cmp(&low)) else { return unknown() };
    let shown = codepages::NAMES[at].1;
    let c = match shown {
        "UTF-8" => Charset::Utf8,
        "UTF-16" => Charset::Utf16 { big: true, mark: true },
        "UTF-16BE" => Charset::Utf16 { big: true, mark: false },
        "UTF-16LE" => Charset::Utf16 { big: false, mark: false },
        "US-ASCII" => Charset::Ascii,
        "HZ-GB-2312" => Charset::Hz,
        _ => match codepages::PAGES.iter().find(|(n, _)| *n == shown) {
            Some((_, table)) => Charset::Page(table),
            None => {
                let label = match shown {
                    "Extended_UNIX_Code_Packed_Format_for_Japanese" => "EUC-JP",
                    other => other,
                };
                match encoding_rs::Encoding::for_label(label.as_bytes()) {
                    Some(e) => Charset::Multi(e),
                    None => return unknown(),
                }
            }
        },
    };
    Ok((c, shown))
}

fn hz_encode(s: &str) -> Option<Vec<u8>> {
    let (mut out, mut wide) = (Vec::new(), false);
    for c in s.chars() {
        if c.is_ascii() {
            if std::mem::take(&mut wide) {
                out.extend_from_slice(b"~}");
            }
            out.push(c as u8);
            if c == '~' {
                out.push(b'~');
            }
            continue;
        }
        let mut utf8 = [0; 4];
        let (bytes, _, lost) = encoding_rs::GBK.encode(c.encode_utf8(&mut utf8));
        // Only the two-byte area that GB 2312 covers can be written.
        let [high @ 0xa1..=0xf7, low @ 0xa1..=0xfe] = *bytes else { return None };
        if lost {
            return None;
        }
        if !std::mem::replace(&mut wide, true) {
            out.extend_from_slice(b"~{");
        }
        out.extend_from_slice(&[high & 0x7f, low & 0x7f]);
    }
    if wide {
        out.extend_from_slice(b"~}");
    }
    Some(out)
}

fn hz_decode(b: &[u8]) -> Option<String> {
    let (mut out, mut wide, mut i) = (String::new(), false, 0);
    while i < b.len() {
        match (b[i], b.get(i + 1).copied()) {
            (b'~', Some(b'{')) if !wide => wide = true,
            (b'~', Some(b'}')) if wide => wide = false,
            (b'~', Some(b'~')) if !wide => out.push('~'),
            (b'~', Some(b'\n')) if !wide => {}
            (c, _) if !wide && c < 0x80 && c != b'~' => {
                out.push(c as char);
                i += 1;
                continue;
            }
            (high @ 0x21..=0x77, Some(low @ 0x21..=0x7e)) if wide => {
                let pair = [high | 0x80, low | 0x80];
                let (text, lost) = encoding_rs::GBK.decode_without_bom_handling(&pair);
                if lost {
                    return None;
                }
                out.push_str(&text);
            }
            _ => return None,
        }
        i += 2;
    }
    Some(out)
}

pub fn encode_text(s: &str, name: &str) -> R {
    let (c, shown) = charset(name)?;
    let lost = || bad(0, format!("the given string contains characters that cannot be represented in {shown}"));
    let bytes = match c {
        Charset::Utf8 => s.as_bytes().to_vec(),
        Charset::Utf16 { big, mark } => {
            let units = mark.then_some(0xfeff).into_iter().chain(s.encode_utf16());
            units.flat_map(|u| if big { u.to_be_bytes() } else { u.to_le_bytes() }).collect()
        }
        Charset::Ascii => match s.is_ascii() {
            true => s.as_bytes().to_vec(),
            false => return lost(),
        },
        Charset::Page(table) => {
            let byte = |c: char| table.iter().position(|v| *v != 0xffff && u32::from(*v) == c as u32).map(|b| b as u8);
            match s.chars().map(byte).collect::<Option<Vec<u8>>>() {
                Some(b) => b,
                None => return lost(),
            }
        }
        Charset::Hz => match hz_encode(s) {
            Some(b) => b,
            None => return lost(),
        },
        Charset::Multi(e) => match e.encode(s) {
            (b, _, false) => b.into_owned(),
            _ => return lost(),
        },
    };
    Ok(Value::str(B64.encode(bytes)))
}

pub fn decode_text(s: &str, name: &str) -> R {
    let (c, shown) = charset(name)?;
    let b = gobase64::decode(s).or_else(|at| bad(0, format!("the given value has an invalid base64 symbol at offset {at}")))?;
    let text = match c {
        Charset::Utf8 => String::from_utf8(b).ok(),
        Charset::Utf16 { mut big, mark } => {
            let mut body = &b[..];
            if mark {
                match body {
                    [0xfe, 0xff, rest @ ..] => body = rest,
                    [0xff, 0xfe, rest @ ..] => (big, body) = (false, rest),
                    _ => {}
                }
            }
            let units: Vec<u16> = body.chunks_exact(2).map(|p| if big { u16::from_be_bytes([p[0], p[1]]) } else { u16::from_le_bytes([p[0], p[1]]) }).collect();
            if body.len() % 2 == 0 { String::from_utf16(&units).ok() } else { None }
        }
        Charset::Ascii => b.is_ascii().then(|| b.iter().map(|x| *x as char).collect()),
        Charset::Page(table) => b.iter().map(|x| Some(table[usize::from(*x)]).filter(|v| *v != 0xffff).and_then(|v| char::from_u32(v.into()))).collect(),
        Charset::Hz => hz_decode(&b),
        Charset::Multi(e) => match e.decode_without_bom_handling(&b) {
            (t, false) => Some(t.into_owned()),
            _ => None,
        },
    };
    // UTF-8 may legitimately hold the replacement character.
    match text {
        Some(t) if shown == "UTF-8" || !t.contains('\u{fffd}') => Ok(Value::str(t)),
        _ => bad(0, format!("the given string contains symbols that are not defined for {shown}")),
    }
}

// ---- Compression and secrets ----

pub fn gzip(s: &str) -> R {
    Ok(Value::str(B64.encode(crate::godeflate::gzip(s.as_bytes()))))
}

pub fn bcrypt(s: &str, cost: i64) -> R {
    let fail = |m: String| FnErr::new(format!("error occured generating password {m}"));
    if s.len() > 72 {
        return Err(fail("bcrypt: password length exceeds 72 bytes".into()));
    }
    if cost > 31 {
        return Err(fail(format!("crypto/bcrypt: cost {cost} is outside allowed inclusive range 4..31")));
    }
    let cost = if cost < 4 { 10 } else { cost as u32 };
    let h = bcrypt::hash_with_result(s, cost).map_err(|e| fail(e.to_string()))?;
    Ok(Value::str(h.format_for_version(bcrypt::Version::TwoA)))
}

pub fn rsa_decrypt(text: &str, key: &str) -> R {
    use rsa::pkcs1::DecodeRsaPrivateKey;
    use rsa::pkcs8::DecodePrivateKey;
    let Ok(data) = gobase64::decode(text) else {
        return bad(0, format!("failed to decode input {}: cipher text must be base64-encoded", go_quote(text)));
    };
    let key = key.trim();
    let parsed = if key.contains("BEGIN OPENSSH PRIVATE KEY") {
        ssh_key::PrivateKey::from_openssh(key).map_err(|e| e.to_string()).and_then(|k| match k.key_data() {
            ssh_key::private::KeypairData::Rsa(r) => rsa::RsaPrivateKey::try_from(r).map_err(|e| e.to_string()),
            _ => Err("not an RSA key".into()),
        })
    } else {
        rsa::RsaPrivateKey::from_pkcs1_pem(key).map_err(|e| e.to_string()).or_else(|e| rsa::RsaPrivateKey::from_pkcs8_pem(key).map_err(|_| e))
    };
    // Keys of kinds Go's SSH package does not know are turned away by type.
    let kind = key.split_once("-----BEGIN ").and_then(|(_, r)| r.split_once("-----")).map(|(k, _)| k);
    if let Some(kind) = kind.filter(|k| !matches!(*k, "RSA PRIVATE KEY" | "PRIVATE KEY" | "EC PRIVATE KEY" | "DSA PRIVATE KEY" | "OPENSSH PRIVATE KEY" | "ENCRYPTED PRIVATE KEY")) {
        return bad(1, format!("invalid private key: ssh: unsupported key type {}", go_quote(kind)));
    }
    let k = parsed.or_else(|e| {
        if e.contains("message is incomplete") {
            return bad(1, "invalid ASN1 data in the given private key: truncated tag or length");
        }
        let why = if key.contains("-----BEGIN") { e } else { "ssh: no key found".to_string() };
        bad(1, format!("invalid private key: {why}"))
    })?;
    let out = k.decrypt(rsa::Pkcs1v15Encrypt, &data).map_err(|e| FnErr::new(format!("failed to decrypt: {e}")))?;
    String::from_utf8(out).map(Value::str).map_err(|_| FnErr::new("failed to decrypt: the result is not valid UTF-8"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dec(s: &str) -> String {
        yaml_decode(s).unwrap_or_else(|e| panic!("{s}: {}", e.msg)).to_plain_json().compact()
    }

    #[test]
    fn yaml_scalars_resolve_like_cty() {
        for (src, want) in [
            ("a: yes", r#"{"a":true}"#), ("a: 'yes'", r#"{"a":"yes"}"#), ("[1, 0x1f, 1.5, 1e3, ~]", "[1,31,1.5,1000,null]"),
            ("a: 2001-12-14", r#"{"a":"2001-12-14T00:00:00Z"}"#), ("1: x", r#"{"1":"x"}"#),
            ("x: &a {b: 1}\nz:\n  <<: *a\n  c: 2", r#"{"x":{"b":1},"z":{"b":1,"c":2}}"#), ("y: 1", r#"{"true":1}"#),
            ("a: |\n  x\n  y\n", r#"{"a":"x\ny\n"}"#), ("v: 1.2.3", r#"{"v":"1.2.3"}"#), ("", "null"), ("a: !!str 5", r#"{"a":"5"}"#),
        ] {
            assert_eq!(dec(src), want, "{src}");
        }
        for src in ["a: b: c", "- 1\n---\n- 2", "a: .nan", "{[1]: 2}", "a: &x [*x]", "!foo 1"] {
            assert!(yaml_decode(src).is_err(), "{src}");
        }
    }

    #[test]
    fn yaml_output_round_trips() {
        let j = r#"{"a":[1,[2,{"b":null,"c":"x\ny\n"}]],"d":{},"e":[],"f":{"g":[{"h":"t\"q","i":true}]},"k":" lead\ntrail "}"#;
        let v = Value::from_plain_json(&crate::json::Json::parse(j).unwrap());
        let t = yaml_encode(&v).unwrap();
        assert_eq!(dec(t.as_str().unwrap()), j);
        assert!(t.as_str().unwrap().starts_with("\"a\":\n- 1\n- - 2\n  - \"b\": null\n    \"c\": |\n      x\n      y\n"), "{}", t.as_str().unwrap());
    }

    #[test]
    fn encodings() {
        assert_eq!(encode_text("Hi", "UTF-16LE").unwrap().as_str(), Some("SABpAA=="));
        assert_eq!(decode_text("SABpAA==", "UTF-16LE").unwrap().as_str(), Some("Hi"));
        assert!(encode_text("€", "ISO-8859-1").is_err());
        assert_eq!(encode_text("€", "windows-1252").unwrap().as_str(), Some("gA=="));
        assert!(encode_text("a", "nope").is_err());
    }
}
