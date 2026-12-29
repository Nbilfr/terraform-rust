//! Built-in functions.
//!
//! Each function declares a compact signature such as `"sL>s"`: parameter types,
//! `*` before a variadic parameter, then the result type after `>`.
//! `s` string, `n` number, `b` bool, `a` any, `L` list(string), `l` list(any),
//! `S` set(any), `M` map(any). A `?` suffix permits null and `~` permits unknown.
//! Conversion, null checks, unknown propagation and marks are handled centrally.

use crate::eval::{index, iterate, FnErr};
use crate::goregex;
use crate::hcl::Range;
use crate::json::Json;
use crate::num::Num;
use crate::value::{go_quote, unify, Marks, Str, Type, Value, EPHEMERAL, SENSITIVE, V};
use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine;
use num_bigint::BigInt;
use sha2::Digest;
use std::collections::BTreeMap;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use std::path::{Path, PathBuf};
use unicode_segmentation::UnicodeSegmentation;

pub struct Env {
    /// Directory that relative file paths are resolved against.
    pub base_dir: PathBuf,
    /// Fixed result of `plantimestamp()`, in Unix seconds.
    pub plan_time: i64,
    /// During planning, impure functions return unknown.
    pub pure_only: bool,
}

type R = Result<Value, FnErr>;
type F = fn(&[Value], &Env) -> R;

fn fail<T>(m: impl Into<String>) -> Result<T, FnErr> {
    Err(FnErr::new(m))
}

fn bad<T>(i: usize, m: impl Into<String>) -> Result<T, FnErr> {
    Err(FnErr::arg(i, m))
}

fn s(v: &Value) -> &str {
    v.as_str().unwrap_or("")
}

fn n(v: &Value) -> Num {
    v.as_num().cloned().unwrap_or(Num::Int(0))
}

fn int(a: &[Value], i: usize) -> Result<i64, FnErr> {
    match n(&a[i]).to_i64() {
        Some(x) => Ok(x),
        None => bad(i, "a whole number is required"),
    }
}

fn ok_str(v: impl AsRef<str>) -> R {
    Ok(Value::str(v))
}

fn strings(vals: impl IntoIterator<Item = String>) -> Value {
    Value::list(Type::Str, vals.into_iter().map(Value::str).collect())
}

fn elem_ty(v: &Value) -> Type {
    v.ty.elem().cloned().unwrap_or(Type::Dyn)
}

fn hex(b: impl AsRef<[u8]>) -> String {
    b.as_ref().iter().map(|x| format!("{x:02x}")).collect()
}

fn is_seq(v: &Value) -> bool {
    matches!(v.ty, Type::List(_) | Type::Set(_) | Type::Tuple(_))
}

static TABLE: &[(&str, &str, F)] = &[
    ("abs", "n>n", |a, _| Ok(Value::num(if n(&a[0]).signum() < 0 { n(&a[0]).neg() } else { n(&a[0]) }))),
    ("abspath", "s>s", |a, _| {
        let p = std::path::absolute(s(&a[0])).map_err(|e| FnErr::new(e.to_string()))?;
        ok_str(p.to_string_lossy().replace('\\', "/"))
    }),
    ("alltrue", "l>b", |a, _| all_any(&a[0], false)),
    ("anytrue", "l>b", |a, _| all_any(&a[0], true)),
    ("basename", "s>s", |a, _| ok_str(basename(s(&a[0])))),
    ("base64decode", "s>s", |a, _| {
        let Ok(b) = B64.decode(s(&a[0])) else {
            return fail(format!("failed to decode base64 data {}", go_quote(s(&a[0]))));
        };
        match String::from_utf8(b) {
            Ok(t) => ok_str(t),
            Err(_) => fail("the result of decoding the provided string is not valid UTF-8"),
        }
    }),
    ("base64encode", "s>s", |a, _| ok_str(B64.encode(s(&a[0])))),
    ("base64sha256", "s>s", |a, _| ok_str(B64.encode(sha2::Sha256::digest(s(&a[0]))))),
    ("base64sha512", "s>s", |a, _| ok_str(B64.encode(sha2::Sha512::digest(s(&a[0]))))),
    ("base64gzip", "s>s", |a, _| crate::textfn::gzip(s(&a[0]))),
    ("bcrypt", "s*n>s", |a, _| match a {
        [_] => crate::textfn::bcrypt(s(&a[0]), 10),
        [_, _] => crate::textfn::bcrypt(s(&a[0]), int(a, 1)?),
        _ => fail("bcrypt() takes no more than two arguments"),
    }),
    ("rsadecrypt", "ss>s", |a, _| crate::textfn::rsa_decrypt(s(&a[0]), s(&a[1]))),
    ("textdecodebase64", "ss>s", |a, _| crate::textfn::decode_text(s(&a[0]), s(&a[1]))),
    ("textencodebase64", "ss>s", |a, _| crate::textfn::encode_text(s(&a[0]), s(&a[1]))),
    ("yamldecode", "s>a", |a, _| crate::textfn::yaml_decode(s(&a[0]))),
    ("yamlencode", "a?~>s", |a, _| if a[0].wholly_known() { crate::textfn::yaml_encode(&a[0]) } else { Ok(Value::unknown(Type::Str)) }),
    ("ceil", "n>n", |a, _| Ok(Value::num(n(&a[0]).ceil()))),
    ("chomp", "s>s", |a, _| ok_str(s(&a[0]).trim_end_matches(['\r', '\n']))),
    ("chunklist", "ln>a", |a, _| {
        let size = int(a, 1)?;
        if size < 0 {
            return fail("the size argument must be positive");
        }
        let vals = a[0].seq();
        let chunks = if size == 0 { vec![vals] } else { vals.chunks(size as usize).collect() };
        let ety = a[0].ty.clone();
        Ok(Value::list(ety, chunks.into_iter().map(|c| Value::list(elem_ty(&a[0]), c.to_vec())).collect()))
    }),
    ("cidrhost", "sn>s", |a, _| {
        let (ip, len, bits) = cidr(s(&a[0])).map_err(|e| FnErr::new(e.msg))?;
        let host = n(&a[1]).to_bigint().ok_or(FnErr::arg(1, "a whole number is required"))?;
        let size = BigInt::from(1) << (bits - len);
        let zero = BigInt::from(0);
        if host >= size || host < -&size {
            return fail(format!("prefix of {len} does not accommodate a host numbered {host}"));
        }
        let off = if host < zero { &size + &host } else { host };
        ok_str(show_ip(ip + u128::try_from(off).unwrap_or(0), bits))
    }),
    ("cidrnetmask", "s>s", |a, _| {
        let (ip, len, bits) = cidr(s(&a[0])).map_err(|e| FnErr::new(e.msg))?;
        if bits != 32 {
            return fail(format!("IPv6 addresses cannot have a netmask: {}/{len}", show_ip(ip, bits)));
        }
        ok_str(show_ip(mask(len, 32), 32))
    }),
    ("cidrsubnet", "snn>s", |a, _| {
        let (ip, len, bits) = cidr(s(&a[0])).map_err(|e| FnErr::new(e.msg))?;
        let new = int(a, 1)?;
        let num = n(&a[2]).to_bigint().ok_or(FnErr::arg(2, "a whole number is required"))?;
        subnet(ip, len, bits, new, &num).map(Value::str)
    }),
    ("cidrsubnets", "s*n>a", |a, _| cidr_subnets(a)),
    ("coalesce", "*a?~>a", |a, _| {
        let ty = unify(&a.iter().map(|v| v.ty.clone()).collect::<Vec<_>>()).filter(|_| !a.is_empty());
        let ty = ty.ok_or(FnErr::new("all arguments must have the same type"))?;
        for v in a {
            if !v.is_known() {
                return Ok(Value::unknown(ty));
            }
            if v.is_null() || (ty == Type::Str && v.as_str() == Some("")) {
                continue;
            }
            return v.convert(&ty).map_err(FnErr::new);
        }
        fail("no non-null, non-empty-string arguments")
    }),
    ("coalescelist", "*a>a", |a, _| {
        for (i, v) in a.iter().enumerate() {
            if !is_seq(v) {
                return bad(i, "coalescelist arguments must be lists or tuples");
            }
            if !v.seq().is_empty() {
                return Ok(v.clone());
            }
        }
        fail("no non-null arguments")
    }),
    ("compact", "l>a", |a, _| {
        if !a[0].wholly_known() {
            return Ok(Value::unknown(Type::list(Type::Str)));
        }
        let l = a[0].convert(&Type::list(Type::Str)).map_err(|e| FnErr::arg(0, e))?;
        let keep = l.seq().iter().filter(|v| !v.is_null() && v.as_str() != Some(""));
        Ok(Value::list(Type::Str, keep.cloned().collect()))
    }),
    ("concat", "*a>a", |a, _| {
        if a.is_empty() {
            return fail("at least one argument is required");
        }
        if let Some(i) = a.iter().position(|v| !matches!(v.ty, Type::List(_) | Type::Tuple(_))) {
            return bad(i, "all arguments must be lists or tuples; got ".to_string() + &a[i].ty.friendly());
        }
        let vals: Vec<Value> = a.iter().flat_map(|v| v.seq().iter().cloned()).collect();
        if a.iter().all(|v| matches!(v.ty, Type::List(_))) {
            let ety = unify(&a.iter().map(elem_ty).collect::<Vec<_>>());
            if let Some(ety) = ety {
                let vals = vals.iter().map(|v| v.convert(&ety)).collect::<Result<_, _>>().map_err(FnErr::new)?;
                return Ok(Value::list(ety, vals));
            }
        }
        Ok(Value::tuple(vals))
    }),
    ("contains", "aa?>b", |a, _| {
        if !is_seq(&a[0]) {
            return fail("argument must be list, tuple, or set");
        }
        let mut undecided = false;
        for v in a[0].seq() {
            match v.equals(&a[1]) {
                Some(true) => return Ok(Value::bool(true)),
                None => undecided = true,
                _ => {}
            }
        }
        Ok(if undecided { Value::unknown(Type::Bool) } else { Value::bool(false) })
    }),
    ("csvdecode", "s>a", |a, _| csv_decode(s(&a[0]))),
    ("dirname", "s>s", |a, _| ok_str(dirname(s(&a[0])))),
    ("distinct", "l>a", |a, _| {
        let mut out: Vec<Value> = Vec::new();
        for v in a[0].seq() {
            if !v.wholly_known() {
                return Ok(Value::unknown(a[0].ty.clone()));
            }
            if !out.iter().any(|o| o.raw_eq(v)) {
                out.push(v.clone());
            }
        }
        Ok(Value::list(elem_ty(&a[0]), out))
    }),
    ("element", "an>a", |a, _| {
        if !matches!(a[0].ty, Type::List(_) | Type::Tuple(_)) {
            return bad(0, format!("cannot read elements from {}", a[0].ty.friendly()));
        }
        let l = a[0].seq();
        let i = n(&a[1]).to_i64().ok_or_else(|| FnErr::new("invalid index: value must be a whole number, between -9223372036854775808 and 9223372036854775807"))?;
        if l.is_empty() {
            return fail("cannot use element function with an empty list");
        }
        Ok(l[i.rem_euclid(l.len() as i64) as usize].clone())
    }),
    ("endswith", "ss>b", |a, _| Ok(Value::bool(s(&a[0]).ends_with(s(&a[1]))))),
    ("flatten", "a>a", |a, _| {
        if !is_seq(&a[0]) {
            return fail("can only flatten lists, sets and tuples");
        }
        let mut out = Vec::new();
        if !flatten(&a[0], &mut out) {
            return Ok(Value::unknown(Type::Dyn));
        }
        Ok(Value::tuple(out))
    }),
    ("floor", "n>n", |a, _| Ok(Value::num(n(&a[0]).floor()))),
    ("format", "s*a?~>s", |a, _| {
        if a[1..].iter().any(|v| !v.wholly_known()) {
            let fixed = s(&a[0]).split_once('%').map_or("", |p| p.0);
            return Ok(Value::unknown(Type::Str).refine(|r| drop(r.prefix(fixed))));
        }
        format(s(&a[0]), &a[1..]).map(Value::str).map_err(|e| FnErr::new(e.msg))
    }),
    ("formatdate", "ss>s", |a, _| {
        let t = parse_time(s(&a[1])).map_err(|e| FnErr::arg(1, e))?;
        format_date(s(&a[0]), &t).map(Value::str)
    }),
    ("formatlist", "s*a?~>a", |a, _| format_list(a)),
    ("indent", "ns>s", |a, _| {
        let pad = " ".repeat(int(a, 0)?.max(0) as usize);
        ok_str(s(&a[1]).replace('\n', &format!("\n{pad}")))
    }),
    ("index", "aa>n", |a, _| {
        if !matches!(a[0].ty, Type::List(_) | Type::Tuple(_)) {
            return fail("argument must be a list or tuple");
        }
        if a[0].seq().is_empty() {
            return fail("cannot search an empty list");
        }
        for (i, v) in a[0].seq().iter().enumerate() {
            match v.equals(&a[1]) {
                Some(true) => return Ok(Value::int(i as i64)),
                Some(false) => {}
                None => return Ok(Value::unknown(Type::Num)),
            }
        }
        fail("item not found")
    }),
    ("issensitive", "a?~>b", |a, _| {
        let sensitive = a[0].marks & SENSITIVE != 0;
        Ok(if sensitive || a[0].is_known() { Value::bool(sensitive) } else { Value::unknown(Type::Bool) })
    }),
    ("join", "s*L>s", |a, _| {
        let mut out = Vec::new();
        for (i, l) in a[1..].iter().enumerate() {
            for (j, v) in l.seq().iter().enumerate() {
                match v.as_str() {
                    Some(t) => out.push(t),
                    None if !v.is_known() => return Ok(Value::unknown(Type::Str)),
                    None => return bad(i + 1, format!("element {j} is null; cannot concatenate null values")),
                }
            }
        }
        if a.len() == 1 {
            return fail("at least one list is required");
        }
        ok_str(out.join(s(&a[0])))
    }),
    ("jsondecode", "s>a", |a, _| match Json::parse(s(&a[0])) {
        Ok(j) => Ok(Value::from_plain_json(&j)),
        // Only a document that cannot even start is blamed on the argument.
        Err(e) => match s(&a[0]).trim_start().chars().next() {
            Some(c) if !matches!(c, '{' | '[' | '"' | '-' | '0'..='9' | 't' | 'f' | 'n') => bad(0, format!("a JSON document cannot begin with the character '{c}'")),
            _ => fail(if e.starts_with("unexpected end") { "EOF".to_string() } else { e }),
        },
    }),
    ("jsonencode", "a?~>s", |a, _| {
        if !a[0].wholly_known() {
            let first = match &a[0].ty {
                Type::Str => "\"",
                Type::Object(_) | Type::Map(_) => "{",
                Type::List(_) | Type::Set(_) | Type::Tuple(_) => "[",
                _ => "",
            };
            let first = if a[0].never_null() { first } else { "" };
            return Ok(Value::unknown(Type::Str).refine(|r| drop(r.full_prefix(first))));
        }
        ok_str(a[0].to_plain_json().compact())
    }),
    ("keys", "a~>a", |a, _| match (a[0].entries(), &a[0].ty) {
        (None, Type::Map(_)) => Ok(Value::unknown(Type::list(Type::Str))),
        (None, Type::Object(o)) => Ok(Value::tuple(o.attrs.keys().map(Value::str).collect())),
        (Some(m), Type::Map(_)) => Ok(Value::list(Type::Str, m.keys().map(Value::str).collect())),
        (Some(m), _) => Ok(Value::tuple(m.keys().map(Value::str).collect())),
        _ => bad(0, "must have map or object type"),
    }),
    ("length", "a~>n", |a, _| match &a[0].v {
        V::Unknown(_) if a[0].ty == Type::Dyn => Ok(Value::unknown(Type::Num)),
        V::Unknown(_) if a[0].ty == Type::Str => {
            let least = a[0].range().prefix.graphemes(true).count() as i64;
            Ok(Value::unknown(Type::Num).refine(|r| drop(r.lower(Some((Num::Int(least), true))))))
        }
        V::Unknown(_) if matches!(a[0].ty, Type::Object(_)) => {
            let Type::Object(o) = &a[0].ty else { return fail("impossible value type for length(...)") };
            Ok(Value::int(o.attrs.len() as i64))
        }
        V::Unknown(_) | V::Seq(_) if a[0].ty.elem().is_some() || is_seq(&a[0]) => Ok(a[0].length()),
        V::Str(t) => Ok(Value::int(t.graphemes(true).count() as i64)),
        V::Map(m) => Ok(Value::int(m.len() as i64)),
        _ => fail("argument must be a string, a collection type, or a structural type"),
    }),
    ("list", "*a>a", |_, _| {
        fail("the \"list\" function was deprecated in Terraform v0.12 and is no longer available; use tolist([ ... ]) syntax to write a literal list")
    }),
    ("log", "nn>n", |a, _| from_f64(n(&a[0]).to_f64().ln() / n(&a[1]).to_f64().ln())),
    ("lookup", "as*a?~>a", |a, _| lookup(a)),
    ("lower", "s>s", |a, _| ok_str(s(&a[0]).chars().map(|c| c.to_lowercase().next().unwrap_or(c)).collect::<String>())),
    ("map", "*a>a", |_, _| {
        fail("the \"map\" function was deprecated in Terraform v0.12 and is no longer available; use tomap({ ... }) syntax to write a literal map")
    }),
    ("matchkeys", "lll>a", |a, _| {
        let (vals, keys, search) = (a[0].seq(), a[1].seq(), a[2].seq());
        if vals.len() != keys.len() {
            return fail("length of keys and values should be equal");
        }
        if unify(&[a[1].ty.clone(), a[2].ty.clone()]).is_none() {
            return fail("keys and searchset must be of the same type");
        }
        if search.is_empty() {
            return Ok(Value::list(elem_ty(&a[0]), Vec::new()));
        }
        if !a[0].wholly_known() || !a[1].wholly_known() {
            return Ok(Value::unknown(a[0].ty.clone()));
        }
        // One undecided comparison empties the result, as in the original.
        if !a[2].wholly_known() && keys.iter().any(|k| search.iter().map(|x| k.equals(x)).find(|r| *r != Some(false)) == Some(None)) {
            return Ok(Value::list(elem_ty(&a[0]), Vec::new()));
        }
        let hit = |k: &Value| search.iter().any(|x| match unify(&[k.ty.clone(), x.ty.clone()]) {
            Some(t) => match (k.convert(&t), x.convert(&t)) {
                (Ok(p), Ok(q)) => p.equals(&q) == Some(true),
                _ => false,
            },
            None => false,
        });
        let out = vals.iter().zip(keys).filter(|(_, k)| hit(k)).map(|(v, _)| v.clone());
        Ok(Value::list(elem_ty(&a[0]), out.collect()))
    }),
    ("max", "*n>n", |a, _| extreme(a, "max")),
    ("md5", "s>s", |a, _| ok_str(hex(md5::Md5::digest(s(&a[0]))))),
    ("merge", "*a?>a", |a, _| merge(a)),
    ("min", "*n>n", |a, _| extreme(a, "min")),
    ("nonsensitive", "a?~>a", |a, _| {
        let mut v = a[0].clone();
        v.marks &= !SENSITIVE;
        Ok(v)
    }),
    ("sensitive", "a?~>a", |a, _| Ok(a[0].clone().marked(SENSITIVE))),
    ("ephemeralasnull", "a?~>a", |a, _| Ok(ephemeral_as_null(&a[0]))),
    ("one", "a>a", |a, _| {
        if !is_seq(&a[0]) {
            return bad(0, "must be a list, set, or tuple value with either zero or one elements");
        }
        match a[0].seq() {
            [] => Ok(Value::null(elem_ty(&a[0]))),
            [v] => Ok(v.clone()),
            _ => bad(0, "must be a list, set, or tuple value with either zero or one elements"),
        }
    }),
    ("parseint", "an>n", |a, _| {
        let Some(t) = a[0].as_str() else {
            return bad(0, format!("first argument must be a string, not {}", a[0].ty.friendly()));
        };
        let base = int(a, 1)?;
        if !(2..=62).contains(&base) {
            return bad(1, "base must be a whole number between 2 and 62 inclusive");
        }
        let parsed = if base <= 36 { BigInt::parse_bytes(t.as_bytes(), base as u32) } else { parse_base62(t, base) };
        match parsed {
            Some(b) => Ok(Value::num(Num::from_bigint(b))),
            None => bad(0, format!("cannot parse {} as a base {base} integer", go_quote(t))),
        }
    }),
    ("pathexpand", "s>s", |a, _| {
        let p = s(&a[0]);
        let home = std::env::var(if cfg!(windows) { "USERPROFILE" } else { "HOME" }).unwrap_or_default();
        match p.strip_prefix('~') {
            Some(rest) if rest.is_empty() || rest.starts_with(['/', '\\']) => ok_str(native(&(home + rest))),
            _ => ok_str(p),
        }
    }),
    ("plantimestamp", ">s", |_, e| ok_str(rfc3339(e.plan_time))),
    ("pow", "nn>n", |a, _| from_f64(n(&a[0]).to_f64().powf(n(&a[1]).to_f64()))),
    ("range", "*n>a", |a, _| range(a)),
    ("regex", "ss>a", |a, _| {
        let re = compile(s(&a[0]))?;
        match re.captures(s(&a[1])) {
            Some(c) => Ok(captures(&re, &c)),
            None => fail("pattern did not match any part of the given string"),
        }
    }),
    ("regexall", "ss>a", |a, _| {
        let re = compile(s(&a[0]))?;
        let all: Vec<Value> = re.captures_iter(s(&a[1])).map(|c| captures(&re, &c)).collect();
        let ety = all.first().map_or(Type::Str, |v| v.ty.clone());
        Ok(Value::list(ety, all))
    }),
    ("replace", "sss>s", |a, _| {
        let (t, from, to) = (s(&a[0]), s(&a[1]), s(&a[2]));
        if from.len() > 1 && from.starts_with('/') && from.ends_with('/') {
            // This one reports the pattern error as the regexp package words it.
            let re = goregex::compile(&from[1..from.len() - 1])
                .map_err(|e| FnErr::new(format!("error parsing regexp: {}: `{}`", e.code, e.part)))?;
            return ok_str(re.replace_all(t, to));
        }
        ok_str(t.replace(from, to))
    }),
    ("reverse", "a>a", |a, _| {
        let mut v = a[0].seq().to_vec();
        v.reverse();
        match a[0].ty {
            Type::Tuple(_) => Ok(Value::tuple(v)),
            Type::List(_) | Type::Set(_) => Ok(Value::list(elem_ty(&a[0]), v)),
            _ => bad(0, format!("can only reverse list or tuple values, not {}", a[0].ty.friendly())),
        }
    }),
    ("setintersection", "S*S>a", |a, _| set_op(a, |v, rest| rest.iter().all(|o| has(o, v)))),
    ("setproduct", "*a~>a", |a, _| set_product(a)),
    ("setsubtract", "SS>a", |a, _| set_op(a, |v, rest| !rest.iter().any(|o| has(o, v)))),
    ("setunion", "S*S>a", |a, _| {
        let ety = unify(&a.iter().map(elem_ty).collect::<Vec<_>>()).ok_or(FnErr::new("given sets must all have compatible element types"))?;
        let vals = a.iter().flat_map(|v| v.seq()).map(|v| v.convert(&ety)).collect::<Result<_, _>>();
        Ok(Value::set(ety, vals.map_err(FnErr::new)?))
    }),
    ("sha1", "s>s", |a, _| ok_str(hex(sha1::Sha1::digest(s(&a[0]))))),
    ("sha256", "s>s", |a, _| ok_str(hex(sha2::Sha256::digest(s(&a[0]))))),
    ("sha512", "s>s", |a, _| ok_str(hex(sha2::Sha512::digest(s(&a[0]))))),
    ("signum", "n>n", |a, _| Ok(Value::int(n(&a[0]).signum()))),
    ("slice", "ann>a", |a, _| {
        if !matches!(a[0].ty, Type::List(_) | Type::Tuple(_)) {
            return bad(0, "cannot slice a set, because its elements do not have indices; explicitly convert to a list if the ordering of the result is not important");
        }
        let (l, from, to) = (a[0].seq(), int(a, 1)?, int(a, 2)?);
        if from < 0 {
            return bad(1, "start index must not be less than zero");
        }
        if from > l.len() as i64 {
            return bad(1, "start index must not be greater than the length of the list");
        }
        if to > l.len() as i64 {
            return bad(2, "end index must not be greater than the length of the list");
        }
        if from > to {
            return bad(1, "start index must not be greater than end index");
        }
        let v = l[from as usize..to as usize].to_vec();
        Ok(if matches!(a[0].ty, Type::Tuple(_)) { Value::tuple(v) } else { Value::list(elem_ty(&a[0]), v) })
    }),
    ("sort", "L~>a", |a, _| {
        if !a[0].wholly_known() {
            let (lo, hi) = a[0].range().len;
            return Ok(Value::unknown(a[0].ty.clone()).refine(|r| drop(r.length(lo, hi))));
        }
        if let Some(i) = a[0].seq().iter().position(Value::is_null) {
            return fail(format!("given list element {i} is null; a null string cannot be sorted"));
        }
        let mut v = a[0].seq().to_vec();
        v.sort_by(|x, y| s(x).cmp(s(y)));
        Ok(Value::list(Type::Str, v))
    }),
    ("split", "ss>a", |a, _| {
        let (sep, t) = (s(&a[0]), s(&a[1]));
        Ok(if sep.is_empty() {
            strings(t.chars().map(String::from))
        } else {
            strings(t.split(sep).map(String::from))
        })
    }),
    ("startswith", "s~s>b", |a, _| {
        let want = s(&a[1]);
        if !a[0].is_known() {
            let have = a[0].range().prefix;
            // Decided by as much of the start as is known.
            return Ok(if want.is_empty() || !have.is_empty() && have.starts_with(want) {
                Value::bool(true)
            } else if have.len() >= want.len() {
                Value::bool(false)
            } else {
                Value::unknown(Type::Bool)
            });
        }
        Ok(Value::bool(s(&a[0]).starts_with(want)))
    }),
    ("strcontains", "ss>b", |a, _| Ok(Value::bool(s(&a[0]).contains(s(&a[1]))))),
    ("strrev", "s>s", |a, _| ok_str(s(&a[0]).graphemes(true).rev().collect::<String>())),
    ("substr", "snn>s", |a, _| {
        let g: Vec<&str> = s(&a[0]).graphemes(true).collect();
        let len = g.len() as i64;
        let (mut off, want) = (int(a, 1)?, int(a, 2)?);
        if off < 0 {
            off += len;
        }
        let from = off.clamp(0, len);
        let to = if want < 0 { len } else { from.saturating_add(want).min(len) };
        ok_str(g[from as usize..to as usize].concat())
    }),
    ("sum", "a>n", |a, _| {
        if !is_seq(&a[0]) && !matches!(a[0].ty, Type::Map(_) | Type::Object(..)) {
            return bad(0, "cannot sum noniterable");
        }
        if !is_seq(&a[0]) {
            return bad(0, "argument must be list, set, or tuple. Received ".to_string() + &a[0].ty.friendly());
        }
        if a[0].seq().is_empty() {
            return bad(0, "cannot sum an empty list");
        }
        if !a[0].wholly_known() {
            return Ok(Value::unknown(Type::Num));
        }
        let mut t = Num::Int(0);
        for v in a[0].seq() {
            let v = v.convert(&Type::Num).ok().filter(|v| !v.is_null());
            let v = v.ok_or(FnErr::arg(0, "argument must be list, set, or tuple of number values"))?;
            match v.as_num() {
                Some(x) => {
                    // The only two values that no number lies beyond.
                    let (up, down) = (Num::Int(1).div(&Num::Int(0)), Num::Int(-1).div(&Num::Int(0)));
                    if Some(&t) == up.as_ref() && Some(x) == down.as_ref() || Some(&t) == down.as_ref() && Some(x) == up.as_ref() {
                        return fail("can't compute sum of opposing infinities");
                    }
                    t = t.add(x)
                }
                None => return Ok(Value::unknown(Type::Num)),
            }
        }
        Ok(Value::num(t))
    }),
    ("timeadd", "ss>s", |a, _| {
        let t = parse_time(s(&a[0])).map_err(FnErr::new)?;
        let d = parse_duration(s(&a[1])).map_err(FnErr::new)?;
        ok_str(show_time(t.unix + (t.nanos as i128 + d).div_euclid(1_000_000_000) as i64, t.offset))
    }),
    ("timecmp", "ss>n", |a, _| {
        let x = parse_time(s(&a[0])).map_err(|e| FnErr::arg(0, e))?;
        let y = parse_time(s(&a[1])).map_err(|e| FnErr::arg(1, e))?;
        Ok(Value::int((x.unix, x.nanos).cmp(&(y.unix, y.nanos)) as i64))
    }),
    ("timestamp", ">s", |_, e| {
        if e.pure_only {
            return Ok(Value::unknown(Type::Str));
        }
        ok_str(rfc3339(now()))
    }),
    ("title", "s>s", |a, _| {
        // Go's `strings.Title`: in ASCII anything but a letter, a digit or an
        // underscore separates words, elsewhere only spaces do.
        let mut prev = ' ';
        let up = |c: char| {
            let start = if prev.is_ascii() { !(prev.is_ascii_alphanumeric() || prev == '_') } else { !prev.is_alphanumeric() && prev.is_whitespace() };
            prev = c;
            if start { upper_rune(c) } else { c }
        };
        ok_str(s(&a[0]).chars().map(up).collect::<String>())
    }),
    ("tobool", "a?~>a", |a, _| to(a, Type::Bool)),
    ("tolist", "a?~>a", |a, _| to(a, Type::list(Type::Dyn))),
    ("tomap", "a?~>a", |a, _| to(a, Type::map(Type::Dyn))),
    ("tonumber", "a?~>a", |a, _| to(a, Type::Num)),
    ("toset", "a?~>a", |a, _| to(a, Type::set(Type::Dyn))),
    ("tostring", "a?~>a", |a, _| to(a, Type::Str)),
    ("transpose", "M>a", |a, _| {
        if !a[0].wholly_known() {
            return Ok(Value::unknown(Type::map(Type::list(Type::Str))));
        }
        let m = a[0].convert(&Type::map(Type::list(Type::Str))).map_err(|e| FnErr::arg(0, e))?;
        let mut out: BTreeMap<Str, Vec<Value>> = BTreeMap::new();
        for (k, l) in m.entries().into_iter().flatten() {
            if l.is_null() {
                return fail("input must not contain null list");
            }
            for v in l.seq() {
                match v.as_str() {
                    Some(t) => out.entry(t.into()).or_default().push(Value::str(k)),
                    None => return fail("input list must not contain null string"),
                }
            }
        }
        let out = out.into_iter().map(|(k, v)| (k, Value::list(Type::Str, v))).collect();
        Ok(Value::map(Type::list(Type::Str), out))
    }),
    ("trim", "ss>s", |a, _| ok_str(s(&a[0]).trim_matches(|c| s(&a[1]).contains(c)))),
    ("trimprefix", "ss>s", |a, _| ok_str(s(&a[0]).strip_prefix(s(&a[1])).unwrap_or(s(&a[0])))),
    ("trimspace", "s>s", |a, _| ok_str(s(&a[0]).trim())),
    ("trimsuffix", "ss>s", |a, _| ok_str(s(&a[0]).strip_suffix(s(&a[1])).unwrap_or(s(&a[0])))),
    ("type", "a?~>s", |a, _| ok_str(type_expr(&a[0].ty, 0))),
    ("upper", "s>s", |a, _| ok_str(s(&a[0]).chars().map(upper_rune).collect::<String>())),
    ("urlencode", "s>s", |a, _| {
        let enc = |b: u8| match b {
            b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'-' | b'_' | b'.' | b'~' => (b as char).to_string(),
            b' ' => "+".into(),
            _ => format!("%{b:02X}"),
        };
        ok_str(s(&a[0]).bytes().map(enc).collect::<String>())
    }),
    ("uuid", ">s", |_, e| {
        if e.pure_only {
            return Ok(Value::unknown(Type::Str));
        }
        ok_str(uuid4().map_err(FnErr::new)?)
    }),
    ("uuidv5", "ss>s", |a, _| uuid5(s(&a[0]), s(&a[1])).map(Value::str)),
    ("values", "a>a", |a, _| match (a[0].entries(), &a[0].ty) {
        (Some(m), Type::Map(t)) => Ok(Value::list((**t).clone(), m.values().cloned().collect())),
        (Some(m), _) => Ok(Value::tuple(m.values().cloned().collect())),
        _ => bad(0, "values() requires a map as the first argument"),
    }),
    ("zipmap", "La>a", |a, _| {
        let (k, v) = (a[0].seq(), a[1].seq());
        if !is_seq(&a[1]) {
            return bad(1, "values argument must be a list or tuple value");
        }
        if k.len() != v.len() {
            return fail(format!("number of keys ({}) does not match number of values ({})", k.len(), v.len()));
        }
        if k.iter().any(|k| !k.is_known()) {
            return Ok(Value::unknown(Type::Dyn));
        }
        let m: BTreeMap<Str, Value> = k.iter().map(|k| s(k).into()).zip(v.iter().cloned()).collect();
        Ok(if matches!(a[1].ty, Type::Tuple(_)) { Value::object(m) } else { Value::map(elem_ty(&a[1]), m) })
    }),
    // ---- Filesystem ----
    ("file", "s>s", |a, e| ok_str(read_text(s(&a[0]), e)?)),
    ("filebase64", "s>s", |a, e| ok_str(B64.encode(read(s(&a[0]), e)?))),
    ("filebase64sha256", "s>s", |a, e| ok_str(B64.encode(sha2::Sha256::digest(read_to_hash(s(&a[0]), e)?)))),
    ("filebase64sha512", "s>s", |a, e| ok_str(B64.encode(sha2::Sha512::digest(read_to_hash(s(&a[0]), e)?)))),
    ("filemd5", "s>s", |a, e| ok_str(hex(md5::Md5::digest(read_to_hash(s(&a[0]), e)?)))),
    ("filesha1", "s>s", |a, e| ok_str(hex(sha1::Sha1::digest(read_to_hash(s(&a[0]), e)?)))),
    ("filesha256", "s>s", |a, e| ok_str(hex(sha2::Sha256::digest(read_to_hash(s(&a[0]), e)?)))),
    ("filesha512", "s>s", |a, e| ok_str(hex(sha2::Sha512::digest(read_to_hash(s(&a[0]), e)?)))),
    ("fileexists", "s>b", |a, e| {
        let p = resolve(s(&a[0]), e);
        match std::fs::metadata(&p) {
            Ok(m) if m.is_dir() => fail(format!("{:?} is a directory, not a file", s(&a[0]))),
            Ok(_) => Ok(Value::bool(true)),
            Err(x) if x.kind() == std::io::ErrorKind::NotFound => Ok(Value::bool(false)),
            Err(x) => bad(0, format!("failed to stat {:?}: {x}", s(&a[0]))),
        }
    }),
    ("fileset", "ss>a", |a, e| fileset(s(&a[0]), s(&a[1]), e)),
];

/// The files under `dir` that match `pattern`, named relative to `dir`.
fn fileset(dir: &str, pattern: &str, e: &Env) -> R {
    let root = lexical_clean(&resolve(dir, e).to_string_lossy());
    // The pattern is joined to the directory and tidied before it is matched, so
    // `..` in it can lead elsewhere.
    let full = lexical_clean(&format!("{root}/{pattern}"));
    let syntax = || {
        let shown = if dir == "." { pattern.to_string() } else { format!("{dir}/{pattern}") };
        FnErr::new(format!("failed to glob pattern {}: syntax error in pattern", go_quote(&native(&shown))))
    };
    let parts: Vec<&str> = full.split('/').collect();
    // Each path element is a pattern of its own, so a brace cannot span a separator.
    let balanced = |p: &&str| p.matches('{').count() == p.matches('}').count();
    if !parts.iter().all(balanced) {
        return Err(syntax());
    }
    let meta = parts.iter().position(|p| p.contains(['*', '?', '[', '{', '\\'])).unwrap_or(parts.len() - 1);
    let base = parts[..meta].join("/");
    let re = glob_regex(&parts[meta..].join("/")).map_err(|_| syntax())?;
    let start = match base.as_str() {
        "" if full.starts_with('/') => "/",
        "" => ".",
        b => b,
    };
    let mut found = Vec::new();
    if Path::new(start).is_dir() {
        list_files(Path::new(start), String::new(), &mut found).map_err(|x| FnErr::new(format!("failed to glob pattern: {x}")))?;
    }
    let relative = |name: &str| {
        let path = if base.is_empty() && !full.starts_with('/') { name.to_string() } else { format!("{base}/{name}") };
        relative_to(&root, &path)
    };
    let names = found.iter().filter(|p| re.is_match(p)).map(|p| Value::str(relative(p)));
    Ok(Value::set(Type::Str, names.collect()))
}

/// Go's `filepath.Clean` over `/`-separated text.
fn lexical_clean(p: &str) -> String {
    let p = if cfg!(windows) { p.replace('\\', "/") } else { p.to_string() };
    let rooted = p.starts_with('/');
    let mut out: Vec<&str> = Vec::new();
    for part in p.split('/') {
        match part {
            "" | "." => {}
            ".." if out.last().is_some_and(|l| *l != ".." && !l.ends_with(':')) => {
                out.pop();
            }
            ".." if !rooted => out.push(".."),
            ".." => {}
            other => out.push(other),
        }
    }
    let joined = out.join("/");
    match (rooted, joined.is_empty()) {
        (true, _) => format!("/{joined}"),
        (false, true) => ".".into(),
        (false, false) => joined,
    }
}

/// Go's `filepath.Rel` for two cleaned paths.
fn relative_to(root: &str, path: &str) -> String {
    if root == "." && !path.starts_with("../") {
        return path.to_string();
    }
    let split = |p: &str| p.split('/').filter(|s| !s.is_empty() && *s != ".").map(String::from).collect::<Vec<_>>();
    let (from, to) = (split(root), split(path));
    let shared = from.iter().zip(&to).take_while(|(a, b)| a == b).count();
    std::iter::repeat_n("..".to_string(), from.len() - shared).chain(to[shared..].iter().cloned()).collect::<Vec<_>>().join("/")
}

/// Removes a sensitive argument from the messages the original removes it from.
/// Errors that come from the system or from other libraries name it regardless.
pub fn redact(mut e: FnErr, args: &[Value], env: &Env) -> FnErr {
    const HIDDEN: &str = "(sensitive value)";
    let secret = |v: &Value| v.deep_marks().0 & SENSITIVE.0 != 0;
    if !args.iter().any(secret) {
        return e;
    }
    if e.msg.starts_with("failed to glob pattern \"") {
        e.msg = format!("failed to glob pattern {HIDDEN}: syntax error in pattern");
    }
    let hides = ["no file exists at ", "contents of ", "failed to decode base64 data ", "lookup failed to find key ", "failed to stat "];
    if hides.iter().any(|start| e.msg.starts_with(start)) {
        for text in args.iter().filter(|v| secret(v)).filter_map(Value::as_str) {
            e.msg = e.msg.replace(&go_quote(text), HIDDEN).replace(&go_quote(&shown_path(text, env)), HIDDEN);
        }
    }
    e
}

/// Functions that keep marks nested inside their arguments instead of moving
/// them all to the result.
const KEEPS_MARKS: &[&str] = &[
    "coalesce", "concat", "element", "flatten", "issensitive", "length", "lookup", "merge",
    "nonsensitive", "one", "sensitive", "tolist", "tomap", "toset", "values", "zipmap", "keys",
    "ephemeralasnull", "type", "tostring", "tonumber", "tobool", "reverse", "slice",
];

pub fn names() -> impl Iterator<Item = &'static str> {
    TABLE.iter().map(|t| t.0)
}

fn param_type(c: u8) -> Type {
    match c {
        b's' => Type::Str,
        b'n' => Type::Num,
        b'b' => Type::Bool,
        b'L' => Type::list(Type::Str),
        b'l' => Type::list(Type::Dyn),
        b'S' => Type::set(Type::Dyn),
        b'M' => Type::map(Type::Dyn),
        _ => Type::Dyn,
    }
}

pub fn call(name: &str, args: &[Value], env: &Env) -> R {
    let bare = name.strip_prefix("core::").unwrap_or(name);
    let Ok(at) = TABLE_INDEX.with(|ix| ix.binary_search_by(|i| TABLE[*i].0.cmp(bare)).map(|p| ix[p])) else {
        let mut e = FnErr::new(format!("There is no function named {name:?}."));
        e.unknown_function = true;
        return Err(e);
    };
    let (_, sig, f) = TABLE[at];
    let (params, ret) = sig.split_once('>').unwrap_or((sig, "a"));
    let mut specs = Vec::new();
    let mut variadic = None;
    let mut chars = params.bytes().peekable();
    let mut next_variadic = false;
    while let Some(c) = chars.next() {
        if c == b'*' {
            next_variadic = true;
            continue;
        }
        let null = chars.next_if_eq(&b'?').is_some();
        let unknown = chars.next_if_eq(&b'~').is_some();
        if next_variadic {
            variadic = Some((c, null, unknown));
        } else {
            specs.push((c, null, unknown));
        }
    }
    if args.len() < specs.len() || (variadic.is_none() && args.len() > specs.len()) {
        let few = args.len() < specs.len();
        return fail(format!("{} function arguments: expected {}{}, got {}",
            if few { "not enough" } else { "too many" },
            if variadic.is_some() { "at least " } else { "" }, specs.len(), args.len()));
    }
    let keep = KEEPS_MARKS.contains(&bare);
    let (mut marks, mut unknown) = (Marks::default(), false);
    let mut vals = Vec::with_capacity(args.len());
    for (i, a) in args.iter().enumerate() {
        let (c, null_ok, unknown_ok) = specs.get(i).copied().or(variadic).unwrap_or((b'a', true, true));
        if a.is_null() && !null_ok {
            return bad(i, "argument must not be null");
        }
        // Most functions cannot work with a value of no known type.
        let typeless = c == b'a' && a.ty == Type::Dyn && !(unknown_ok && !matches!((bare, i), ("keys" | "setproduct", _) | ("lookup", 0)));
        if typeless && !matches!(bare, "merge" | "coalescelist") {
            return Ok(Value::unknown(Type::Dyn).marked(args.iter().fold(marks, |m, a| m | if keep { a.marks } else { a.deep_marks() })));
        }
        marks |= if keep { a.marks } else { a.deep_marks() };
        let a = if keep { a.clone() } else { a.unmark_deep() };
        let a = a.convert(&param_type(c)).map_err(|e| FnErr::arg(i, e))?;
        unknown |= !a.is_known() && !unknown_ok;
        vals.push(a);
    }
    let ret_ty = param_type(ret.bytes().next().unwrap_or(b'a'));
    let out = if unknown { Value::unknown(open_type(bare, &vals)?.unwrap_or(ret_ty)) } else { f(&vals, env).map_err(|e| redact(e, args, env))? };
    let out = if MAYBE_NULL.contains(&bare) { out } else { out.not_null() };
    // These three decide about marks themselves.
    if matches!(bare, "nonsensitive" | "issensitive" | "ephemeralasnull" | "type") {
        return Ok(out);
    }
    Ok(out.marked(marks))
}

/// Functions whose result may be null, or that make no promise about it.
const MAYBE_NULL: &[&str] = &[
    "element", "ephemeralasnull", "issensitive", "jsondecode", "lookup", "nonsensitive", "one", "plantimestamp",
    "sensitive", "strcontains", "timeadd", "tobool", "tolist", "tomap", "tonumber", "toset", "tostring", "type",
    "yamldecode", "yamlencode",
];

/// The type of a result whose value is still open, for the functions where it
/// follows from the arguments.
fn open_type(name: &str, a: &[Value]) -> Result<Option<Type>, FnErr> {
    let tuple = |ts: Vec<Type>| Type::Tuple(std::sync::Arc::new(ts));
    let members = |t: &Type| match t {
        Type::Object(o) => o.attrs.values().cloned().collect::<Vec<_>>(),
        Type::Tuple(ts) => ts.to_vec(),
        _ => Vec::new(),
    };
    Ok(Some(match name {
        "compact" | "sort" | "split" | "formatlist" | "cidrsubnets" => Type::list(Type::Str),
        "range" => Type::list(Type::Num),
        "fileset" => Type::set(Type::Str),
        "transpose" => Type::map(Type::list(Type::Str)),
        "distinct" | "matchkeys" => a[0].ty.clone(),
        "chunklist" => Type::list(a[0].ty.clone()),
        "reverse" => match &a[0].ty {
            Type::Tuple(ts) => tuple(ts.iter().rev().cloned().collect()),
            Type::List(t) | Type::Set(t) => Type::list((**t).clone()),
            t => return Err(FnErr::arg(0, format!("can only reverse list or tuple values, not {}", t.friendly()))),
        },
        "regex" | "regexall" => {
            let one = match a[0].as_str() {
                Some(p) => {
                    let re = compile(p)?;
                    let names: Vec<&str> = re.capture_names().flatten().collect();
                    if re.captures_len() == 1 {
                        Type::Str
                    } else if names.is_empty() {
                        tuple(vec![Type::Str; re.captures_len() - 1])
                    } else {
                        Type::object(names.into_iter().map(|n| (n.into(), Type::Str)).collect())
                    }
                }
                None => Type::Dyn,
            };
            if name == "regex" { one } else { Type::list(one) }
        }
        "setunion" | "setintersection" | "setsubtract" => {
            let known = a.iter().filter(|v| !(v.is_known() && v.seq().is_empty() && elem_ty(v) == Type::Dyn));
            let ety = unify(&known.map(elem_ty).collect::<Vec<_>>());
            Type::set(ety.ok_or(FnErr::new("given sets must all have compatible element types"))?)
        }
        "values" => match &a[0].ty {
            Type::Map(t) => Type::list((**t).clone()),
            t @ Type::Object(_) => tuple(members(t)),
            _ => return Err(FnErr::new("values() requires a map as the first argument")),
        },
        "zipmap" => match &a[1].ty {
            Type::List(t) => Type::map((**t).clone()),
            Type::Tuple(ts) if a[0].wholly_known() && a[0].seq().len() == ts.len() => {
                Type::object(a[0].seq().iter().map(|k| s(k).into()).zip(ts.iter().cloned()).collect())
            }
            Type::Tuple(_) => Type::Dyn,
            _ => return Err(FnErr::new("values argument must be a list or tuple value")),
        },
        "slice" => match &a[0].ty {
            t @ Type::List(_) => t.clone(),
            Type::Tuple(ts) if a[1].is_known() && a[2].is_known() => {
                let (from, to) = (int(a, 1)?, int(a, 2)?);
                match usize::try_from(from).ok().zip(usize::try_from(to).ok()).and_then(|(f, t)| ts.get(f..t)) {
                    Some(ts) => tuple(ts.to_vec()),
                    None => return Err(FnErr::arg(2, "end index must not be greater than the length of the list")),
                }
            }
            Type::Tuple(_) => Type::Dyn,
            Type::Set(_) => return Err(FnErr::arg(0, "cannot slice a set, because its elements do not have indices; explicitly convert to a list if the ordering of the result is not important")),
            _ => return Err(FnErr::arg(0, "must be a list or tuple value")),
        },
        "element" => match &a[0].ty {
            Type::List(t) => (**t).clone(),
            Type::Tuple(ts) if ts.is_empty() && a[1].is_known() => return Err(FnErr::new("cannot use element function with an empty list")),
            Type::Tuple(ts) if a[1].is_known() => ts[int(a, 1)?.rem_euclid(ts.len() as i64) as usize].clone(),
            Type::Tuple(_) => Type::Dyn,
            t => return Err(FnErr::arg(0, format!("cannot read elements from {}", t.friendly()))),
        },
        "one" => match &a[0].ty {
            Type::List(t) | Type::Set(t) => (**t).clone(),
            Type::Tuple(ts) if ts.len() < 2 => ts.first().cloned().unwrap_or(Type::Dyn),
            _ => return Err(FnErr::arg(0, "must be a list, set, or tuple value with either zero or one elements")),
        },
        "concat" => {
            if let Some(i) = a.iter().position(|v| !matches!(v.ty, Type::List(_) | Type::Tuple(_))) {
                return Err(FnErr::arg(i, "all arguments must be lists or tuples; got ".to_string() + &a[i].ty.friendly()));
            }
            let lists = a.iter().all(|v| matches!(v.ty, Type::List(_)));
            if let Some(t) = lists.then(|| unify(&a.iter().map(elem_ty).collect::<Vec<_>>())).flatten() {
                return Ok(Some(Type::list(t)));
            }
            if a.iter().any(|v| !v.is_known() && matches!(v.ty, Type::List(_))) {
                return Ok(Some(Type::Dyn));
            }
            tuple(a.iter().flat_map(|v| match &v.ty {
                t @ Type::Tuple(_) => members(t),
                _ => vec![elem_ty(v); v.seq().len()],
            }).collect())
        }
        "merge" => {
            if a.iter().any(|v| v.ty == Type::Dyn) {
                return Ok(Some(Type::Dyn));
            }
            if let Some((i, v)) = a.iter().enumerate().find(|(_, v)| !matches!(v.ty, Type::Map(_) | Type::Object(_))) {
                let _ = i;
                return Err(FnErr::new(format!("arguments must be maps or objects, got {}", go_quote(&v.ty.friendly()))));
            }
            let empty = || Type::object(BTreeMap::new());
            let types: Vec<Type> = a.iter().map(|v| if v.is_null() && matches!(v.ty, Type::Object(_)) { empty() } else { v.ty.clone() }).collect();
            if types.iter().all(|t| *t == types[0]) {
                return Ok(Some(types[0].clone()));
            }
            if a.iter().any(|v| !v.is_known() && matches!(v.ty, Type::Map(_))) {
                return Ok(Some(Type::Dyn));
            }
            let mut attrs = BTreeMap::new();
            for (v, t) in a.iter().zip(&types) {
                match t {
                    Type::Object(o) => attrs.extend(o.attrs.clone()),
                    _ => attrs.extend(v.entries().into_iter().flatten().map(|(k, _)| (k.clone(), elem_ty(v)))),
                }
            }
            Type::object(attrs)
        }
        "jsondecode" => {
            let start = a[0].range().prefix;
            match start.trim().chars().next() {
                Some('"') => Type::Str,
                Some('t' | 'f') => Type::Bool,
                Some('-' | '.' | '0'..='9') => Type::Num,
                None | Some('{' | '[' | 'n') => Type::Dyn,
                Some(c) => return Err(FnErr::arg(0, format!("a JSON document cannot begin with the character '{c}'"))),
            }
        }
        _ => return Ok(None),
    }))
}

thread_local! {
    static TABLE_INDEX: Vec<usize> = {
        let mut ix: Vec<usize> = (0..TABLE.len()).collect();
        ix.sort_by_key(|i| TABLE[*i].0);
        ix
    };
}

fn to(a: &[Value], ty: Type) -> R {
    if !a[0].is_known() {
        // Even a conversion to the same type forgets what was known.
        return a[0].convert(&ty).map(|_| Value::unknown(ty.clone())).map_err(|_| FnErr::arg(0, format!("cannot convert {} to {}", a[0].ty.friendly(), ty.friendly())));
    }
    a[0].convert(&ty).map_err(|e| match a[0].as_str() {
        // The message must not repeat a value that is meant to stay hidden.
        Some(_) if a[0].marks.0 & SENSITIVE.0 != 0 => FnErr::arg(0, format!("cannot convert this sensitive {} to {}", a[0].ty.friendly(), ty.friendly())),
        Some(t) if ty == Type::Bool => FnErr::arg(0, format!("cannot convert {} to bool; only the strings \"true\" or \"false\" are allowed", go_quote(t))),
        Some(t) if ty == Type::Num => FnErr::arg(0, format!("cannot convert {} to number; given string must be a decimal representation of a number", go_quote(t))),
        Some(t) if ty.is_primitive() => FnErr::arg(0, format!("cannot convert {} to {}; {e}", go_quote(t), ty.friendly())),
        _ => FnErr::arg(0, format!("cannot convert {} to {}", a[0].ty.friendly(), ty.friendly())),
    })
}

fn from_f64(f: f64) -> R {
    match Num::from_f64(f) {
        Some(x) => Ok(Value::num(x)),
        None => fail("result is not a number"),
    }
}

/// The single-character case mapping Go uses: `ß` stays as it is.
fn upper_rune(c: char) -> char {
    match c as u32 {
        0x1f80..=0x1f87 | 0x1f90..=0x1f97 | 0x1fa0..=0x1fa7 => char::from_u32(c as u32 + 8).unwrap_or(c),
        0x1fb3 | 0x1fc3 | 0x1ff3 => char::from_u32(c as u32 + 9).unwrap_or(c),
        _ => {
            let mut up = c.to_uppercase();
            match (up.next(), up.next()) {
                (Some(u), None) => u,
                _ => c,
            }
        }
    }
}

fn all_any(l: &Value, any: bool) -> R {
    let l = l.convert(&Type::list(Type::Bool)).map_err(|e| FnErr::arg(0, e))?;
    let mut unknown = false;
    for v in l.seq() {
        if !v.is_known() {
            // A search for `false` stops at the first open element.
            if !any {
                return Ok(Value::unknown(Type::Bool));
            }
            unknown = true;
        } else if v.as_bool().unwrap_or(false) == any {
            return Ok(Value::bool(any));
        }
    }
    Ok(if unknown { Value::unknown(Type::Bool) } else { Value::bool(!any) })
}

fn extreme(a: &[Value], which: &str) -> R {
    let it = a.iter().map(n);
    match if which == "max" { it.max() } else { it.min() } {
        Some(x) => Ok(Value::num(x)),
        None => fail("must pass at least one number"),
    }
}

fn flatten(v: &Value, out: &mut Vec<Value>) -> bool {
    for e in v.seq() {
        if is_seq(e) && !e.is_null() {
            if !e.is_known() || !flatten(&e.clone().marked(Marks::default()), out) {
                return false;
            }
        } else if e.ty == Type::Dyn && !e.is_known() {
            return false;
        } else {
            out.push(e.clone().marked(v.marks));
        }
    }
    true
}

fn ephemeral_as_null(v: &Value) -> Value {
    if v.marks & EPHEMERAL != 0 {
        return Value { marks: v.marks & !EPHEMERAL, ..Value::null(v.ty.clone()) };
    }
    let inner = match &v.v {
        V::Seq(l) => V::Seq(l.iter().map(ephemeral_as_null).collect::<Vec<_>>().into()),
        V::Map(m) => V::Map(m.iter().map(|(k, v)| (k.clone(), ephemeral_as_null(v))).collect::<BTreeMap<_, _>>().into()),
        x => x.clone(),
    };
    Value { v: inner, ..v.clone() }
}

fn lookup(a: &[Value]) -> R {
    if a.len() > 3 {
        return fail(format!("lookup() takes two or three arguments, got {}", a.len()));
    }
    let key = s(&a[1]);
    let (Some(m), true) = (a[0].entries(), matches!(a[0].ty, Type::Map(_) | Type::Object(_))) else {
        return bad(0, "lookup() requires a map as the first argument");
    };
    match (m.get(key), a.get(2)) {
        (Some(v), _) => Ok(v.clone()),
        (None, Some(d)) => match &a[0].ty {
            Type::Map(t) => d.convert(t).map_err(|_| FnErr::arg(2, "the default value must have the same type as the map elements")),
            _ => Ok(d.clone()),
        },
        (None, None) if matches!(a[0].ty, Type::Object(_)) => Err(FnErr::arg(0, format!("the given object has no attribute {}", go_quote(key)))),
        (None, None) => fail(format!("lookup failed to find key {}", go_quote(key))),
    }
}

fn merge(a: &[Value]) -> R {
    let mut out: BTreeMap<Str, Value> = BTreeMap::new();
    for (i, v) in a.iter().enumerate() {
        if v.is_null() {
            continue;
        }
        let Some(m) = v.entries() else {
            let _ = i;
            return fail(format!("arguments must be maps or objects, got {}", go_quote(&v.ty.friendly())));
        };
        out.extend(m.iter().map(|(k, v)| (k.clone(), v.clone())));
    }
    let types: Vec<Type> = a.iter().filter(|v| v.ty != Type::Dyn).map(|v| v.ty.clone()).collect();
    if let Some(Type::Map(t)) = types.first() {
        if types.iter().all(|x| x == &types[0]) {
            return Ok(Value::map((**t).clone(), out));
        }
    }
    Ok(Value::object(out))
}

fn has(set: &Value, v: &Value) -> bool {
    set.seq().iter().any(|x| x.convert(&v.ty).is_ok_and(|x| x.raw_eq(v)))
}

fn set_op(a: &[Value], keep: impl Fn(&Value, &[Value]) -> bool) -> R {
    if a.iter().any(|v| !v.wholly_known()) {
        return Ok(Value::unknown(a[0].ty.clone()));
    }
    let ety = unify(&a.iter().map(elem_ty).collect::<Vec<_>>());
    let ety = ety.ok_or(FnErr::new("given sets must all have compatible element types"))?;
    let vals: Result<Vec<Value>, _> = a[0].seq().iter().map(|v| v.convert(&ety)).collect();
    let vals = vals.map_err(FnErr::new)?;
    Ok(Value::set(ety, vals.into_iter().filter(|v| keep(v, &a[1..])).collect()))
}

/// The product of collections of which not every length is known.
fn open_product(a: &[Value]) -> R {
    let mut max = Some(1i64);
    let mut etys = Vec::new();
    for (i, v) in a.iter().enumerate() {
        let hi = if let Type::Tuple(ts) = &v.ty { ts.len() as i64 } else { v.range().len.1 };
        // Bounds of no practical use are not worth recording.
        max = max.filter(|_| hi <= 1024).map(|m| m * hi).filter(|m| *m <= 2048);
        etys.push(match &v.ty {
            Type::Tuple(ts) => unify(ts).ok_or(FnErr::arg(i, "all elements must be of the same type"))?,
            _ => elem_ty(v),
        });
    }
    let row = Type::Tuple(std::sync::Arc::new(etys));
    let list = !a.iter().any(|v| matches!(v.ty, Type::Set(_)));
    let ty = if list { Type::list(row) } else { Type::set(row) };
    Ok(Value::unknown(ty).refine(|r| {
        if let Some(m) = max {
            r.length(m.min(1), m);
        }
    }))
}

fn set_product(a: &[Value]) -> R {
    if a.len() < 2 {
        return fail("at least two arguments are required");
    }
    if let Some(i) = a.iter().position(|v| !is_seq(v)) {
        return bad(i, "a set or a list is required");
    }
    if a.iter().any(|v| !v.is_known() || !v.length().is_known()) {
        return open_product(a);
    }
    let total = a.iter().try_fold(1usize, |t, v| t.checked_mul(v.seq().len()));
    if total.is_none_or(|t| t > 10_000_000) {
        return fail("the result would have too many elements");
    }
    let mut rows: Vec<Vec<Value>> = vec![Vec::new()];
    for v in a {
        let ety = match &v.ty {
            Type::Tuple(ts) => unify(ts).ok_or(FnErr::new("all elements must have the same type"))?,
            _ => elem_ty(v),
        };
        let col: Vec<Value> = v.seq().iter().map(|x| x.convert(&ety)).collect::<Result<_, _>>().map_err(FnErr::new)?;
        rows = rows.iter().flat_map(|r| col.iter().map(move |x| r.iter().cloned().chain([x.clone()]).collect())).collect();
    }
    let rows: Vec<Value> = rows.into_iter().map(Value::tuple).collect();
    let ety = rows.first().map_or(Type::Dyn, |r| r.ty.clone());
    Ok(if a.iter().all(|v| matches!(v.ty, Type::Set(_))) { Value::set(ety, rows) } else { Value::list(ety, rows) })
}

fn range(a: &[Value]) -> R {
    let zero = Num::Int(0);
    let (from, to, step) = match a {
        [to] => (zero.clone(), n(to), None),
        [from, to] => (n(from), n(to), None),
        [from, to, step] => (n(from), n(to), Some(n(step))),
        _ => return fail(format!("must have one, two, or three arguments, got {}", a.len())),
    };
    let down = to < from;
    let step = step.unwrap_or(Num::Int(if down { -1 } else { 1 }));
    if step.is_zero() && from != to {
        return fail("more than 1024 values were generated; either decrease the difference between start and end or use a smaller step");
    }
    if a.len() == 3 && down != (step.signum() < 0) && to != from {
        return bad(1, if step.signum() < 0 { "end must be less than start when step is negative" } else { "end must be greater than start when step is positive" });
    }
    let (mut out, mut x) = (Vec::new(), from);
    while if down { x > to } else { x < to } {
        if out.len() >= 1024 {
            return fail("more than 1024 values were generated; either decrease the difference between start and end or use a smaller step");
        }
        out.push(Value::num(x.clone()));
        x = x.add(&step);
    }
    Ok(Value::list(Type::Num, out))
}

// ---- Regular expressions ----

fn compile(p: &str) -> Result<regex::Regex, FnErr> {
    let re = goregex::compile(p).map_err(|e| FnErr::arg(0, format!("invalid regexp pattern: {} in {}", e.code, e.part)))?;
    let named = re.capture_names().skip(1).filter(Option::is_some).count();
    if named > 0 && named < re.captures_len() - 1 {
        return Err(FnErr::arg(0, "invalid regexp pattern: cannot mix both named and unnamed capture groups"));
    }
    Ok(re)
}

fn captures(re: &regex::Regex, c: &regex::Captures) -> Value {
    let get = |i: usize| c.get(i).map_or(Value::null(Type::Str), |m| Value::str(m.as_str()));
    if re.captures_len() == 1 {
        return get(0);
    }
    if re.capture_names().flatten().next().is_some() {
        let named = re.capture_names().enumerate().filter_map(|(i, nm)| Some((Str::from(nm?), get(i))));
        return Value::object(named.collect());
    }
    Value::tuple((1..re.captures_len()).map(get).collect())
}

// ---- Formatting ----

struct Verb<'a> {
    raw: &'a str,
    offset: usize,
    arg: usize,
    mode: char,
    zero: bool,
    sharp: bool,
    plus: bool,
    minus: bool,
    space: bool,
    width: Option<usize>,
    prec: Option<usize>,
}

pub fn format(f: &str, args: &[Value]) -> Result<String, FnErr> {
    let b = f.as_bytes();
    let (mut out, mut i, mut next, mut highest, mut positional) = (String::new(), 0, 0, 0, false);
    while let Some(p) = f[i..].find('%') {
        out.push_str(&f[i..i + p]);
        let start = i + p;
        i = start + 1;
        if b.get(i) == Some(&b'%') {
            out.push('%');
            i += 1;
            continue;
        }
        let mut v = Verb { raw: "", offset: start, arg: 0, mode: ' ', zero: false, sharp: false, plus: false, minus: false, space: false, width: None, prec: None };
        loop {
            match b.get(i) {
                Some(b'0') => v.zero = true,
                Some(b'#') => v.sharp = true,
                Some(b'+') => v.plus = true,
                Some(b'-') => v.minus = true,
                Some(b' ') => v.space = true,
                _ => break,
            }
            i += 1;
        }
        let number = |i: &mut usize| {
            let from = *i;
            while b.get(*i).is_some_and(u8::is_ascii_digit) {
                *i += 1;
            }
            // Bounded so a hostile width cannot exhaust memory.
            f[from..*i].parse::<usize>().ok().map(|w| w.min(1 << 20))
        };
        v.width = number(&mut i);
        if b.get(i) == Some(&b'.') {
            i += 1;
            v.prec = Some(number(&mut i).unwrap_or(0));
        }
        if b.get(i) == Some(&b'[') {
            i += 1;
            let k = number(&mut i);
            if b.get(i) != Some(&b']') || k.unwrap_or(0) == 0 {
                return bad(0, format!("unrecognized format character '[' at offset {}", i));
            }
            i += 1;
            next = k.unwrap_or(1) - 1;
            positional = true;
        }
        let Some(mode) = f[i..].chars().next() else {
            return bad(0, "unterminated format string: unexpected end of string");
        };
        i += mode.len_utf8();
        v.mode = mode;
        v.arg = next;
        v.raw = &f[start..i];
        next += 1;
        highest = highest.max(next);
        append(&mut out, &v, args)?;
    }
    out.push_str(&f[i..]);
    if !positional && highest < args.len() {
        let extra = if highest == 0 { "no verbs".to_string() } else { format!("only {highest} used") };
        return fail(format!("too many arguments; {} in format string", if highest == 0 { extra } else { extra }));
    }
    Ok(out)
}

fn pad(v: &Verb, t: String) -> String {
    let have = t.graphemes(true).count();
    let Some(w) = v.width.filter(|w| *w > have) else { return t };
    let fill = if v.zero { "0" } else { " " }.repeat(w - have);
    if v.minus { t + &fill } else { fill + &t }
}

/// Numeric padding, where zeros go between the sign and the digits.
fn pad_num(v: &Verb, neg: bool, digits: String) -> String {
    let sign = if neg { "-" } else if v.plus { "+" } else if v.space { " " } else { "" };
    let have = sign.len() + digits.len();
    let w = v.width.unwrap_or(0).max(have) - have;
    match (v.minus, v.zero) {
        (true, _) => format!("{sign}{digits}{}", " ".repeat(w)),
        (_, true) => format!("{sign}{}{digits}", "0".repeat(w)),
        _ => format!("{}{sign}{digits}", " ".repeat(w)),
    }
}

fn append(out: &mut String, v: &Verb, args: &[Value]) -> Result<(), FnErr> {
    let Some(arg) = args.get(v.arg) else {
        return fail(format!("not enough arguments for {} at {}: need index {} but have {} total", go_quote(v.raw), v.offset, v.arg + 1, args.len()));
    };
    let bad_val = |m: &str| FnErr::arg(v.arg + 1, format!("unsupported value for {} at {}: {m}", go_quote(v.raw), v.offset));
    if v.mode != 'v' && arg.is_null() {
        return Err(bad_val("null value cannot be formatted"));
    }
    let conv = |t: &Type| arg.convert(t).map_err(|e| bad_val(&e));
    let text = match v.mode {
        'v' => pad(v, match &arg.v {
            V::Str(t) if !v.sharp => t.to_string(),
            V::Num(x) if !v.sharp => general(x, None, false),
            _ => arg.to_plain_json().compact(),
        }),
        't' => (if conv(&Type::Bool)?.as_bool() == Some(true) { "true" } else { "false" }).to_string(),
        's' | 'q' => {
            let sv = conv(&Type::Str)?;
            let mut t = s(&sv).to_string();
            if let Some(p) = v.prec.filter(|p| *p > 0) {
                t = t.graphemes(true).take(p).collect();
            }
            pad(v, if v.mode == 'q' { Json::Str(t).compact() } else { t })
        }
        'b' | 'd' | 'o' | 'x' | 'X' => {
            let x = n(&conv(&Type::Num)?).to_bigint().ok_or_else(|| bad_val("an integer is required"))?;
            let neg = x < BigInt::from(0);
            let (radix, prefix) = match v.mode { 'b' => (2, "0b"), 'o' => (8, "0"), 'd' => (10, ""), 'X' => (16, "0X"), _ => (16, "0x") };
            let mut d = x.magnitude().to_str_radix(radix);
            if v.mode == 'X' {
                d = d.to_uppercase();
            }
            if v.sharp {
                d = format!("{prefix}{d}");
            }
            pad_num(v, neg, d)
        }
        'e' | 'E' | 'f' | 'g' | 'G' => {
            let x = n(&conv(&Type::Num)?);
            let neg = x.signum() < 0;
            let abs = if neg { x.neg() } else { x };
            let t = match v.mode {
                'f' => fixed(&abs, v.prec.unwrap_or(6)),
                'e' | 'E' => scientific(&abs, v.prec.unwrap_or(6)),
                _ => general(&abs, v.prec, true),
            };
            pad_num(v, neg, if matches!(v.mode, 'E' | 'G') { t.to_uppercase() } else { t })
        }
        c => return Err(FnErr::arg(0, format!("unsupported format verb {} in {} at offset {}", format_args!("'{c}'"), go_quote(v.raw), v.offset))),
    };
    out.push_str(&text);
    Ok(())
}

/// Decimal digits of a non-negative number and the power of ten of the first.
fn decimal(x: &Num) -> (Vec<u8>, i64) {
    let t = x.to_string();
    let (i, f) = t.split_once('.').unwrap_or((&t, ""));
    let all = format!("{i}{f}");
    let lead = all.len() - all.trim_start_matches('0').len();
    let d: Vec<u8> = all[lead..].trim_end_matches('0').bytes().map(|b| b - b'0').collect();
    if d.is_empty() { (vec![0], 0) } else { (d, i.len() as i64 - lead as i64 - 1) }
}

/// Rounds to `keep` digits, half to even.
fn round_digits(d: &mut Vec<u8>, exp: &mut i64, keep: i64) {
    if keep < 0 {
        *d = vec![0];
        return;
    }
    let k = keep as usize;
    if d.len() <= k {
        return;
    }
    let up = d[k] > 5 || (d[k] == 5 && (d.len() > k + 1 || (k > 0 && d[k - 1] % 2 == 1)));
    d.truncate(k);
    if up {
        match d.iter().rposition(|x| *x < 9) {
            Some(p) => {
                d[p] += 1;
                d.truncate(p + 1);
            }
            None => {
                *d = vec![1];
                *exp += 1;
            }
        }
    }
    if d.is_empty() {
        d.push(0);
    }
}

fn fixed(x: &Num, prec: usize) -> String {
    let (mut d, mut e) = decimal(x);
    let keep = e + 1 + prec as i64;
    round_digits(&mut d, &mut e, keep);
    let at = |p: i64| (d.get((e - p) as usize).filter(|_| p <= e).copied().unwrap_or(0) + b'0') as char;
    let mut out: String = (0..=e.max(0)).rev().map(at).collect();
    if prec > 0 {
        out.push('.');
        out.extend((1..=prec as i64).map(|p| at(-p)));
    }
    out
}

fn scientific(x: &Num, prec: usize) -> String {
    let (mut d, mut e) = decimal(x);
    round_digits(&mut d, &mut e, prec as i64 + 1);
    d.resize(prec + 1, 0);
    let ds: String = d.iter().map(|x| (x + b'0') as char).collect();
    let frac = if prec > 0 { format!(".{}", &ds[1..]) } else { String::new() };
    format!("{}{frac}e{}{:02}", &ds[..1], if e < 0 { '-' } else { '+' }, e.abs())
}

fn general(x: &Num, prec: Option<usize>, verb: bool) -> String {
    let neg = x.signum() < 0;
    let abs = if neg { x.neg() } else { x.clone() };
    let (mut d, mut e) = decimal(&abs);
    if let Some(p) = prec {
        round_digits(&mut d, &mut e, p.max(1) as i64);
    }
    // With the shortest representation Go switches to exponents at 1e21.
    let limit = match prec {
        Some(p) => (p.max(1)).max(d.len()) as i64,
        None => if verb || d.len() > 21 { d.len().max(21) as i64 } else { 21 },
    };
    let out = if e < -4 || e >= limit {
        let ds: String = d.iter().map(|x| (x + b'0') as char).collect();
        let frac = if ds.len() > 1 { format!(".{}", &ds[1..]) } else { String::new() };
        format!("{}{frac}e{}{:02}", &ds[..1], if e < 0 { '-' } else { '+' }, e.abs())
    } else {
        let digit = |p: i64| (d.get((e - p) as usize).filter(|_| p <= e).copied().unwrap_or(0) + b'0') as char;
        let int: String = (0..=e.max(0)).rev().map(digit).collect();
        let places = d.len() as i64 - 1 - e;
        let frac: String = (1..=places).map(|p| digit(-p)).collect();
        if places > 0 { format!("{int}.{frac}") } else { int }
    };
    if neg { format!("-{out}") } else { out }
}

fn format_list(a: &[Value]) -> R {
    let args = &a[1..];
    if args.is_empty() {
        return Ok(strings([format(s(&a[0]), &[])?]));
    }
    let mut len: Option<(usize, usize)> = None;
    for (i, v) in args.iter().enumerate() {
        if !v.is_known() && (is_seq(v) || v.ty == Type::Dyn) {
            return Ok(Value::unknown(Type::list(Type::Str)));
        }
        if is_seq(v) && !v.is_null() {
            let l = v.seq().len();
            match len {
                Some((j, k)) if k != l => return bad(i + 1, format!("argument {} has length {l}, which is inconsistent with argument {} of length {k}", i + 1, j + 1)),
                Some(_) => {}
                None => len = Some((i, l)),
            }
        }
    }
    let mut out = Vec::new();
    for i in 0..len.map_or(1, |l| l.1) {
        let row: Vec<Value> = args.iter().map(|v| if is_seq(v) && !v.is_null() { v.seq()[i].clone() } else { v.clone() }).collect();
        if row.iter().any(|v| !v.wholly_known()) {
            out.push(Value::unknown(Type::Str).not_null());
            continue;
        }
        out.push(Value::str(format(s(&a[0]), &row).map_err(|e| FnErr::new(format!("error on format iteration {i}: {}", e.msg)))?));
    }
    Ok(Value::list(Type::Str, out))
}

// ---- Networks ----

fn mask(len: u32, bits: u32) -> u128 {
    let all = if bits == 32 { u32::MAX as u128 } else { u128::MAX };
    if len == 0 { 0 } else { all & (all << (bits - len)) }
}

fn show_ip(ip: u128, bits: u32) -> String {
    if bits == 32 { Ipv4Addr::from(ip as u32).to_string() } else { Ipv6Addr::from(ip).to_string() }
}

/// Network address, prefix length and address width. Like Terraform, leading
/// zeros in IPv4 octets are accepted for backward compatibility.
fn cidr(t: &str) -> Result<(u128, u32, u32), FnErr> {
    let invalid = || FnErr::arg(0, format!("invalid CIDR expression: invalid CIDR address: {t}"));
    let (addr, len) = t.split_once('/').ok_or_else(invalid)?;
    let fixed: Vec<&str> = addr.split('.').map(|o| match o.trim_start_matches('0') { "" => "0", x => x }).collect();
    let addr = if addr.contains(':') { addr.to_string() } else { fixed.join(".") };
    let ip: IpAddr = addr.parse().map_err(|_| invalid())?;
    let (ip, bits) = match ip {
        IpAddr::V4(i) => (u32::from(i) as u128, 32),
        IpAddr::V6(i) => (u128::from(i), 128),
    };
    let len: u32 = len.parse().ok().filter(|l| *l <= bits).ok_or_else(invalid)?;
    Ok((ip & mask(len, bits), len, bits))
}

fn subnet(ip: u128, len: u32, bits: u32, new: i64, num: &BigInt) -> Result<String, FnErr> {
    let total = len as i64 + new;
    if new < 0 || total > bits as i64 {
        return fail(format!("insufficient address space to extend prefix of {len} by {new}"));
    }
    let max = BigInt::from(1) << new as u64;
    let idx = if *num < BigInt::from(0) { &max + num } else { num.clone() };
    if idx < BigInt::from(0) || idx >= max {
        return fail(format!("prefix extension of {new} does not accommodate a subnet numbered {num}"));
    }
    let shift = bits - total as u32;
    let off = if shift >= 128 { 0 } else { u128::try_from(idx).unwrap_or(0) << shift };
    Ok(format!("{}/{total}", show_ip(ip | off, bits)))
}

fn cidr_subnets(a: &[Value]) -> R {
    let (ip, len, bits) = cidr(s(&a[0]))?;
    let mut at = BigInt::from(ip);
    let end = BigInt::from(ip) + (BigInt::from(1) << (bits - len));
    let mut out = Vec::new();
    for i in 1..a.len() {
        let new = int(a, i)?;
        if new < 1 {
            return bad(i, "must extend prefix by at least one bit");
        }
        let total = len as i64 + new;
        if total > bits as i64 {
            let family = if bits == 32 { "IPv4" } else { "IPv6" };
            return bad(i, format!("would extend prefix to {total} bits, which is too long for an {family} address"));
        }
        let size = BigInt::from(1) << (bits as i64 - total) as u64;
        // Subnets must start on a multiple of their own size.
        at = ((&at + &size - 1) / &size) * &size;
        if &at + &size > end {
            return bad(i, format!("not enough remaining address space for a subnet with a prefix of {total} bits"));
        }
        out.push(format!("{}/{total}", show_ip(u128::try_from(at.clone()).unwrap_or(0), bits)));
        at += size;
    }
    Ok(strings(out))
}

// ---- Time ----

pub struct Time {
    /// Seconds since the epoch, UTC.
    pub unix: i64,
    pub nanos: u32,
    /// Zone offset in seconds east of UTC.
    pub offset: i64,
}

pub fn now() -> i64 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_secs() as i64)
}

fn days_from_civil(y: i64, m: i64, d: i64) -> i64 {
    let y = if m <= 2 { y - 1 } else { y };
    let era = y.div_euclid(400);
    let yoe = y - era * 400;
    let doy = (153 * ((m + 9) % 12) + 2) / 5 + d - 1;
    era * 146097 + yoe * 365 + yoe / 4 - yoe / 100 + doy - 719468
}

/// Year, month, day, hour, minute, second and weekday (Sunday is zero).
fn civil(local: i64) -> [i64; 7] {
    let (days, secs) = (local.div_euclid(86400), local.rem_euclid(86400));
    let z = days + 719468;
    let era = z.div_euclid(146097);
    let doe = z - era * 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = yoe + era * 400 + i64::from(m <= 2);
    [y, m, doy - (153 * mp + 2) / 5 + 1, secs / 3600, secs / 60 % 60, secs % 60, (days + 4).rem_euclid(7)]
}

fn zone(off: i64, colon: bool) -> String {
    let c = if colon { ":" } else { "" };
    format!("{}{:02}{c}{:02}", if off < 0 { '-' } else { '+' }, off.abs() / 3600, off.abs() / 60 % 60)
}

pub fn show_time(unix: i64, off: i64) -> String {
    let [y, mo, d, h, mi, se, _] = civil(unix + off);
    let z = if off == 0 { "Z".into() } else { zone(off, true) };
    format!("{y:04}-{mo:02}-{d:02}T{h:02}:{mi:02}:{se:02}{z}")
}

pub fn rfc3339(unix: i64) -> String {
    show_time(unix, 0)
}

pub fn parse_time(t: &str) -> Result<Time, String> {
    let bad = |m: &str| format!("not a valid RFC3339 timestamp: {m}");
    let b = t.as_bytes();
    let num = |r: std::ops::Range<usize>| -> Option<i64> {
        t.get(r).filter(|x| x.bytes().all(|c| c.is_ascii_digit())).and_then(|x| x.parse().ok())
    };
    let sep = |i: usize, c: u8| b.get(i) == Some(&c);
    if t.is_empty() {
        return Err(bad("end of string before year"));
    }
    if num(0..4).is_none() {
        return Err(bad(&format!("cannot use {} as year", go_quote(t))));
    }
    if !(sep(4, b'-') && sep(7, b'-') && sep(10, b'T') && sep(13, b':') && sep(16, b':')) {
        return Err(bad("cannot use the given string as a date and time"));
    }
    let get = |r, what: &str| num(r).ok_or_else(|| bad(&format!("invalid {what}")));
    let (y, mo, d) = (get(0..4, "year")?, get(5..7, "month")?, get(8..10, "day")?);
    let (h, mi, se) = (get(11..13, "hour")?, get(14..16, "minute")?, get(17..19, "second")?);
    let leap = y % 4 == 0 && (y % 100 != 0 || y % 400 == 0);
    let days = [31, if leap { 29 } else { 28 }, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
    if !(1..=12).contains(&mo) || d < 1 || d > days[(mo - 1) as usize] || h > 23 || mi > 59 || se > 59 {
        return Err(bad("a date or time component is out of range"));
    }
    let mut i = 19;
    let mut nanos = 0;
    if sep(i, b'.') {
        let from = i + 1;
        i = from;
        while b.get(i).is_some_and(u8::is_ascii_digit) {
            i += 1;
        }
        if i == from {
            return Err(bad("missing fractional seconds"));
        }
        nanos = format!("{:0<9}", &t[from..i])[..9].parse().unwrap_or(0);
    }
    let offset = match b.get(i) {
        Some(b'Z') if b.len() == i + 1 => 0,
        Some(c @ (b'+' | b'-')) if b.len() == i + 6 && sep(i + 3, b':') => {
            let o = get(i + 1..i + 3, "UTC offset")? * 3600 + get(i + 4..i + 6, "UTC offset")? * 60;
            if *c == b'-' { -o } else { o }
        }
        _ => return Err(bad("missing or invalid UTC offset")),
    };
    Ok(Time { unix: days_from_civil(y, mo, d) * 86400 + h * 3600 + mi * 60 + se - offset, nanos, offset })
}

/// Go duration syntax such as `1h30m`, in nanoseconds.
pub fn parse_duration(t: &str) -> Result<i128, String> {
    let bad = || format!("time: invalid duration {}", go_quote(t));
    let (neg, mut r) = match t.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, t.strip_prefix('+').unwrap_or(t)),
    };
    if r == "0" {
        return Ok(0);
    }
    if r.is_empty() {
        return Err(bad());
    }
    let mut total = 0i128;
    while !r.is_empty() {
        let k = r.find(|c: char| !c.is_ascii_digit() && c != '.').ok_or_else(|| format!("time: missing unit in duration {}", go_quote(t)))?;
        let x = Num::parse(&r[..k]).ok_or_else(bad)?;
        let rest = &r[k..];
        let u = rest.find(|c: char| c.is_ascii_digit() || c == '.').unwrap_or(rest.len());
        let unit: i64 = match &rest[..u] {
            "ns" => 1,
            "us" | "µs" | "μs" => 1_000,
            "ms" => 1_000_000,
            "s" => 1_000_000_000,
            "m" => 60_000_000_000,
            "h" => 3_600_000_000_000,
            o => return Err(format!("time: unknown unit {} in duration {}", go_quote(o), go_quote(t))),
        };
        total += x.mul(&Num::Int(unit)).floor().to_i64().ok_or_else(bad)? as i128;
        r = &rest[u..];
    }
    Ok(if neg { -total } else { total })
}

fn format_date(f: &str, t: &Time) -> Result<String, FnErr> {
    const MONTHS: [&str; 12] = ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"];
    const DAYS: [&str; 7] = ["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"];
    let [y, mo, d, h, mi, se, wd] = civil(t.unix + t.offset);
    let h12 = if h % 12 == 0 { 12 } else { h % 12 };
    let (month, day) = (MONTHS[(mo - 1) as usize], DAYS[wd as usize]);
    let mut out = String::new();
    let mut r = f;
    while let Some(c) = r.chars().next() {
        if c == '\'' {
            let mut j = 1;
            loop {
                match r[j..].find('\'') {
                    None => return bad(0, "unterminated literal '"),
                    Some(k) => {
                        out.push_str(&r[j..j + k]);
                        j += k + 1;
                        if !r[j..].starts_with('\'') {
                            break;
                        }
                        out.push('\'');
                        j += 1;
                    }
                }
            }
            r = &r[j..];
            continue;
        }
        if !c.is_ascii_alphabetic() {
            out.push(c);
            r = &r[c.len_utf8()..];
            continue;
        }
        let len = r.len() - r.trim_start_matches(c).len();
        let tok = &r[..len];
        out.push_str(&match tok {
            "YY" => format!("{:02}", y % 100),
            "YYYY" => format!("{y:04}"),
            "M" => mo.to_string(),
            "MM" => format!("{mo:02}"),
            "MMM" => month[..3].into(),
            "MMMM" => month.into(),
            "D" => d.to_string(),
            "DD" => format!("{d:02}"),
            "EEE" => day[..3].into(),
            "EEEE" => day.into(),
            "h" => h.to_string(),
            "hh" => format!("{h:02}"),
            "H" => h12.to_string(),
            "HH" => format!("{h12:02}"),
            "AA" => (if h < 12 { "AM" } else { "PM" }).into(),
            "aa" => (if h < 12 { "am" } else { "pm" }).into(),
            "m" => mi.to_string(),
            "mm" => format!("{mi:02}"),
            "s" => se.to_string(),
            "ss" => format!("{se:02}"),
            "Z" if t.offset == 0 => "Z".into(),
            "Z" | "ZZZZZ" => zone(t.offset, true),
            "ZZZ" if t.offset == 0 => "UTC".into(),
            "ZZZ" | "ZZZZ" => zone(t.offset, false),
            _ => {
                let why = match c {
                    'Y' => "must have either two or four \"Y\" characters",
                    'M' => "must have between one and four \"M\" characters",
                    'D' => "must have either one or two \"D\" characters",
                    'E' => "must have either three or four \"E\" characters",
                    'h' => "must have either one or two \"h\" characters",
                    'H' => "must have either one or two \"H\" characters",
                    'A' | 'a' => "must have exactly two \"A\" characters",
                    'm' => "must have either one or two \"m\" characters",
                    's' => "must have either one or two \"s\" characters",
                    'Z' => "must have one, three, four or five \"Z\" characters",
                    _ => return bad(0, format!("invalid date format verb {}", go_quote(tok))),
                };
                return bad(0, format!("invalid date format verb {}: {why}", go_quote(tok)));
            }
        });
        r = &r[len..];
    }
    Ok(out)
}

// ---- Identifiers ----

fn show_uuid(b: &[u8; 16]) -> String {
    let h = hex(b);
    format!("{}-{}-{}-{}-{}", &h[..8], &h[8..12], &h[12..16], &h[16..20], &h[20..])
}

pub fn uuid4() -> Result<String, String> {
    let mut b = [0u8; 16];
    getrandom::getrandom(&mut b).map_err(|e| e.to_string())?;
    b[6] = b[6] & 0x0f | 0x40;
    b[8] = b[8] & 0x3f | 0x80;
    Ok(show_uuid(&b))
}

fn uuid5(ns: &str, name: &str) -> Result<String, FnErr> {
    let last = match ns {
        "dns" => 0x10u8,
        "url" => 0x11,
        "oid" => 0x12,
        "x500" => 0x14,
        _ => 0,
    };
    let ns_bytes: Vec<u8> = if last > 0 {
        let mut b = vec![0x6b, 0xa7, 0xb8, 0, 0x9d, 0xad, 0x11, 0xd1, 0x80, 0xb4, 0, 0xc0, 0x4f, 0xd4, 0x30, 0xc8];
        b[3] = last;
        b
    } else {
        let h: String = ns.chars().filter(|c| *c != '-').collect();
        let ok = ns.len() == 36 && h.len() == 32 && h.bytes().all(|c| c.is_ascii_hexdigit());
        if !ok {
            let why = if matches!(ns.len(), 32 | 36 | 38 | 41 | 45) { "invalid UUID format".to_string() } else { format!("invalid UUID length: {}", ns.len()) };
            return fail(format!("uuidv5() doesn't support namespace {ns} ({why})"));
        }
        (0..16).filter_map(|i| u8::from_str_radix(&h[i * 2..i * 2 + 2], 16).ok()).collect()
    };
    let d = sha1::Sha1::new().chain_update(ns_bytes).chain_update(name).finalize();
    let mut b = [0u8; 16];
    b.copy_from_slice(&d[..16]);
    b[6] = b[6] & 0x0f | 0x50;
    b[8] = b[8] & 0x3f | 0x80;
    Ok(show_uuid(&b))
}

fn parse_base62(t: &str, base: i64) -> Option<BigInt> {
    let (neg, d) = t.strip_prefix('-').map_or((false, t), |d| (true, d));
    let mut out = BigInt::from(0);
    for c in d.bytes() {
        let v = match c {
            b'0'..=b'9' => c - b'0',
            b'a'..=b'z' => c - b'a' + 10,
            b'A'..=b'Z' => c - b'A' + 36,
            _ => return None,
        } as i64;
        if v >= base {
            return None;
        }
        out = out * base + v;
    }
    (!d.is_empty()).then_some(if neg { -out } else { out })
}

// ---- Files ----

pub fn resolve(p: &str, e: &Env) -> PathBuf {
    let home = std::env::var(if cfg!(windows) { "USERPROFILE" } else { "HOME" });
    match (p.strip_prefix("~/"), home) {
        (Some(rest), Ok(h)) => Path::new(&h).join(rest),
        _ => e.base_dir.join(p),
    }
}

/// A path as the operating system was asked for it, which is how Go reports it.
fn shown_path(p: &str, e: &Env) -> String {
    native(&lexical_clean(&resolve(p, e).to_string_lossy()))
}

/// What Go says when a file cannot be opened or read.
fn os_failure(path: &Path, x: &std::io::Error) -> (&'static str, String) {
    if path.is_dir() {
        return ("read", if cfg!(windows) { "Incorrect function." } else { "is a directory" }.into());
    }
    let why = x.to_string();
    let why = why.split(" (os error").next().unwrap_or_default();
    let mut letters = why.chars();
    let why = match letters.next() {
        // Unix messages are lower case in Go and capitalized in Rust.
        Some(first) if !cfg!(windows) => first.to_lowercase().chain(letters).collect(),
        _ => why.to_string(),
    };
    ("open", why)
}

/// Contents for the functions that return them; errors blame the path argument.
pub fn read(p: &str, e: &Env) -> Result<Vec<u8>, FnErr> {
    let path = resolve(p, e);
    std::fs::read(&path).map_err(|x| {
        FnErr::arg(0, match x.kind() {
            std::io::ErrorKind::NotFound => format!("no file exists at {}; this function works only with files that are distributed as part of the configuration source code, so if this file will be created by a resource in this configuration you must instead obtain this result from an attribute of that resource", go_quote(p)),
            _ => {
                let (verb, why) = os_failure(&path, &x);
                match verb {
                    "read" => format!("failed to read file: read {}: {why}", shown_path(p, e)),
                    _ => format!("open {}: {why}", shown_path(p, e)),
                }
            }
        })
    })
}

/// Contents for the hashing functions, which report the system's own error.
fn read_to_hash(p: &str, e: &Env) -> Result<Vec<u8>, FnErr> {
    let path = resolve(p, e);
    std::fs::read(&path).map_err(|x| {
        let (verb, why) = os_failure(&path, &x);
        FnErr::new(format!("{verb} {}: {why}", shown_path(p, e)))
    })
}

/// A file that has to be text.
pub fn read_text(p: &str, e: &Env) -> Result<String, FnErr> {
    String::from_utf8(read(p, e)?).map_err(|_| FnErr::new(format!("contents of {} are not valid UTF-8; use the filebase64 function to obtain the Base64 encoded contents or the other file functions (e.g. filemd5, filesha256) to obtain file hashing results instead", go_quote(p))))
}

/// The separators of the host, as Go's `path/filepath` writes them.
fn native(p: &str) -> String {
    if cfg!(windows) { p.replace('/', "\\") } else { p.into() }
}

fn basename(p: &str) -> String {
    let p = if cfg!(windows) { p.replace('\\', "/") } else { p.into() };
    let t = p.trim_end_matches('/');
    match (p.is_empty(), t.is_empty()) {
        (true, _) => ".".into(),
        (_, true) => native("/"),
        _ => t.rsplit('/').next().unwrap_or(t).into(),
    }
}

fn dirname(p: &str) -> String {
    let p = if cfg!(windows) { p.replace('\\', "/") } else { p.into() };
    let Some(i) = p.rfind('/') else { return ".".into() };
    let mut out: Vec<&str> = Vec::new();
    for part in p[..i].split('/') {
        match part {
            "" | "." => {}
            ".." if out.last().is_some_and(|x| *x != "..") => {
                out.pop();
            }
            ".." if p.starts_with('/') => {}
            x => out.push(x),
        }
    }
    let root = if p.starts_with('/') { "/" } else { "" };
    match out.is_empty() {
        true if root.is_empty() => ".".into(),
        // A drive letter alone names its root.
        false if cfg!(windows) && root.is_empty() && out.len() == 1 && out[0].ends_with(':') => format!("{}\\", out[0]),
        _ => native(&format!("{root}{}", out.join("/"))),
    }
}

fn list_files(dir: &Path, prefix: String, out: &mut Vec<String>) -> std::io::Result<()> {
    let entries = match std::fs::read_dir(dir) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        r => r?,
    };
    for e in entries {
        let e = e?;
        let name = format!("{prefix}{}", e.file_name().to_string_lossy());
        // Directory symlinks are not followed, which also rules out loops.
        if e.file_type()?.is_dir() {
            list_files(&e.path(), name + "/", out)?;
        } else if std::fs::metadata(e.path()).is_ok_and(|m| m.is_file()) {
            out.push(name);
        }
    }
    Ok(())
}

fn glob_regex(p: &str) -> Result<regex::Regex, FnErr> {
    let mut re = String::from("^(?s:");
    let c: Vec<char> = p.chars().collect();
    let (mut i, mut depth) = (0, 0);
    while i < c.len() {
        match c[i] {
            '*' if c.get(i + 1) == Some(&'*') => {
                i += 1;
                if c.get(i + 1) == Some(&'/') {
                    i += 1;
                    re.push_str("(?:[^/]+/)*");
                } else {
                    re.push_str(".*");
                }
            }
            '*' => re.push_str("[^/]*"),
            '?' => re.push_str("[^/]"),
            '[' => re.push('['),
            ']' => re.push(']'),
            '{' => {
                depth += 1;
                re.push_str("(?:");
            }
            '}' if depth > 0 => {
                depth -= 1;
                re.push(')');
            }
            ',' if depth > 0 => re.push('|'),
            '\\' if i + 1 < c.len() => {
                i += 1;
                re.push_str(&regex::escape(&c[i].to_string()));
            }
            x => re.push_str(&regex::escape(&x.to_string())),
        }
        i += 1;
    }
    re.push_str(")$");
    regex::Regex::new(&re).map_err(|_| FnErr::arg(1, format!("failed to glob pattern ({p}): syntax error in pattern")))
}

fn csv_decode(t: &str) -> R {
    let mut rows: Vec<Vec<String>> = Vec::new();
    let mut c = t.chars().peekable();
    while c.peek().is_some() {
        let mut row = Vec::new();
        loop {
            let mut f = String::new();
            if c.next_if_eq(&'"').is_some() {
                loop {
                    match c.next() {
                        Some('"') if c.next_if_eq(&'"').is_some() => f.push('"'),
                        Some('"') => break,
                        Some(x) => f.push(x),
                        None => return fail(format!("CSV parse error on line {}: extraneous or missing \" in quoted-field", rows.len() + 1)),
                    }
                }
            } else {
                while let Some(x) = c.next_if(|x| !matches!(x, ',' | '\n' | '\r')) {
                    if x == '"' {
                        return fail(format!("CSV parse error on line {}: bare \" in non-quoted field", rows.len() + 1));
                    }
                    f.push(x);
                }
            }
            row.push(f);
            if c.next_if_eq(&',').is_none() {
                break;
            }
        }
        c.next_if_eq(&'\r');
        if c.peek().is_some() && c.next_if_eq(&'\n').is_none() {
            return fail(format!("CSV parse error on line {}: extraneous or missing \" in quoted-field", rows.len() + 1));
        }
        if row.len() > 1 || !row[0].is_empty() {
            rows.push(row);
        }
    }
    let Some(head) = rows.first().cloned() else { return fail("missing header line") };
    for (i, h) in head.iter().enumerate() {
        if head[..i].contains(h) {
            return fail(format!("duplicate column name {}", go_quote(h)));
        }
    }
    let ety = Type::object(head.iter().map(|h| (Str::from(h.as_str()), Type::Str)).collect());
    let mut out = Vec::new();
    for (i, r) in rows[1..].iter().enumerate() {
        if r.len() != head.len() {
            return fail(format!("CSV parse error on line {}: wrong number of fields", i + 2));
        }
        out.push(Value::object(head.iter().map(|h| h.as_str().into()).zip(r.iter().map(Value::str)).collect()));
    }
    Ok(Value::list(ety, out))
}

/// Type constraint syntax, as printed by `type()` in the console.
pub fn type_expr(t: &Type, level: usize) -> String {
    let pad = "    ".repeat(level + 1);
    match t {
        Type::List(e) => format!("list({})", type_expr(e, level)),
        Type::Set(e) => format!("set({})", type_expr(e, level)),
        Type::Map(e) => format!("map({})", type_expr(e, level)),
        Type::Tuple(ts) if ts.is_empty() => "tuple([])".into(),
        Type::Tuple(ts) => {
            let items: String = ts.iter().map(|t| format!("{pad}{},\n", type_expr(t, level + 1))).collect();
            format!("tuple([\n{items}{}])", "    ".repeat(level))
        }
        Type::Object(o) if o.attrs.is_empty() => "object({})".into(),
        Type::Object(o) => {
            let items: String = o.attrs.iter().map(|(k, t)| format!("{pad}{k}: {},\n", type_expr(t, level + 1))).collect();
            format!("object({{\n{items}{}}})", "    ".repeat(level))
        }
        t => t.friendly(),
    }
}

/// Looks up an element the way index syntax does; shared with splat callers.
pub fn get(c: &Value, k: &Value) -> Option<Value> {
    index(c, k, Range::default()).ok()
}

pub fn pairs(v: &Value) -> Vec<(Value, Value)> {
    iterate(v).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::{eval, Scope};
    use crate::hcl::{add_source, parse_expr, Step, SynErr};

    struct Fns(Env);

    impl Scope for Fns {
        fn resolve(&self, root: &Str, _: &[Step], r: Range) -> Result<(Value, usize), SynErr> {
            match &**root {
                "unk" => Ok((Value::unknown(Type::Str), 0)),
                "sec" => Ok((Value::str("x").marked(SENSITIVE), 0)),
                _ => Err(SynErr { summary: "undeclared".into(), detail: root.to_string(), range: r }),
            }
        }
        fn call(&self, name: &str, args: &[Value]) -> R {
            call(name, args, &self.0)
        }
    }

    fn run(src: &str) -> Result<Value, SynErr> {
        let env = Env { base_dir: ".".into(), plan_time: 0, pure_only: true };
        eval(&parse_expr(add_source("f", src)).unwrap(), &Fns(env))
    }

    #[test]
    fn documented_examples() {
        for (src, want) in [
            (r#"join(",", ["a", "b"], ["c"])"#, r#""a,b,c""#),
            (r#"split(",", "a,b")"#, r#"["a","b"]"#),
            (r#"format("%05d|%-4s|%.2f|%x|%q|%v", 42, "ab", 3.14159, 255, "hi", [1])"#, r#""00042|ab  |3.14|ff|\"hi\"|[1]""#),
            (r#"formatlist("%s-%s", ["a", "b"], "z")"#, r#"["a-z","b-z"]"#),
            (r#"cidrsubnet("10.0.0.0/16", 8, 2)"#, r#""10.0.2.0/24""#),
            (r#"cidrsubnet("2001:db8::/32", 16, 3)"#, r#""2001:db8:3::/48""#),
            (r#"cidrhost("10.0.0.0/24", -2)"#, r#""10.0.0.254""#),
            (r#"cidrsubnets("10.1.0.0/16", 4, 4, 8, 4)"#, r#"["10.1.0.0/20","10.1.16.0/20","10.1.32.0/24","10.1.48.0/20"]"#),
            (r#"cidrnetmask("172.16.0.0/12")"#, r#""255.240.0.0""#),
            (r#"merge({a = 1}, {a = 2, b = 3})"#, r#"{"a":2,"b":3}"#),
            (r#"flatten([["a", "b"], [], [["c"]]])"#, r#"["a","b","c"]"#),
            (r#"element(["a", "b", "c"], 4)"#, r#""b""#),
            (r#"lookup({a = "x"}, "b", "d")"#, r#""d""#),
            (r#"coalesce("", null, "z")"#, r#""z""#),
            (r#"distinct(["a", "b", "a"])"#, r#"["a","b"]"#),
            (r#"chunklist(["a", "b", "c"], 2)"#, r#"[["a","b"],["c"]]"#),
            (r#"setproduct(["a", "b"], [1, 2])"#, r#"[["a",1],["a",2],["b",1],["b",2]]"#),
            (r#"setsubtract(["a", "b"], ["b"])"#, r#"["a"]"#),
            (r#"range(1, 8, 3)"#, "[1,4,7]"),
            (r#"regex("(\\d+)-(\\w+)", "x 12-ab")"#, r#"["12","ab"]"#),
            (r#"regexall("[a-z]+", "1a2bc")"#, r#"["a","bc"]"#),
            (r#"replace("hello", "/l+/", "L")"#, r#""heLo""#),
            (r#"substr("hello", -3, 2)"#, r#""ll""#),
            (r#"title("hello world")"#, r#""Hello World""#),
            (r#"zipmap(["a", "b"], [1, 2])"#, r#"{"a":1,"b":2}"#),
            (r#"transpose({a = ["1", "2"], b = ["2"]})"#, r#"{"1":["a"],"2":["a","b"]}"#),
            (r#"csvdecode("a,b\n1,\"x,y\"\n")"#, r#"[{"a":"1","b":"x,y"}]"#),
            (r#"jsondecode("{\"a\":[1,null]}")"#, r#"{"a":[1,null]}"#),
            (r#"md5("a")"#, r#""0cc175b9c0f1b6a831c399e269772661""#),
            (r#"base64sha256("a")"#, r#""ypeBEsobvcr6wjGzmiPcTaeG7/gUfE5yuYB3ha/uSLs=""#),
            (r#"uuidv5("dns", "www.terraform.io")"#, r#""a5008fae-b28c-5ba5-96cd-82b4c53552d6""#),
            (r#"formatdate("EEEE, DD-MMM-YY hh:mm:ss ZZZ", "2018-01-02T23:12:01Z")"#, r#""Tuesday, 02-Jan-18 23:12:01 UTC""#),
            (r#"formatdate("H 'o''clock' AA", "2018-01-02T23:12:01-08:00")"#, r#""11 o'clock PM""#),
            (r#"timeadd("2017-11-22T00:00:00Z", "-10m")"#, r#""2017-11-21T23:50:00Z""#),
            (r#"timecmp("2017-11-22T01:00:00+01:00", "2017-11-22T00:00:00Z")"#, "0"),
            // Paths come back with the separators of the host.
            (r#"dirname("a/b/c.txt")"#, if cfg!(windows) { r#""a\\b""# } else { r#""a/b""# }),
            (r#"basename("a/b/c.txt")"#, r#""c.txt""#),
            (r#"parseint("-ff", 16)"#, "-255"),
            (r#"urlencode("a b&c")"#, r#""a+b%26c""#),
            (r#"sum([0.1, 0.2])"#, "0.3"),
            (r#"max([5, 12, 9]...)"#, "12"),
            (r#"pow(2, 10)"#, "1024"),
            (r#"toset(["b", "a", "b"])"#, r#"["a","b"]"#),
            (r#"one([])"#, "null"),
            (r#"strrev("abc")"#, r#""cba""#),
            (r#"indent(2, "a\nb")"#, r#""a\n  b""#),
            (r#"trim("?!hi?!", "!?")"#, r#""hi""#),
            (r#"alltrue([])"#, "true"),
            (r#"length("héé")"#, "3"),
        ] {
            let v = run(src).unwrap_or_else(|e| panic!("{src}: {}: {}", e.summary, e.detail));
            assert_eq!(v.to_plain_json().compact(), want, "{src}");
        }
    }

    #[test]
    fn unknown_null_and_marks_are_handled_centrally() {
        assert!(!run("upper(unk)").unwrap().is_known());
        assert!(!run("timestamp()").unwrap().is_known());
        assert_eq!(run("upper(sec)").unwrap().marks, SENSITIVE);
        assert_eq!(run("nonsensitive(sec)").unwrap().marks, 0);
        assert_eq!(run("length([sec])").unwrap().marks, 0);
        assert!(run("upper(null)").unwrap_err().detail.contains("must not be null"));
    }

    #[test]
    fn bad_arguments_are_errors() {
        for src in [
            "nosuch()", "upper()", "upper(\"a\", \"b\")", "element([], 0)", "cidrhost(\"10.0.0.0/33\", 1)",
            "cidrsubnet(\"10.0.0.0/30\", 8, 1)", "range(1, 5, 0)", "format(\"%d\", \"x\")", "format(\"%s\")",
            "format(\"a\", 1)", "regex(\"(\", \"a\")", "jsondecode(\"{\")", "tonumber(\"x\")",
            "timeadd(\"2017-13-01T00:00:00Z\", \"1h\")", "parseint(\"9\", 8)", "file(\"no/such/file\")",
        ] {
            assert!(run(src).is_err(), "{src}");
        }
    }
}
