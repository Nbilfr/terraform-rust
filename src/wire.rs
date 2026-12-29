//! Wire formats of the provider protocol: protobuf messages and the msgpack
//! encoding of typed values.

use crate::json::Json;
use crate::num::Num;
use crate::refine::Refine;
use crate::value::{Str, Type, Value, V};
use std::collections::BTreeMap;
use std::sync::Arc;

// ---- Protobuf ----

/// Builds a protobuf message. Empty scalar fields are omitted, as in proto3.
#[derive(Default, Clone)]
pub struct Msg(pub Vec<u8>);

impl Msg {
    pub fn new() -> Msg {
        Msg::default()
    }

    fn varint(&mut self, mut v: u64) {
        while v >= 0x80 {
            self.0.push(v as u8 | 0x80);
            v >>= 7;
        }
        self.0.push(v as u8);
    }

    pub fn int(mut self, field: u32, v: i64) -> Msg {
        if v != 0 {
            self.varint((field as u64) << 3);
            self.varint(v as u64);
        }
        self
    }

    pub fn bytes(self, field: u32, v: &[u8]) -> Msg {
        if v.is_empty() { self } else { self.msg(field, v) }
    }

    pub fn str(self, field: u32, v: &str) -> Msg {
        self.bytes(field, v.as_bytes())
    }

    /// Embeds a message, which unlike a scalar is written even when empty.
    pub fn msg(mut self, field: u32, v: &[u8]) -> Msg {
        self.varint((field as u64) << 3 | 2);
        self.varint(v.len() as u64);
        self.0.extend_from_slice(v);
        self
    }

    /// A `DynamicValue` holding msgpack.
    pub fn value(self, field: u32, v: &Value, ty: &Type) -> Msg {
        self.msg(field, &Msg::new().bytes(1, &pack(v, ty)).0)
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Field<'a> {
    Int(u64),
    Bytes(&'a [u8]),
}

impl<'a> Field<'a> {
    pub fn bytes(self) -> &'a [u8] {
        match self {
            Field::Bytes(b) => b,
            _ => &[],
        }
    }

    pub fn str(self) -> &'a str {
        std::str::from_utf8(self.bytes()).unwrap_or("")
    }

    pub fn int(self) -> i64 {
        match self {
            Field::Int(i) => i as i64,
            _ => 0,
        }
    }
}

/// Iterates the fields of a message without copying; malformed input ends it.
pub struct Fields<'a>(pub &'a [u8]);

impl<'a> Fields<'a> {
    fn varint(&mut self) -> Option<u64> {
        let mut out = 0u64;
        for shift in (0..64).step_by(7) {
            let (b, rest) = self.0.split_first()?;
            self.0 = rest;
            out |= ((b & 0x7f) as u64) << shift;
            if b & 0x80 == 0 {
                return Some(out);
            }
        }
        None
    }

    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (a, b) = self.0.split_at_checked(n)?;
        self.0 = b;
        Some(a)
    }
}

impl<'a> Iterator for Fields<'a> {
    type Item = (u32, Field<'a>);

    fn next(&mut self) -> Option<Self::Item> {
        if self.0.is_empty() {
            return None;
        }
        let tag = self.varint()?;
        let f = match tag & 7 {
            0 => Field::Int(self.varint()?),
            1 => Field::Int(u64::from_le_bytes(self.take(8)?.try_into().ok()?)),
            2 => {
                let n = usize::try_from(self.varint()?).ok()?;
                Field::Bytes(self.take(n)?)
            }
            5 => Field::Int(u32::from_le_bytes(self.take(4)?.try_into().ok()?) as u64),
            _ => return None,
        };
        Some(((tag >> 3) as u32, f))
    }
}

pub fn field(msg: &[u8], num: u32) -> Option<Field<'_>> {
    Fields(msg).filter(|(n, _)| *n == num).last().map(|(_, f)| f)
}

// ---- Msgpack ----

pub fn pack(v: &Value, ty: &Type) -> Vec<u8> {
    let mut out = Vec::new();
    pack_into(v, ty, &mut out);
    out
}

fn head(out: &mut Vec<u8>, n: usize, fix: u8, fix_max: usize, b8: Option<u8>, b16: u8) {
    if n <= fix_max {
        out.push(fix | n as u8);
    } else if let (Some(b), true) = (b8, n < 256) {
        out.extend([b, n as u8]);
    } else if n < 65536 {
        out.push(b16);
        out.extend((n as u16).to_be_bytes());
    } else {
        out.push(b16 + 1);
        out.extend((n as u32).to_be_bytes());
    }
}

fn pack_str(s: &str, out: &mut Vec<u8>) {
    head(out, s.len(), 0xa0, 31, Some(0xd9), 0xda);
    out.extend_from_slice(s.as_bytes());
}

fn pack_int(i: i64, out: &mut Vec<u8>) {
    match i {
        0..=127 => out.push(i as u8),
        -32..=-1 => out.push(i as i8 as u8),
        128..=0xff => out.extend([0xcc, i as u8]),
        0x100..=0xffff => {
            out.push(0xcd);
            out.extend((i as u16).to_be_bytes());
        }
        0x1_0000..=0xffff_ffff => {
            out.push(0xce);
            out.extend((i as u32).to_be_bytes());
        }
        _ => {
            out.push(if i > 0 { 0xcf } else { 0xd3 });
            out.extend(i.to_be_bytes());
        }
    }
}

fn pack_into(v: &Value, ty: &Type, out: &mut Vec<u8>) {
    if *ty == Type::Dyn && v.ty != Type::Dyn {
        out.push(0x92);
        let t = v.ty.to_json().compact();
        head(out, t.len(), 0, 0, Some(0xc4), 0xc5);
        out.extend_from_slice(t.as_bytes());
        return pack_into(v, &v.ty, out);
    }
    match &v.v {
        V::Unknown(r) => pack_unknown(r.as_deref().filter(|_| v.ty != Type::Dyn), &v.ty, out),
        V::Null => out.push(0xc0),
        V::Bool(b) => out.push(if *b { 0xc3 } else { 0xc2 }),
        V::Str(s) => pack_str(s, out),
        V::Num(Num::Int(i)) => pack_int(*i, out),
        V::Num(n) => {
            let f = n.to_f64();
            // Anything a double cannot hold exactly travels as a string.
            if Num::from_f64(f).as_ref() == Some(n) {
                out.push(0xcb);
                out.extend(f.to_be_bytes());
            } else {
                pack_str(&n.to_string(), out);
            }
        }
        V::Seq(s) => {
            head(out, s.len(), 0x90, 15, None, 0xdc);
            for (i, e) in s.iter().enumerate() {
                let t = match ty {
                    Type::Tuple(ts) => ts.get(i),
                    _ => ty.elem(),
                };
                pack_into(e, t.unwrap_or(&e.ty), out);
            }
        }
        V::Map(m) => {
            head(out, m.len(), 0x80, 15, None, 0xde);
            for (k, e) in m.iter() {
                pack_str(k, out);
                let t = match ty {
                    Type::Object(o) => o.attrs.get(k),
                    _ => ty.elem(),
                };
                pack_into(e, t.unwrap_or(&e.ty), out);
            }
        }
    }
}

/// An unknown value, along with what is known about it already.
fn pack_unknown(r: Option<&Refine>, ty: &Type, out: &mut Vec<u8>) {
    let (mut n, mut body) = (0u8, Vec::new());
    if let Some(r) = r {
        if r.sure() {
            n += 1;
            body.extend([1, 0xc2]);
        }
        match ty {
            Type::Num => {
                for (key, bound) in [(3, &r.min), (4, &r.max)] {
                    if let Some((x, inclusive)) = bound {
                        n += 1;
                        body.extend([key, 0x92]);
                        pack_into(&Value::num(x.clone()), &Type::Num, &mut body);
                        body.push(if *inclusive { 0xc3 } else { 0xc2 });
                    }
                }
            }
            Type::Str if !r.prefix.is_empty() => {
                n += 1;
                body.push(2);
                if r.prefix.len() > 256 {
                    let cut = (0..=255).rev().find(|i| r.prefix.is_char_boundary(*i)).unwrap_or(0);
                    pack_str(&crate::refine::safe_prefix(&r.prefix[..cut]), &mut body);
                } else {
                    pack_str(&r.prefix, &mut body);
                }
            }
            Type::List(_) | Type::Set(_) | Type::Map(_) => {
                for (key, len, open) in [(5, r.len.0, 0), (6, r.len.1, i64::MAX)] {
                    if len != open {
                        n += 1;
                        body.push(key);
                        pack_int(len, &mut body);
                    }
                }
            }
            _ => {}
        }
    }
    if n == 0 {
        return out.extend([0xd4, 0, 0]);
    }
    match body.len() + 1 {
        2 => out.push(0xd5),
        4 => out.push(0xd6),
        8 => out.push(0xd7),
        16 => out.push(0xd8),
        l if l < 256 => out.extend([0xc7, l as u8]),
        l => {
            out.push(0xc8);
            out.extend((l as u16).to_be_bytes());
        }
    }
    out.extend([0x0c, 0x80 | n]);
    out.extend(body);
}

struct Unpack<'a>(&'a [u8]);

enum Tok<'a> {
    Nil,
    Bool(bool),
    Num(Num),
    Str(&'a [u8]),
    Arr(usize),
    Map(usize),
    Ext(u8, &'a [u8]),
}

impl<'a> Unpack<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let (a, b) = self.0.split_at_checked(n).ok_or("unexpected end of msgpack data")?;
        self.0 = b;
        Ok(a)
    }

    fn uint(&mut self, n: usize) -> Result<u64, String> {
        Ok(self.take(n)?.iter().fold(0, |a, b| a << 8 | *b as u64))
    }

    fn len(&mut self, n: usize) -> Result<usize, String> {
        Ok(self.uint(n)? as usize)
    }

    fn tok(&mut self) -> Result<Tok<'a>, String> {
        let b = self.take(1)?[0];
        let ext = |s: &mut Self, n: usize| s.take(n + 1).map(|b| Tok::Ext(b[0], &b[1..]));
        Ok(match b {
            0..=0x7f => Tok::Num(Num::Int(b as i64)),
            0xe0..=0xff => Tok::Num(Num::Int(b as i8 as i64)),
            0x80..=0x8f => Tok::Map((b & 15) as usize),
            0x90..=0x9f => Tok::Arr((b & 15) as usize),
            0xa0..=0xbf => Tok::Str(self.take((b & 31) as usize)?),
            0xc0 => Tok::Nil,
            0xc2 | 0xc3 => Tok::Bool(b == 0xc3),
            0xc4 | 0xd9 => { let n = self.len(1)?; Tok::Str(self.take(n)?) }
            0xc5 | 0xda => { let n = self.len(2)?; Tok::Str(self.take(n)?) }
            0xc6 | 0xdb => { let n = self.len(4)?; Tok::Str(self.take(n)?) }
            0xc7 => { let n = self.len(1)?; ext(self, n)? }
            0xc8 => { let n = self.len(2)?; ext(self, n)? }
            0xc9 => { let n = self.len(4)?; ext(self, n)? }
            0xca => {
                let f = f32::from_bits(self.uint(4)? as u32);
                Tok::Num(Num::from_f64(f as f64).ok_or("number is not finite")?)
            }
            0xcb => Tok::Num(Num::from_f64(f64::from_bits(self.uint(8)?)).ok_or("number is not finite")?),
            0xcc..=0xcf => {
                let u = self.uint(1 << (b - 0xcc))?;
                Tok::Num(i64::try_from(u).map(Num::Int).unwrap_or_else(|_| Num::from_bigint(u.into())))
            }
            0xd0 => Tok::Num(Num::Int(self.uint(1)? as u8 as i8 as i64)),
            0xd1 => Tok::Num(Num::Int(self.uint(2)? as u16 as i16 as i64)),
            0xd2 => Tok::Num(Num::Int(self.uint(4)? as u32 as i32 as i64)),
            0xd3 => Tok::Num(Num::Int(self.uint(8)? as i64)),
            0xd4..=0xd8 => ext(self, 1 << (b - 0xd4))?,
            0xdc => Tok::Arr(self.len(2)?),
            0xdd => Tok::Arr(self.len(4)?),
            0xde => Tok::Map(self.len(2)?),
            0xdf => Tok::Map(self.len(4)?),
            0xc1 => return Err("invalid msgpack byte".into()),
        })
    }

    fn text(b: &[u8]) -> Result<&str, String> {
        std::str::from_utf8(b).map_err(|_| "string is not valid UTF-8".into())
    }

    fn unknown(kind: u8, body: &[u8], ty: &Type) -> Result<Value, String> {
        if body.len() <= 1 {
            return Ok(Value::unknown(ty.clone()));
        }
        if kind != 0x0c {
            return Err(format!("unsupported extension type 0x{kind:02x} with len {}", body.len()));
        }
        if body.len() > 1024 {
            return Err("oversize unknown value refinement".into());
        }
        let bad = |what: &str| Err(format!("failed to decode msgpack extension body: {what}"));
        let mut u = Unpack(body);
        let Ok(Tok::Map(n)) = u.tok() else { return bad("not a map") };
        if *ty == Type::Dyn {
            return Ok(Value::unknown(Type::Dyn));
        }
        let mut r = Refine::default();
        for _ in 0..n {
            let Ok(Tok::Num(Num::Int(key))) = u.tok() else { return bad("non-integer key in map") };
            match key {
                1 => match u.tok() {
                    Ok(Tok::Bool(null)) => r.null = Some(null),
                    _ => return bad("null refinement is not boolean"),
                },
                2 if *ty != Type::Str => return bad("string prefix refinement for non-string type"),
                2 => match u.tok() {
                    Ok(Tok::Str(s)) => match std::str::from_utf8(s) {
                        Ok(s) => drop(r.full_prefix(s)),
                        Err(_) => return bad("string prefix refinement is not valid UTF-8"),
                    },
                    _ => return bad("string prefix refinement is not string"),
                },
                3 | 4 if *ty != Type::Num => return bad("numeric bound refinement for non-number type"),
                3 | 4 => {
                    let pair = Type::Tuple(Arc::new(vec![Type::Num, Type::Bool]));
                    let v = u.value(&pair, 0).ok();
                    let v = v.as_ref().map_or(&[][..], |v| v.seq());
                    let (Some(x), Some(inc)) = (v.first().and_then(Value::as_num), v.get(1).and_then(Value::as_bool)) else {
                        return bad("length bound refinement must be [number, bool] array");
                    };
                    let b = Some((x.clone(), inc));
                    if key == 3 { r.lower(b) } else { r.upper(b) };
                }
                5 | 6 if ty.elem().is_none() => return bad("length lower bound refinement for non-collection type"),
                5 | 6 => match u.tok() {
                    Ok(Tok::Num(Num::Int(n))) if key == 5 => drop(r.length(n, i64::MAX)),
                    Ok(Tok::Num(Num::Int(n))) => drop(r.length(0, n)),
                    _ => return bad("length bound refinement must be integer or [integer, bool] array"),
                },
                // Newer refinements than these cannot be skipped safely.
                _ => break,
            }
        }
        Ok(Value::unknown(ty.clone()).refine(|x| *x = r))
    }

    fn implied(&mut self, depth: usize) -> Result<Value, String> {
        if depth > 256 {
            return Err("value is nested too deeply".into());
        }
        Ok(match self.tok()? {
            Tok::Nil => Value::null(Type::Dyn),
            Tok::Ext(..) => Value::unknown(Type::Dyn),
            Tok::Bool(b) => Value::bool(b),
            Tok::Num(n) => Value::num(n),
            Tok::Str(s) => Value::str(Self::text(s)?),
            Tok::Arr(n) => Value::tuple((0..n).map(|_| self.implied(depth + 1)).collect::<Result<_, _>>()?),
            Tok::Map(n) => {
                let mut m: BTreeMap<Str, Value> = BTreeMap::new();
                for _ in 0..n {
                    let Tok::Str(k) = self.tok()? else { return Err("map key must be a string".into()) };
                    m.insert(Self::text(k)?.into(), self.implied(depth + 1)?);
                }
                Value::object(m)
            }
        })
    }

    fn value(&mut self, ty: &Type, depth: usize) -> Result<Value, String> {
        if depth > 256 {
            return Err("value is nested too deeply".into());
        }
        let bad = || Err(format!("{} is required", ty.friendly()));
        let tok = self.tok()?;
        Ok(match (tok, ty) {
            (Tok::Nil, _) => Value::null(ty.clone()),
            (Tok::Ext(kind, body), _) => Self::unknown(kind, body, ty)?,
            (Tok::Arr(2), Type::Dyn) => {
                let Tok::Str(t) = self.tok()? else { return bad() };
                let t = Type::from_json(&Json::parse(Self::text(t)?)?)?;
                self.value(&t, depth + 1)?
            }
            (Tok::Bool(b), Type::Bool) => Value::bool(b),
            (Tok::Num(n), Type::Num) => Value::num(n),
            (Tok::Str(s), Type::Num) => Value::num(Num::parse(Self::text(s)?).ok_or("a number is required")?),
            (Tok::Str(s), Type::Str) => Value::str(Self::text(s)?),
            (Tok::Arr(n), Type::List(t) | Type::Set(t)) => {
                // Capacity is not trusted from the input.
                let mut out = Vec::with_capacity(n.min(self.0.len()));
                for _ in 0..n {
                    out.push(self.value(t, depth + 1)?);
                }
                match ty {
                    Type::Set(_) => Value::set((**t).clone(), out),
                    _ => Value::new(ty.clone(), V::Seq(Arc::new(out))),
                }
            }
            (Tok::Arr(n), Type::Tuple(ts)) if n == ts.len() => {
                Value::tuple(ts.iter().map(|t| self.value(t, depth + 1)).collect::<Result<_, _>>()?)
            }
            (Tok::Map(n), Type::Map(t)) => {
                let mut m: BTreeMap<Str, Value> = BTreeMap::new();
                for _ in 0..n {
                    let Tok::Str(k) = self.tok()? else { return bad() };
                    m.insert(Self::text(k)?.into(), self.value(t, depth + 1)?);
                }
                Value::new(ty.clone(), V::Map(Arc::new(m)))
            }
            (Tok::Map(n), Type::Object(o)) => {
                let mut m: BTreeMap<Str, Value> = BTreeMap::new();
                for _ in 0..n {
                    let Tok::Str(k) = self.tok()? else { return bad() };
                    let k = Self::text(k)?;
                    let Some((k, t)) = o.attrs.get_key_value(k) else {
                        return Err(format!("unsupported attribute {k:?}"));
                    };
                    m.insert(k.clone(), self.value(t, depth + 1).map_err(|e| format!(".{k}: {e}"))?);
                }
                if m.len() != o.attrs.len() {
                    return Err("object is missing required attributes".into());
                }
                Value::object(m)
            }
            _ => return bad(),
        })
    }
}

pub fn unpack(b: &[u8], ty: &Type) -> Result<Value, String> {
    let mut u = Unpack(b);
    let v = u.value(ty, 0)?;
    if u.0.is_empty() { Ok(v) } else { Err("extra bytes after msgpack value".into()) }
}

/// Decodes msgpack that no type is known for, taking the one it implies.
pub fn unpack_implied(b: &[u8]) -> Result<Value, String> {
    let mut u = Unpack(b);
    let v = u.implied(0)?;
    if u.0.is_empty() { Ok(v) } else { Err("extra bytes after msgpack value".into()) }
}

/// Decodes a `DynamicValue` message, which may hold msgpack or JSON.
pub fn dynamic_value(msg: &[u8], ty: &Type) -> Result<Value, String> {
    match (field(msg, 1), field(msg, 2)) {
        (Some(m), _) if !m.bytes().is_empty() => unpack(m.bytes(), ty),
        (_, Some(j)) if !j.bytes().is_empty() => Value::from_json(&Json::parse(j.str())?, ty),
        _ => Ok(Value::null(ty.clone())),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn protobuf_round_trips_and_survives_garbage() {
        let m = Msg::new().str(1, "héllo").int(2, 300).msg(3, &[]).int(4, -1);
        let f: Vec<_> = Fields(&m.0).collect();
        assert_eq!((f[0].1.str(), f[1].1.int(), f[2].1.bytes().len(), f[3].1.int()), ("héllo", 300, 0, -1));
        assert_eq!(Fields(&[0x0a, 0xff, 0xff, 0xff]).count(), 0);
        assert_eq!(Fields(&[0xff; 32]).count(), 0);
    }

    #[test]
    fn msgpack_round_trips_every_shape() {
        let ty = Type::from_json(&Json::parse(
            r#"["object",{"a":"string","n":["list","number"],"d":"dynamic","m":["map","bool"],"s":["set","string"],"u":"string"}]"#,
        ).unwrap()).unwrap();
        let j = r#"{"a":"x","n":[0,-1,-33,255,65536,1e10,0.5,-9000000000,0.1],"d":{"type":["list","string"],"value":["q"]},"m":{"k":true},"s":["b","a"],"u":null}"#;
        let v = Value::from_json(&Json::parse(j).unwrap(), &ty).unwrap();
        assert!(unpack(&pack(&v, &ty), &ty).unwrap().raw_eq(&v));
        let u = Value::unknown(Type::Str);
        assert_eq!(pack(&u, &Type::Str), [0xd4, 0, 0]);
        assert!(!unpack(&[0xd4, 0, 0], &Type::Str).unwrap().is_known());
        let r = u.not_null();
        assert_eq!(pack(&r, &Type::Str), [0xc7, 3, 0x0c, 0x81, 1, 0xc2]);
        for v in [
            r.refine(|r| drop(r.prefix("arn:"))),
            Value::unknown(Type::Num).refine(|r| drop(r.not_null().lower(Some((Num::Int(0), true))))),
            Value::unknown(Type::list(Type::Str)).refine(|r| drop(r.length(2, 300))),
        ] {
            assert_eq!(unpack(&pack(&v, &v.ty), &v.ty).unwrap().range(), v.range());
        }
    }

    #[test]
    fn msgpack_rejects_malformed_data() {
        for b in [&[][..], &[0xa5, b'x'], &[0xdd, 0xff, 0xff, 0xff, 0xff], &[0xc1], &[0xa1, b'a', 0]] {
            assert!(unpack(b, &Type::list(Type::Str)).is_err());
            assert!(unpack(b, &Type::Str).is_err());
        }
    }
}
