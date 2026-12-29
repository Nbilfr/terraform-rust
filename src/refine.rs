//! What is known about a value before the value itself is: that it cannot be
//! null, how a string starts, the bounds of a number, the length of a
//! collection. Together with a type that decides many questions early.

use crate::num::Num;
use crate::value::{Str, Type, Value, V};
use std::sync::Arc;
use unicode_normalization::UnicodeNormalization;
use unicode_segmentation::UnicodeSegmentation;

/// A bound and whether the bound itself is included.
pub type Bound = Option<(Num, bool)>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refine {
    /// Whether the value is null, when that is settled.
    pub null: Option<bool>,
    pub prefix: Str,
    pub min: Bound,
    pub max: Bound,
    /// Fewest and most elements.
    pub len: (i64, i64),
}

impl Default for Refine {
    fn default() -> Refine {
        Refine { null: None, prefix: "".into(), min: None, max: None, len: (0, i64::MAX) }
    }
}

impl Refine {
    pub fn not_null(&mut self) -> &mut Refine {
        self.null = Some(false);
        self
    }

    /// Only a tighter bound replaces an earlier one.
    pub fn lower(&mut self, b: Bound) -> &mut Refine {
        if let Some((n, inc)) = b {
            if self.min.as_ref().is_none_or(|(m, i)| n > *m || n == *m && *i && !inc) {
                self.min = Some((n, inc));
            }
        }
        self
    }

    pub fn upper(&mut self, b: Bound) -> &mut Refine {
        if let Some((n, inc)) = b {
            if self.max.as_ref().is_none_or(|(m, i)| n < *m || n == *m && *i && !inc) {
                self.max = Some((n, inc));
            }
        }
        self
    }

    pub fn length(&mut self, lo: i64, hi: i64) -> &mut Refine {
        self.len = (self.len.0.max(lo), self.len.1.min(hi));
        self
    }

    /// The start of a string to which more may still be appended.
    pub fn prefix(&mut self, s: &str) -> &mut Refine {
        self.full_prefix(&safe_prefix(s))
    }

    pub fn full_prefix(&mut self, s: &str) -> &mut Refine {
        if s.len() > self.prefix.len() {
            self.prefix = s.nfc().collect::<String>().into();
        }
        self
    }

    pub fn sure(&self) -> bool {
        self.null == Some(false)
    }
}

/// The part of a prefix that nothing appended to it can still change.
pub fn safe_prefix(s: &str) -> String {
    let s: String = s.nfc().collect();
    let Some((at, last)) = s.grapheme_indices(true).next_back() else { return s };
    let ends = last.chars().count() == 1 && last.contains(|c| "-_:;/\\,.(){}[]|?!~ \t@#$%^&*+\"'".contains(c));
    if ends { s } else { s[..at].into() }
}

/// Whether a value of one type fits a constraint, without conversion.
pub fn conforms(have: &Type, want: &Type) -> bool {
    match (have, want) {
        (_, Type::Dyn) => true,
        (Type::List(a), Type::List(b)) | (Type::Set(a), Type::Set(b)) | (Type::Map(a), Type::Map(b)) => conforms(a, b),
        (Type::Tuple(a), Type::Tuple(b)) => a.len() == b.len() && a.iter().zip(b.iter()).all(|(a, b)| conforms(a, b)),
        (Type::Object(a), Type::Object(b)) => {
            a.attrs.keys().eq(b.attrs.keys()) && a.attrs.values().zip(b.attrs.values()).all(|(a, b)| conforms(a, b))
        }
        _ => have == want,
    }
}

fn is_collection(t: &Type) -> bool {
    matches!(t, Type::List(_) | Type::Set(_) | Type::Map(_))
}

impl Value {
    /// Everything known about the value. A known value is its own range.
    pub fn range(&self) -> Refine {
        let mut r = Refine::default();
        match &self.v {
            V::Unknown(Some(r)) => return (**r).clone(),
            V::Unknown(None) => return r,
            V::Null => {
                r.null = Some(true);
                return r;
            }
            V::Str(s) => r.prefix = s.clone(),
            V::Num(n) => (r.min, r.max) = (Some((n.clone(), true)), Some((n.clone(), true))),
            V::Seq(_) | V::Map(_) if is_collection(&self.ty) => {
                r.len = match self.length().range() {
                    Refine { min: Some((lo, _)), max: Some((hi, _)), .. } => (lo.to_i64().unwrap_or(0), hi.to_i64().unwrap_or(i64::MAX)),
                    _ => r.len,
                }
            }
            _ => {}
        }
        r.null = Some(false);
        r
    }

    /// Adds to what is known about an unknown value, which may settle it.
    /// Known values stay as they are.
    pub fn refine(self, f: impl FnOnce(&mut Refine)) -> Value {
        let V::Unknown(have) = &self.v else { return self };
        if self.ty == Type::Dyn {
            return self;
        }
        let mut r = have.as_deref().cloned().unwrap_or_default();
        f(&mut r);
        let unknown = |t: &Type| Value::unknown(t.clone());
        let settled = match (r.null, &self.ty) {
            (Some(true), _) => Some(Value::null(self.ty.clone())),
            (Some(false), Type::Num) => match (&r.min, &r.max) {
                (Some((a, true)), Some((b, true))) if a == b => Some(Value::num(a.clone())),
                _ => None,
            },
            (Some(false), t) if r.len.0 == r.len.1 => match (t, r.len.0) {
                (Type::Map(t), 0) => Some(Value::map((**t).clone(), Default::default())),
                (Type::Set(t), n @ 0..=1) => Some(Value::set((**t).clone(), vec![unknown(t); n as usize])),
                // Bounded, because a provider may claim any length.
                (Type::List(t), n @ 0..=0xf_ffff) => Some(Value::list((**t).clone(), vec![unknown(t); n as usize])),
                _ => None,
            },
            _ => None,
        };
        let marks = self.marks;
        let out = settled.unwrap_or_else(|| {
            let v = V::Unknown((r != Refine::default()).then(|| Arc::new(r)));
            Value::new(self.ty.clone(), v)
        });
        out.marked(marks)
    }

    pub fn not_null(self) -> Value {
        self.refine(|r| {
            r.not_null();
        })
    }

    /// Whether the value is certain not to turn out null.
    pub fn never_null(&self) -> bool {
        match &self.v {
            V::Unknown(r) => r.as_ref().is_some_and(|r| r.sure()),
            V::Null => false,
            _ => true,
        }
    }

    /// The number of elements of a collection or tuple, without its marks.
    pub fn length(&self) -> Value {
        if let Type::Tuple(ts) = &self.ty {
            return Value::int(ts.len() as i64);
        }
        let between = |lo: i64, hi: i64| {
            Value::unknown(Type::Num).refine(|r| {
                r.not_null().lower(Some((Num::Int(lo), true))).upper(Some((Num::Int(hi), true)));
            })
        };
        match &self.v {
            V::Unknown(r) => {
                let (lo, hi) = r.as_ref().map_or((0, i64::MAX), |r| r.len);
                between(lo, hi)
            }
            V::Map(m) => Value::int(m.len() as i64),
            V::Seq(s) if matches!(self.ty, Type::Set(_)) && s.len() > 1 && !self.wholly_known() => between(1, s.len() as i64),
            _ => Value::int(self.seq().len() as i64),
        }
    }

    /// Whether the value could turn out to be the known value `v`.
    pub fn may_be(&self, v: &Value) -> bool {
        let r = self.range();
        match (r.null, v.is_null()) {
            (Some(null), true) => return null,
            (Some(true), false) => return false,
            (None, true) => return true,
            _ => {}
        }
        if v.ty == Type::Dyn {
            return true;
        }
        if !conforms(&v.ty, &self.ty) {
            return false;
        }
        match &self.ty {
            Type::Str => v.as_str().is_none_or(|s| s.starts_with(&*r.prefix)),
            Type::Num => {
                let n = v.range();
                let below = matches!((&n.max, &r.min), (Some((a, _)), Some((b, inc))) if a < b || a == b && !inc);
                let above = matches!((&n.min, &r.max), (Some((a, _)), Some((b, inc))) if a > b || a == b && !inc);
                !below && !above
            }
            t if is_collection(t) => {
                let n = v.range().len;
                n.1 >= r.len.0 && n.0 <= r.len.1
            }
            _ => true,
        }
    }

    /// `a < b` for numbers, or `None` while the answer is open.
    pub fn less(&self, o: &Value) -> Option<bool> {
        if let (Some(a), Some(b)) = (self.as_num(), o.as_num()) {
            return Some(a < b);
        }
        let (a, b) = (self.range(), o.range());
        if matches!((&a.max, &b.min), (Some((x, _)), Some((y, _))) if x < y) {
            return Some(true);
        }
        if matches!((&a.min, &b.max), (Some((x, _)), Some((y, _))) if x > y) {
            return Some(false);
        }
        None
    }

    /// Whether every part has a type, even if not a value.
    fn wholly_typed(&self) -> bool {
        match &self.v {
            V::Unknown(_) => self.ty != Type::Dyn,
            V::Seq(s) => s.iter().all(Value::wholly_typed),
            V::Map(m) => m.values().all(Value::wholly_typed),
            _ => true,
        }
    }

    /// The language's `==`: `None` when the answer depends on unknown values.
    pub fn equals(&self, o: &Value) -> Option<bool> {
        if self.is_null() && o.never_null() || o.is_null() && self.never_null() {
            return Some(false);
        }
        match (self.is_known(), o.is_known()) {
            (true, true) => {}
            (false, false) => return None,
            (known, _) => {
                let (known, open) = if known { (self, o) } else { (o, self) };
                let other = !known.is_null() && !open.ty.has_dyn() && known.ty != open.ty;
                return if other || !open.may_be(known) { Some(false) } else { None };
            }
        }
        if self.is_null() || o.is_null() {
            return Some(self.is_null() && o.is_null());
        }
        if !self.wholly_typed() || !o.wholly_typed() {
            return if conforms(&self.ty, &o.ty) || conforms(&o.ty, &self.ty) { None } else { Some(false) };
        }
        if self.ty != o.ty {
            return Some(false);
        }
        match (&self.v, &o.v) {
            (V::Seq(a), V::Seq(b)) if matches!(self.ty, Type::Set(_)) => {
                if a.iter().chain(b.iter()).any(|v| !v.is_known()) {
                    return None;
                }
                Some(a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.raw_eq(y)))
            }
            // In order: an open element hides any difference after it.
            (V::Seq(a), V::Seq(b)) => {
                if a.len() != b.len() {
                    return Some(false);
                }
                a.iter().zip(b.iter()).map(|(x, y)| x.equals(y)).find(|r| *r != Some(true)).unwrap_or(Some(true))
            }
            // The original visits these in random order; a difference wins.
            (V::Map(a), V::Map(b)) => {
                if !a.keys().eq(b.keys()) {
                    return Some(false);
                }
                let all: Vec<_> = a.values().zip(b.values()).map(|(x, y)| x.equals(y)).collect();
                if all.contains(&Some(false)) { Some(false) } else if all.contains(&None) { None } else { Some(true) }
            }
            _ => Some(self.raw_eq(o)),
        }
    }

    /// An unknown value as one of another type, keeping what carries over.
    pub(crate) fn retype(&self, ty: Type) -> Value {
        let (from, sure) = (self.range(), self.never_null());
        let bounds = match (&self.ty, &ty) {
            (Type::Object(o), Type::Map(_)) => Some((o.attrs.len() as i64, o.attrs.len() as i64)),
            (Type::Tuple(ts), Type::List(_)) => Some((ts.len() as i64, ts.len() as i64)),
            (Type::Tuple(ts), Type::Set(_)) => Some((ts.len().min(1) as i64, ts.len() as i64)),
            (a, Type::Set(_)) if is_collection(a) => Some((from.len.0.min(1), from.len.1)),
            (a, b) if is_collection(a) && is_collection(b) => Some(from.len),
            _ => None,
        };
        Value::unknown(ty).refine(|r| {
            if sure {
                r.not_null();
            }
            if let Some((lo, hi)) = bounds {
                r.length(lo, hi);
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prefixes_stop_where_more_text_could_change_them() {
        for (s, want) in [("abc-", "abc-"), ("abc", "ab"), ("", ""), ("a", ""), ("e\u{301}", ""), ("x:", "x:")] {
            assert_eq!(safe_prefix(s), want, "{s}");
        }
    }

    #[test]
    fn refinements_settle_questions_early() {
        let u = Value::unknown(Type::Str);
        assert_eq!(u.equals(&Value::null(Type::Dyn)), None);
        assert_eq!(u.clone().not_null().equals(&Value::null(Type::Dyn)), Some(false));
        let p = u.refine(|r| { r.not_null().prefix("abc-"); });
        assert_eq!((p.equals(&Value::str("xyz")), p.equals(&Value::str("abc-1"))), (Some(false), None));
        let n = |lo, hi| Value::unknown(Type::Num).refine(|r| { r.not_null().lower(Some((Num::Int(lo), true))).upper(Some((Num::Int(hi), true))); });
        assert_eq!((n(1, 2).less(&Value::int(3)), n(1, 2).less(&Value::int(2)), n(1, 2).less(&Value::int(0))), (Some(true), None, Some(false)));
        assert_eq!(n(4, 4).as_num(), Some(&Num::Int(4)));
    }
}
