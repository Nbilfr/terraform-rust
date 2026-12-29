//! Arbitrary-precision numbers matching Go's `big.Float` at 512 bits of
//! precision, which is what Terraform uses for its `number` type.
//!
//! Most numbers in real configurations are small integers, so those are kept
//! inline and only fall back to the heap representation when they have to.

use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_traits::{One, Pow, Signed, ToPrimitive, Zero};
use std::cmp::Ordering;
use std::fmt;

const PREC: u64 = 512;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Num {
    Int(i64),
    /// `mantissa * 2^exp`, with an odd mantissa of at most 512 bits. Never used
    /// for values that fit in `Int`, so derived equality is exact.
    Big(Box<(BigInt, i64)>),
    /// Positive, or with `true` negative, infinity.
    Inf(bool),
}

impl Num {
    fn parts(&self) -> (BigInt, i64) {
        match self {
            Num::Int(i) => (BigInt::from(*i), 0),
            Num::Big(b) => (b.0.clone(), b.1),
            // Only its sign means anything; callers deal with it first.
            Num::Inf(neg) => (BigInt::from(if *neg { -1 } else { 1 }), 0),
        }
    }

    /// Rounds half-to-even to 512 bits and normalizes. `sticky` reports that
    /// the true value is slightly further from zero than `m`.
    fn from_parts(mut m: BigInt, mut e: i64, sticky: bool) -> Num {
        if m.is_zero() {
            return Num::Int(0);
        }
        let bits = m.bits();
        if bits > PREC {
            let shift = bits - PREC;
            let neg = m.is_negative();
            let abs = m.abs();
            let mut q: BigInt = &abs >> shift;
            let rem = &abs - (&q << shift);
            let half = BigInt::one() << (shift - 1);
            match rem.cmp(&half) {
                Ordering::Greater => q += 1,
                Ordering::Equal if sticky || q.is_odd() => q += 1,
                _ => {}
            }
            m = if neg { -q } else { q };
            e += shift as i64;
        }
        let tz = m.trailing_zeros().unwrap_or(0);
        if tz > 0 {
            m >>= tz;
            e += tz as i64;
        }
        if (0..64).contains(&e) {
            if let Some(i) = (&m << e as u64).to_i64() {
                return Num::Int(i);
            }
        }
        Num::Big(Box::new((m, e)))
    }

    /// A float becomes the shortest decimal that means it, which is how the
    /// original shows a number it only holds to 53 bits.
    pub fn from_f64(f: f64) -> Option<Num> {
        if !f.is_finite() {
            return None;
        }
        Num::parse(&format!("{f}"))
    }

    pub fn is_inf(&self) -> bool {
        matches!(self, Num::Inf(_))
    }

    pub fn parse(s: &str) -> Option<Num> {
        if let Ok(i) = s.parse::<i64>() {
            if !s.starts_with('+') {
                return Some(Num::Int(i));
            }
        }
        let (neg, body) = match s.as_bytes().first()? {
            b'-' => (true, &s[1..]),
            b'+' => (false, &s[1..]),
            _ => (false, s),
        };
        let (mant, exp) = match body.find(['e', 'E']) {
            Some(i) => (&body[..i], body[i + 1..].parse::<i64>().ok()?),
            None => (body, 0),
        };
        let (int, frac) = mant.split_once('.').unwrap_or((mant, ""));
        if int.is_empty() && frac.is_empty() {
            return None;
        }
        if !int.bytes().chain(frac.bytes()).all(|b| b.is_ascii_digit()) || exp.abs() > 100_000 {
            return None;
        }
        let digits = format!("{int}{frac}");
        let mut m = BigInt::parse_bytes(digits.as_bytes(), 10)?;
        if neg {
            m = -m;
        }
        let exp = exp - frac.len() as i64;
        if exp >= 0 {
            Some(Num::from_parts(m * BigInt::from(10).pow(exp as u32), 0, false))
        } else {
            Some(Num::ratio(m, BigInt::from(10).pow((-exp) as u32), 0))
        }
    }

    /// Computes `(a / b) * 2^e` correctly rounded.
    fn ratio(a: BigInt, b: BigInt, e: i64) -> Num {
        if a.is_zero() {
            return Num::Int(0);
        }
        let shift = (PREC as i64 + 2 + b.bits() as i64 - a.bits() as i64).max(0) as u64;
        let neg = a.is_negative() != b.is_negative();
        let (q, r) = (a.abs() << shift).div_rem(&b.abs());
        Num::from_parts(if neg { -q } else { q }, e - shift as i64, !r.is_zero())
    }

    fn align(&self, o: &Num) -> (BigInt, BigInt, i64) {
        let ((a, ae), (b, be)) = (self.parts(), o.parts());
        let e = ae.min(be);
        (a << (ae - e) as u64, b << (be - e) as u64, e)
    }

    pub fn add(&self, o: &Num) -> Num {
        if let (Num::Int(a), Num::Int(b)) = (self, o) {
            if let Some(r) = a.checked_add(*b) {
                return Num::Int(r);
            }
        }
        // Opposite infinities are refused before they get here.
        if self.is_inf() || o.is_inf() {
            return if self.is_inf() { self.clone() } else { o.clone() };
        }
        let (a, b, e) = self.align(o);
        Num::from_parts(a + b, e, false)
    }

    pub fn sub(&self, o: &Num) -> Num {
        self.add(&o.neg())
    }

    pub fn neg(&self) -> Num {
        if let Num::Inf(neg) = self {
            return Num::Inf(!neg);
        }
        let (m, e) = self.parts();
        Num::from_parts(-m, e, false)
    }

    pub fn mul(&self, o: &Num) -> Num {
        if let (Num::Int(a), Num::Int(b)) = (self, o) {
            if let Some(r) = a.checked_mul(*b) {
                return Num::Int(r);
            }
        }
        if self.is_inf() || o.is_inf() {
            return Num::Inf((self.signum() < 0) != (o.signum() < 0));
        }
        let ((a, ae), (b, be)) = (self.parts(), o.parts());
        Num::from_parts(a * b, ae + be, false)
    }

    /// Returns `None` for zero by zero and infinity by infinity; anything
    /// else divided by zero is infinite.
    pub fn div(&self, o: &Num) -> Option<Num> {
        if self.is_inf() || o.is_inf() {
            return match (self.is_inf(), o.is_inf()) {
                (true, true) => None,
                (true, false) => Some(Num::Inf((self.signum() < 0) != (o.signum() < 0))),
                _ => Some(Num::Int(0)),
            };
        }
        let ((a, ae), (b, be)) = (self.parts(), o.parts());
        if b.is_zero() {
            return (!a.is_zero()).then(|| Num::Inf(a.is_negative()));
        }
        Some(Num::ratio(a, b, ae - be))
    }

    /// Remainder with the sign of the dividend, as in Go.
    pub fn rem(&self, o: &Num) -> Option<Num> {
        // As in the original, a remainder by zero leaves the number as it was.
        if o.is_zero() {
            return Some(self.clone());
        }
        if self.is_inf() || o.is_inf() {
            return Some(self.mul(o));
        }
        let (a, b, e) = self.align(o);
        Some(Num::from_parts(a % b, e, false))
    }

    pub fn is_zero(&self) -> bool {
        *self == Num::Int(0)
    }

    pub fn is_int(&self) -> bool {
        match self {
            Num::Int(_) => true,
            Num::Big(b) => b.1 >= 0,
            Num::Inf(_) => false,
        }
    }

    pub fn floor(&self) -> Num {
        match self {
            Num::Big(b) if b.1 < 0 => {
                Num::from_parts(b.0.div_floor(&(BigInt::one() << (-b.1) as u64)), 0, false)
            }
            _ => self.clone(),
        }
    }

    pub fn ceil(&self) -> Num {
        self.neg().floor().neg()
    }

    pub fn signum(&self) -> i64 {
        match self {
            Num::Int(i) => i.signum(),
            Num::Big(b) => if b.0.sign() == Sign::Minus { -1 } else { 1 },
            Num::Inf(neg) => if *neg { -1 } else { 1 },
        }
    }

    pub fn to_i64(&self) -> Option<i64> {
        match self {
            Num::Int(i) => Some(*i),
            _ => None,
        }
    }

    pub fn to_bigint(&self) -> Option<BigInt> {
        if self.is_inf() {
            return None;
        }
        let (m, e) = self.parts();
        (e >= 0).then(|| m << e as u64)
    }

    pub fn from_bigint(b: BigInt) -> Num {
        Num::from_parts(b, 0, false)
    }

    pub fn to_f64(&self) -> f64 {
        match self {
            Num::Int(i) => *i as f64,
            Num::Inf(neg) => if *neg { f64::NEG_INFINITY } else { f64::INFINITY },
            // The decimal form round-trips, so parsing it is correctly rounded.
            _ => self.to_string().parse().unwrap_or(f64::NAN),
        }
    }
}

impl PartialOrd for Num {
    fn partial_cmp(&self, o: &Num) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

impl Ord for Num {
    fn cmp(&self, o: &Num) -> Ordering {
        if let (Num::Int(a), Num::Int(b)) = (self, o) {
            return a.cmp(b);
        }
        if self.is_inf() || o.is_inf() {
            let rank = |n: &Num| if n.is_inf() { n.signum() } else { 0 };
            return rank(self).cmp(&rank(o));
        }
        let (a, b, _) = self.align(o);
        a.cmp(&b)
    }
}

/// Shortest decimal that parses back to the same 512-bit value, never in
/// exponent notation. Equivalent to `big.Float.Text('f', -1)`.
impl fmt::Display for Num {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (m, e) = match self {
            Num::Int(i) => return write!(f, "{i}"),
            Num::Big(b) => (&b.0, b.1),
            Num::Inf(neg) => return f.write_str(if *neg { "-Inf" } else { "+Inf" }),
        };
        if e >= 0 {
            return write!(f, "{}", m << e as u64);
        }
        let k = (-e) as u32;
        let abs = m.abs();
        let shift = PREC + 1 - abs.bits();
        let half_ulp = BigInt::from(5).pow(k);
        let exact = &abs * &half_ulp; // value * 10^k
        let len = exact.to_string().len();
        let ten = BigInt::from(10);
        let mut n = 1usize;
        let (mut digits, mut cut) = loop {
            if n >= len {
                break (exact.clone(), 0);
            }
            let unit: BigInt = Pow::pow(&ten, (len - n) as u32);
            let (mut q, r) = exact.div_rem(&unit);
            if (&r << 1u32) >= unit {
                q += 1;
            }
            let diff: BigInt = (&q * &unit - &exact).abs() << shift;
            if diff <= half_ulp {
                break (q, len - n);
            }
            n += 1;
        };
        while cut < k as usize && (&digits % 10u32).is_zero() {
            digits /= 10u32;
            cut += 1;
        }
        let point = k as i64 - cut as i64; // digits after the decimal point
        if m.is_negative() {
            f.write_str("-")?;
        }
        let s = digits.to_string();
        if point <= 0 {
            return write!(f, "{s}{}", "0".repeat((-point) as usize));
        }
        let point = point as usize;
        if s.len() > point {
            write!(f, "{}.{}", &s[..s.len() - point], &s[s.len() - point..])
        } else {
            write!(f, "0.{}{s}", "0".repeat(point - s.len()))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(s: &str) -> Num {
        Num::parse(s).unwrap()
    }

    #[test]
    fn decimal_arithmetic_is_exact_to_512_bits() {
        assert_eq!(n("0.1").add(&n("0.2")).to_string(), "0.3");
        assert_eq!(n("1.5").mul(&n("2")).to_string(), "3");
        assert!(n("1").div(&n("3")).unwrap().to_string().starts_with("0.33333333333333333333"));
        assert_eq!(n("1").div(&n("0")), Some(Num::Inf(false)));
        assert!(n("0").div(&n("0")).is_none());
    }

    #[test]
    fn formatting_round_trips() {
        for s in ["0", "-7", "3.14", "-0.001", "123456789012345678901234567890", "1.23456789"] {
            assert_eq!(n(s).to_string(), s);
        }
        assert_eq!(n("1e3").to_string(), "1000");
        assert_eq!(n("25e-1").to_string(), "2.5");
    }

    #[test]
    fn rounding_and_remainder() {
        assert_eq!(n("-1.5").floor(), Num::Int(-2));
        assert_eq!(n("-1.5").ceil(), Num::Int(-1));
        assert_eq!(n("-7").rem(&n("3")).unwrap(), Num::Int(-1));
        assert_eq!(Num::from_f64(0.5).unwrap().to_string(), "0.5");
        assert!(n("9223372036854775807").add(&n("1")) > n("9223372036854775807"));
    }
}
