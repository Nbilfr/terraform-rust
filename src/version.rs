//! Semantic versions and version constraints.

use std::cmp::Ordering;
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Version {
    pub nums: [u64; 3],
    pub pre: String,
    pub meta: String,
}

impl Version {
    pub fn parse(s: &str) -> Option<Version> {
        Version::parse_partial(s).map(|(v, _)| v)
    }

    /// Also reports how many numeric segments were written.
    fn parse_partial(s: &str) -> Option<(Version, usize)> {
        let s = s.trim();
        let s = s.strip_prefix('v').unwrap_or(s);
        let (s, meta) = s.split_once('+').unwrap_or((s, ""));
        let (core, pre) = s.split_once('-').unwrap_or((s, ""));
        let mut nums = [0; 3];
        let mut n = 0;
        for part in core.split('.') {
            if n == 3 || part.is_empty() || !part.bytes().all(|b| b.is_ascii_digit()) {
                return None;
            }
            nums[n] = part.parse().ok()?;
            n += 1;
        }
        let word = |t: &str| t.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '-'));
        (word(pre) && word(meta)).then(|| (Version { nums, pre: pre.into(), meta: meta.into() }, n))
    }
}

impl fmt::Display for Version {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}.{}", self.nums[0], self.nums[1], self.nums[2])?;
        if !self.pre.is_empty() {
            write!(f, "-{}", self.pre)?;
        }
        if !self.meta.is_empty() {
            write!(f, "+{}", self.meta)?;
        }
        Ok(())
    }
}

impl Ord for Version {
    fn cmp(&self, o: &Version) -> Ordering {
        let pre = || match (self.pre.is_empty(), o.pre.is_empty()) {
            (true, true) => Ordering::Equal,
            (true, false) => Ordering::Greater,
            (false, true) => Ordering::Less,
            _ => {
                let (mut a, mut b) = (self.pre.split('.'), o.pre.split('.'));
                loop {
                    let ord = match (a.next(), b.next()) {
                        (None, None) => return Ordering::Equal,
                        (None, _) => return Ordering::Less,
                        (_, None) => return Ordering::Greater,
                        (Some(x), Some(y)) => match (x.parse::<u64>(), y.parse::<u64>()) {
                            (Ok(x), Ok(y)) => x.cmp(&y),
                            (Ok(_), _) => Ordering::Less,
                            (_, Ok(_)) => Ordering::Greater,
                            _ => x.cmp(y),
                        },
                    };
                    if ord != Ordering::Equal {
                        return ord;
                    }
                }
            }
        };
        self.nums.cmp(&o.nums).then_with(pre).then_with(|| self.meta.cmp(&o.meta))
    }
}

impl PartialOrd for Version {
    fn partial_cmp(&self, o: &Version) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Op {
    Eq,
    Ne,
    Gt,
    Ge,
    Lt,
    Le,
    Pessimistic,
}

/// A comma-separated list of conditions that must all hold.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Constraint(Vec<(Op, Version, usize)>);

impl Constraint {
    pub fn parse(s: &str) -> Result<Constraint, String> {
        let mut out = Vec::new();
        for part in s.split(',') {
            let part = part.trim();
            let ops = [("~>", Op::Pessimistic), (">=", Op::Ge), ("<=", Op::Le), ("!=", Op::Ne), (">", Op::Gt), ("<", Op::Lt), ("=", Op::Eq)];
            let (op, rest) = ops.iter().find_map(|(t, o)| Some((*o, part.strip_prefix(t)?))).unwrap_or((Op::Eq, part));
            let (v, n) = Version::parse_partial(rest).ok_or(format!("Malformed version constraint: {part}"))?;
            out.push((op, v, n));
        }
        Ok(Constraint(out))
    }

    /// The conditions that name a prerelease.
    pub fn prereleases(&self) -> impl Iterator<Item = String> + '_ {
        self.0.iter().filter(|c| !c.1.pre.is_empty()).map(|c| Constraint(vec![c.clone()]).to_string())
    }

    pub fn and(&mut self, o: Constraint) {
        self.0.extend(o.0);
    }

    pub fn allows(&self, v: &Version) -> bool {
        // A prerelease is only eligible when some condition names it exactly.
        if !v.pre.is_empty() && !self.0.iter().any(|(op, c, _)| *op == Op::Eq && c == v) {
            return false;
        }
        self.0.iter().all(|(op, c, n)| match op {
            Op::Eq => v.nums == c.nums && v.pre == c.pre && (c.meta.is_empty() || c.meta == v.meta),
            Op::Ne => !(v.nums == c.nums && v.pre == c.pre),
            Op::Gt => v > c,
            Op::Ge => v >= c,
            Op::Lt => v < c,
            Op::Le => v <= c,
            Op::Pessimistic => {
                let fixed = n.saturating_sub(1).max(1);
                v >= c && v.nums[..fixed] == c.nums[..fixed]
            }
        })
    }
}

/// Canonical form, as recorded in the dependency lock file.
impl fmt::Display for Constraint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut items = self.0.clone();
        items.sort_by(|a, b| a.1.cmp(&b.1).then((a.0 as u8).cmp(&(b.0 as u8))));
        items.dedup();
        for (i, (op, v, n)) in items.iter().enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            f.write_str(match op {
                Op::Eq => "",
                Op::Ne => "!= ",
                Op::Gt => "> ",
                Op::Ge => ">= ",
                Op::Lt => "< ",
                Op::Le => "<= ",
                Op::Pessimistic => "~> ",
            })?;
            match (op, n) {
                (Op::Pessimistic, 1 | 2) => write!(f, "{}.{}", v.nums[0], v.nums[1])?,
                _ => write!(f, "{v}")?,
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn constraints_match_like_terraform() {
        let ok = |c: &str, v: &str| Constraint::parse(c).unwrap().allows(&Version::parse(v).unwrap());
        assert!(ok("~> 1.2", "1.9.0") && !ok("~> 1.2", "2.0.0") && !ok("~> 1.2", "1.1.9"));
        assert!(ok("~> 1.2.3", "1.2.9") && !ok("~> 1.2.3", "1.3.0"));
        assert!(ok(">= 1.0, < 2.0", "1.5.0") && !ok(">= 1.0, < 2.0", "2.0.0"));
        assert!(!ok(">= 1.0", "2.0.0-beta1") && ok("2.0.0-beta1", "2.0.0-beta1"));
        assert!(ok("!= 1.0.0", "1.0.1") && ok("1.0", "1.0.0"));
        assert!(Constraint::parse("abc").is_err() && Constraint::parse("").is_err());
    }

    #[test]
    fn ordering_and_canonical_text() {
        let v = |s: &str| Version::parse(s).unwrap();
        assert!(v("1.0.0-alpha.2") < v("1.0.0-alpha.10") && v("1.0.0-rc1") < v("1.0.0"));
        let c = Constraint::parse("~> 3.2,>=1.0, = 3.2.4").unwrap();
        assert_eq!(c.to_string(), ">= 1.0.0, ~> 3.2, 3.2.4");
    }
}
