//! Patterns written for Go's `regexp` package, compiled by the `regex` crate.
//!
//! The two differ in ways that change what a configuration evaluates to: Go's
//! `\d`, `\w`, `\s` and `\b` are ASCII only, a `{` that does not start a count
//! is literal, and `[`, `&&` and `~~` mean nothing special inside a class. The
//! pattern is read here by Go's rules and written out again unambiguously.

use regex::Regex;

/// What `regexp/syntax` would report: the kind of error and the text to blame.
#[derive(Debug)]
pub struct Error {
    pub code: &'static str,
    pub part: String,
}

/// The largest count Go accepts in `{n,m}`.
const MAX_REPEAT: u32 = 1000;

const POSIX: &[&str] = &[
    "alnum", "alpha", "ascii", "blank", "cntrl", "digit", "graph", "lower", "print", "punct", "space", "upper", "word",
    "xdigit",
];

#[derive(Clone, Copy)]
enum Last {
    /// Nothing that could be repeated.
    Nothing,
    Atom,
    /// A repetition operator, and where it starts.
    Repeat(usize),
}

struct Reader<'a> {
    src: &'a str,
    at: usize,
    out: String,
}

impl<'a> Reader<'a> {
    fn rest(&self) -> &'a str {
        &self.src[self.at..]
    }

    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn next(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.at += c.len_utf8();
        Some(c)
    }

    fn eat(&mut self, s: &str) -> bool {
        let hit = self.rest().starts_with(s);
        if hit {
            self.at += s.len();
        }
        hit
    }

    fn since(&self, start: usize) -> String {
        self.src[start..self.at].to_string()
    }

    fn fail<T>(&self, code: &'static str, part: impl Into<String>) -> Result<T, Error> {
        Err(Error { code, part: part.into() })
    }

    /// A character that stands only for itself, safe in and out of a class.
    fn literal(&mut self, c: char) {
        if c.is_ascii_alphanumeric() || !c.is_ascii() {
            self.out.push(c);
        } else {
            self.out.push_str(&format!("\\x{{{:X}}}", c as u32));
        }
    }

    /// The Perl class named by the letter after a backslash, if it is one.
    fn perl_class(letter: char) -> Option<&'static str> {
        Some(match letter {
            'd' => "[0-9]",
            'D' => "[^0-9]",
            'w' => "[0-9A-Za-z_]",
            'W' => "[^0-9A-Za-z_]",
            's' => "[\\x09\\x0A\\x0C\\x0D\\x20]",
            'S' => "[^\\x09\\x0A\\x0C\\x0D\\x20]",
            _ => return None,
        })
    }

    /// `\pN` or `\p{Name}`, with the backslash and letter already read.
    fn unicode_class(&mut self, start: usize) -> Result<(), Error> {
        if self.eat("{") {
            match self.rest().find('}') {
                Some(end) => self.at += end + 1,
                None => return self.fail("invalid character class range", &self.src[start..]),
            }
        } else if self.next().is_none() {
            return self.fail("invalid character class range", self.since(start));
        }
        let class = self.since(start);
        if Regex::new(&class).is_err() {
            return self.fail("invalid character class range", class);
        }
        self.out.push_str(&class);
        Ok(())
    }

    /// The character an escape stands for, with the backslash already read.
    fn escaped(&mut self, start: usize) -> Result<char, Error> {
        let Some(c) = self.next() else {
            return self.fail("trailing backslash at end of expression", "");
        };
        let bad = |r: &Reader| r.fail("invalid escape sequence", r.since(start));
        Ok(match c {
            'a' => '\x07',
            'f' => '\x0C',
            't' => '\t',
            'n' => '\n',
            'r' => '\r',
            'v' => '\x0B',
            '0'..='7' => {
                let octal = |r: &Reader| r.peek().filter(|d| ('0'..='7').contains(d));
                // A single digit other than zero would be a backreference.
                if c != '0' && octal(self).is_none() {
                    return bad(self);
                }
                let mut v = c as u32 - '0' as u32;
                for _ in 0..2 {
                    let Some(d) = octal(self) else { break };
                    v = v * 8 + (d as u32 - '0' as u32);
                    self.at += 1;
                }
                char::from_u32(v).unwrap_or('\0')
            }
            'x' => {
                let digits = if self.eat("{") {
                    let Some(end) = self.rest().find('}') else { return bad(self) };
                    let d = &self.rest()[..end];
                    self.at += end + 1;
                    d
                } else {
                    let from = self.at;
                    for _ in 0..2 {
                        self.next();
                    }
                    let d = &self.src[from..self.at];
                    if d.len() != 2 {
                        return bad(self);
                    }
                    d
                };
                let value = u32::from_str_radix(digits, 16).ok().filter(|_| digits.chars().all(|h| h.is_ascii_hexdigit()));
                match value.and_then(char::from_u32) {
                    Some(v) => v,
                    None => return bad(self),
                }
            }
            c if c.is_ascii() && !c.is_ascii_alphanumeric() => c,
            _ => return bad(self),
        })
    }

    /// One member of a class that may begin or end a range.
    fn member(&mut self) -> Result<char, Error> {
        let start = self.at;
        match self.next() {
            Some('\\') => self.escaped(start),
            Some(c) => Ok(c),
            None => self.fail("missing closing ]", ""),
        }
    }

    /// A bracketed class, with the `[` already read.
    fn class(&mut self, start: usize) -> Result<(), Error> {
        self.out.push('[');
        if self.eat("^") {
            self.out.push('^');
        }
        let mut first = true;
        loop {
            if self.peek().is_none() {
                return self.fail("missing closing ]", &self.src[start..]);
            }
            if !first && self.eat("]") {
                self.out.push(']');
                return Ok(());
            }
            first = false;
            let from = self.at;
            if self.rest().starts_with("[:") {
                if let Some(end) = self.rest()[2..].find(":]") {
                    let name = &self.rest()[2..2 + end];
                    self.at += end + 4;
                    if !POSIX.contains(&name.strip_prefix('^').unwrap_or(name)) {
                        return self.fail("invalid character class range", self.since(from));
                    }
                    let class = self.since(from);
                    self.out.push_str(&class);
                    continue;
                }
            }
            let mut ahead = self.rest().chars();
            if ahead.next() == Some('\\') {
                let letter = ahead.next();
                if let Some(class) = letter.and_then(Self::perl_class) {
                    self.at += 2;
                    self.out.push_str(class);
                    continue;
                }
                if matches!(letter, Some('p' | 'P')) {
                    self.at += 2;
                    self.unicode_class(from)?;
                    continue;
                }
            }
            let low = self.member()?;
            let mut high = None;
            // A dash just before the closing bracket is an ordinary character.
            if self.rest().starts_with('-') && !self.rest()[1..].starts_with(']') && self.rest().len() > 1 {
                self.at += 1;
                let top = self.member()?;
                if top < low {
                    return self.fail("invalid character class range", self.since(from));
                }
                high = Some(top);
            }
            self.literal(low);
            if let Some(top) = high {
                self.out.push('-');
                self.literal(top);
            }
        }
    }

    /// A group opener, with the `(` already read. Returns whether it has to be closed.
    fn group(&mut self, start: usize) -> Result<bool, Error> {
        if !self.eat("?") {
            self.out.push('(');
            return Ok(true);
        }
        if self.eat("P<") || self.eat("<") {
            let name_end = self.rest().find('>');
            let name = name_end.map(|e| &self.rest()[..e]);
            let Some(name) = name.filter(|n| !n.is_empty() && n.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')) else {
                let end = name_end.map_or(self.src.len(), |e| self.at + e + 1);
                return self.fail("invalid named capture", &self.src[start..end]);
            };
            self.at += name.len() + 1;
            self.out.push_str("(?P<");
            self.out.push_str(name);
            self.out.push('>');
            return Ok(true);
        }
        let (mut negated, mut flagged) = (false, false);
        let opens = loop {
            match self.next() {
                Some('i' | 'm' | 's' | 'U') => flagged = true,
                Some('-') if !negated => (negated, flagged) = (true, false),
                Some(':') if !negated || flagged => break true,
                Some(')') if flagged => break false,
                _ => return self.fail("invalid or unsupported Perl syntax", self.since(start)),
            }
        };
        let text = self.since(start);
        self.out.push_str(&text);
        Ok(opens)
    }

    /// Reads `{n}`, `{n,}` or `{n,m}` after the brace. `None` if it is not a count.
    fn count(&mut self) -> Option<(u32, Option<u32>)> {
        fn number(r: &mut Reader) -> Option<u32> {
            let digits: &str = &r.rest()[..r.rest().len() - r.rest().trim_start_matches(|c: char| c.is_ascii_digit()).len()];
            if digits.is_empty() || (digits.len() > 1 && digits.starts_with('0')) {
                return None;
            }
            r.at += digits.len();
            Some(digits.parse().unwrap_or(u32::MAX))
        }
        let back = self.at;
        let read = (|| {
            let min = number(self)?;
            let max = match self.eat(",") {
                false => Some(min),
                true if self.rest().starts_with('}') => None,
                true => Some(number(self)?),
            };
            self.eat("}").then_some((min, max))
        })();
        if read.is_none() {
            self.at = back;
        }
        read
    }

    fn translate(&mut self) -> Result<(), Error> {
        let mut last = Last::Nothing;
        let mut open = 0usize;
        while let Some(c) = self.next() {
            let start = self.at - c.len_utf8();
            match c {
                '(' => {
                    last = Last::Nothing;
                    if self.group(start)? {
                        open += 1;
                    }
                }
                ')' => {
                    if open == 0 {
                        return self.fail("unexpected )", self.src);
                    }
                    open -= 1;
                    self.out.push(')');
                    last = Last::Atom;
                }
                '|' => {
                    self.out.push('|');
                    last = Last::Nothing;
                }
                '*' | '+' | '?' | '{' => {
                    let counted = if c == '{' { self.count() } else { None };
                    if c == '{' && counted.is_none() {
                        self.literal('{');
                        last = Last::Atom;
                        continue;
                    }
                    self.eat("?");
                    match last {
                        Last::Nothing => return self.fail("missing argument to repetition operator", self.since(start)),
                        Last::Repeat(from) => return self.fail("invalid nested repetition operator", self.since(from)),
                        Last::Atom => {}
                    }
                    if let Some((min, max)) = counted {
                        if min > MAX_REPEAT || max.is_some_and(|m| m > MAX_REPEAT || m < min) {
                            return self.fail("invalid repeat count", self.since(start));
                        }
                    }
                    let operator = self.since(start);
                    self.out.push_str(&operator);
                    last = Last::Repeat(start);
                }
                '[' => {
                    self.class(start)?;
                    last = Last::Atom;
                }
                '.' | '^' | '$' => {
                    self.out.push(c);
                    last = Last::Atom;
                }
                '\\' => {
                    last = Last::Atom;
                    match self.peek() {
                        Some(letter @ ('d' | 'D' | 'w' | 'W' | 's' | 'S')) => {
                            self.at += 1;
                            self.out.push_str(Self::perl_class(letter).unwrap_or_default());
                        }
                        Some('b') => {
                            self.at += 1;
                            self.out.push_str("(?-u:\\b)");
                        }
                        Some('B') => {
                            self.at += 1;
                            self.out.push_str("(?-u:\\B)");
                        }
                        Some(letter @ ('A' | 'z')) => {
                            self.at += 1;
                            self.out.push('\\');
                            self.out.push(letter);
                        }
                        Some('p' | 'P') => {
                            self.at += 1;
                            self.unicode_class(start)?;
                        }
                        Some('Q') => {
                            self.at += 1;
                            let (quoted, skip) = match self.rest().find("\\E") {
                                Some(end) => (&self.rest()[..end], end + 2),
                                None => (self.rest(), self.rest().len()),
                            };
                            self.at += skip;
                            for q in quoted.chars() {
                                self.literal(q);
                            }
                        }
                        _ => {
                            let literal = self.escaped(start)?;
                            self.literal(literal);
                        }
                    }
                }
                _ => {
                    self.literal(c);
                    last = Last::Atom;
                }
            }
        }
        if open > 0 {
            return self.fail("missing closing )", self.src);
        }
        Ok(())
    }
}

/// Compiles a pattern with the meaning Go would give it.
pub fn compile(pattern: &str) -> Result<Regex, Error> {
    let mut reader = Reader { src: pattern, at: 0, out: String::new() };
    reader.translate()?;
    Regex::new(&reader.out).map_err(|_| Error { code: "expression too large", part: pattern.to_string() })
}

#[cfg(test)]
mod tests {
    use super::compile;

    #[test]
    fn perl_classes_are_ascii() {
        for (pattern, text, want) in [
            (r"\d+", "\u{661} 34", "34"),
            (r"\w+", "\u{e9}a", "a"),
            (r"[^\s]+", " \u{a0}x", "\u{a0}x"),
            (r"\ba", "\u{e9}a", "a"),
            (r"[a-z&&b]", "&", "&"),
            (r"a{,2}", "a{,2}", "a{,2}"),
            (r"\Q.*\E", ".*", ".*"),
            (r"[]a]+", "]a", "]a"),
        ] {
            let re = compile(pattern).unwrap();
            assert_eq!(re.find(text).map(|m| m.as_str()), Some(want), "{pattern}");
        }
    }

    #[test]
    fn errors_are_named_as_go_names_them() {
        for (pattern, code, part) in [
            ("(", "missing closing )", "("),
            ("a)", "unexpected )", "a)"),
            ("x[a", "missing closing ]", "[a"),
            ("[z-a]", "invalid character class range", "z-a"),
            ("a{1001}", "invalid repeat count", "{1001}"),
            ("a**", "invalid nested repetition operator", "**"),
            ("*a", "missing argument to repetition operator", "*"),
            (r"\q", "invalid escape sequence", r"\q"),
            (r"(a)\1", "invalid escape sequence", r"\1"),
            ("(?=a)", "invalid or unsupported Perl syntax", "(?="),
        ] {
            let e = compile(pattern).unwrap_err();
            assert_eq!((e.code, e.part.as_str()), (code, part), "{pattern}");
        }
    }
}
