//! RFC 3339 timestamps as Go's `time.Parse` reads them, including what it
//! forgives (a one-digit hour, a comma before the fraction) and what it says
//! about a string it cannot read.

use crate::value::go_quote;

/// A moment as written, before it is turned into seconds.
pub struct Parsed {
    pub year: i64,
    pub month: i64,
    pub day: i64,
    pub hour: i64,
    pub minute: i64,
    pub second: i64,
    pub nanos: u32,
    /// Seconds east of UTC.
    pub offset: i64,
}

/// Why one element of the layout could not be read.
enum Fail {
    /// The text at the element does not have its form.
    Form,
    /// It has the form but the number is impossible; holds what follows it.
    Range(usize),
}

struct Reader<'a> {
    text: &'a str,
    at: usize,
}

impl<'a> Reader<'a> {
    fn rest(&self) -> &'a str {
        &self.text[self.at..]
    }

    /// Exactly `width` bytes of digits.
    fn digits(&mut self, width: usize) -> Result<i64, Fail> {
        let part = self.rest().get(..width).filter(|p| p.bytes().all(|c| c.is_ascii_digit())).ok_or(Fail::Form)?;
        self.at += width;
        part.parse().map_err(|_| Fail::Form)
    }

    /// One or two digits, as Go reads the hour.
    fn hour(&mut self) -> Result<i64, Fail> {
        let count = self.rest().bytes().take(2).take_while(u8::is_ascii_digit).count();
        if count == 0 {
            return Err(Fail::Form);
        }
        self.digits(count)
    }

    fn within(&self, v: i64, low: i64, high: i64) -> Result<i64, Fail> {
        if (low..=high).contains(&v) {
            Ok(v)
        } else {
            Err(Fail::Range(self.at))
        }
    }

    /// `Z`, or a sign with hours and minutes.
    fn offset(&mut self) -> Result<i64, Fail> {
        if self.rest().starts_with('Z') {
            self.at += 1;
            return Ok(0);
        }
        let b = self.rest().as_bytes();
        if b.len() < 6 || b[3] != b':' {
            return Err(Fail::Form);
        }
        let number = |a: u8, z: u8| (a.is_ascii_digit() && z.is_ascii_digit()).then(|| i64::from((a - b'0') * 10 + (z - b'0')));
        let (hours, minutes) = (number(b[1], b[2]).ok_or(Fail::Form)?, number(b[4], b[5]).ok_or(Fail::Form)?);
        let sign = match b[0] {
            b'+' => 1,
            b'-' => -1,
            _ => return Err(Fail::Form),
        };
        self.at += 6;
        if hours > 24 || minutes > 60 {
            return Err(Fail::Range(self.at));
        }
        Ok(sign * (hours * 3600 + minutes * 60))
    }

    /// A fraction of a second, if one follows.
    fn fraction(&mut self) -> u32 {
        let b = self.rest().as_bytes();
        if b.len() < 2 || !matches!(b[0], b'.' | b',') || !b[1].is_ascii_digit() {
            return 0;
        }
        let count = b[1..].iter().take_while(|c| c.is_ascii_digit()).count();
        let digits = &self.rest()[1..1 + count];
        self.at += 1 + count;
        format!("{digits:0<9}")[..9].parse().unwrap_or(0)
    }
}

fn days_in(year: i64, month: i64) -> i64 {
    let leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
    [31, if leap { 29 } else { 28 }, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31][(month - 1) as usize]
}

/// Reads a timestamp, with the reason for refusing it in Terraform's words.
///
/// `strict` is what `timeadd` and `formatdate` ask for: the text must also
/// satisfy RFC 3339 where `time.Parse` alone lets it through.
pub fn parse(text: &str, strict: bool) -> Result<Parsed, String> {
    const PREFIX: &str = "not a valid RFC3339 timestamp";
    let mut r = Reader { text, at: 0 };

    macro_rules! element {
        ($what:literal, $read:expr) => {{
            let start = r.at;
            match $read {
                Ok(v) => v,
                Err(fail) => {
                    // The strict reader words two of the range errors its own way.
                    if strict && matches!(fail, Fail::Range(_)) && $what == "hour" {
                        return Err(format!("{PREFIX}: hour must be between 0 and 23 inclusive"));
                    }
                    if strict && matches!(fail, Fail::Range(_)) && $what == "minute" {
                        return Err(format!("{PREFIX}: minute must have exactly two digits"));
                    }
                    let value = match fail {
                        Fail::Form => &text[start..],
                        Fail::Range(after) => &text[after..],
                    };
                    return Err(match value {
                        "" => format!("{PREFIX}: end of string before {}", $what),
                        v => format!("{PREFIX}: cannot use {} as {}", go_quote(v), $what),
                    });
                }
            }
        }};
    }
    macro_rules! separator {
        ($c:literal) => {{
            if !r.rest().starts_with($c) {
                return Err(match (stringify!($c), r.rest()) {
                    ("'T'", _) => format!("{PREFIX}: missing required time introducer 'T'"),
                    (_, "") => format!("{PREFIX}: end of string where {} is expected", go_quote(&$c.to_string())),
                    (_, rest) => format!("{PREFIX}: found {} where {} is expected", go_quote(rest), go_quote(&$c.to_string())),
                });
            }
            r.at += 1;
        }};
    }

    let year = element!("year", r.digits(4));
    separator!('-');
    let month = element!("month", r.digits(2).and_then(|v| r.within(v, 1, 12)));
    separator!('-');
    let day = element!("day of month", r.digits(2));
    separator!('T');
    let hour = element!("hour", r.hour().and_then(|v| r.within(v, 0, 23)));
    separator!(':');
    let minute = element!("minute", r.digits(2).and_then(|v| r.within(v, 0, 59)));
    separator!(':');
    let second = element!("second", r.digits(2).and_then(|v| r.within(v, 0, 59)));
    let nanos = r.fraction();
    let offset = element!("UTC offset", r.offset());
    if !r.rest().is_empty() {
        return Err(format!("{PREFIX}: cannot use {} as timestamp segment", go_quote(r.rest())));
    }
    if day < 1 || day > days_in(year, month) {
        return Err(format!("{PREFIX}: day out of range"));
    }
    if strict {
        if text.as_bytes()[12] == b':' {
            return Err(format!("{PREFIX}: hour must have exactly two digits"));
        }
        if text.as_bytes()[19] == b',' {
            return Err(format!("{PREFIX}: cannot use \",\" as timestamp segment"));
        }
        if !text.ends_with('Z') {
            let zone = &text[text.len() - 6..];
            if zone[1..3] >= *"24" || zone[4..6] >= *"60" {
                return Err(format!("{PREFIX}: cannot use {} as UTC offset", go_quote(zone)));
            }
        }
    }
    Ok(Parsed { year, month, day, hour, minute, second, nanos, offset })
}

#[cfg(test)]
mod tests {
    use super::parse;

    #[test]
    fn forgives_and_refuses_as_go_does() {
        assert!(parse("2020-01-02T3:04:05,5Z", false).is_ok());
        assert!(parse("2020-01-02T3:04:05Z", true).err().unwrap().ends_with("hour must have exactly two digits"));
        for (text, why) in [
            ("2020-13-02T03:04:05Z", "cannot use \"-02T03:04:05Z\" as month"),
            ("2020-01-02T03:04:05+25:00", "end of string before UTC offset"),
            ("2020/01/02T03:04:05Z", "found \"/01/02T03:04:05Z\" where \"-\" is expected"),
            ("2020-02-30T03:04:05Z", "day out of range"),
            ("2020-01-02", "missing required time introducer 'T'"),
        ] {
            assert_eq!(parse(text, false).err().unwrap(), format!("not a valid RFC3339 timestamp: {why}"), "{text}");
        }
    }
}
