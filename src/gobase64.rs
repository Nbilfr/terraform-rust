//! Standard base64 decoding as Go's `encoding/base64` does it: line breaks are
//! skipped, padding is required, unused bits are ignored, and an error is the
//! offset Go would report.

fn value(c: u8) -> Option<u32> {
    Some(u32::from(match c {
        b'A'..=b'Z' => c - b'A',
        b'a'..=b'z' => c - b'a' + 26,
        b'0'..=b'9' => c - b'0' + 52,
        b'+' => 62,
        b'/' => 63,
        _ => return None,
    }))
}

/// Decodes, or returns the offset of the byte that spoils the input.
pub fn decode(text: &str) -> Result<Vec<u8>, usize> {
    let src = text.as_bytes();
    let newline = |i: usize| matches!(src.get(i), Some(b'\n' | b'\r'));
    let mut out = Vec::with_capacity(src.len() / 4 * 3);
    let mut at = 0;
    while at < src.len() {
        let (mut bits, mut count, mut last) = (0u32, 0usize, false);
        while count < 4 {
            let Some(&c) = src.get(at) else {
                if count == 0 {
                    return Ok(out);
                }
                return Err(at - count);
            };
            at += 1;
            if let Some(v) = value(c) {
                bits = bits << 6 | v;
                count += 1;
                continue;
            }
            if c == b'\n' || c == b'\r' {
                continue;
            }
            if c != b'=' || count < 2 {
                return Err(at - 1);
            }
            if count == 2 {
                while newline(at) {
                    at += 1;
                }
                match src.get(at) {
                    None => return Err(src.len()),
                    Some(b'=') => at += 1,
                    Some(_) => return Err(at - 1),
                }
            }
            while newline(at) {
                at += 1;
            }
            if at < src.len() {
                return Err(at);
            }
            last = true;
            break;
        }
        let bytes = (bits << (6 * (4 - count))).to_be_bytes();
        out.extend_from_slice(&bytes[1..count]);
        if last {
            break;
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::decode;

    #[test]
    fn offsets_and_leniency_match_go() {
        assert_eq!(decode("YWJj\n").unwrap(), b"abc");
        assert_eq!(decode("YWI=").unwrap(), b"ab");
        assert_eq!(decode("YWI"), Err(0));
        assert_eq!(decode("YWI=\nYWI="), Err(5));
        assert_eq!(decode("YW=I"), Err(2));
    }
}
