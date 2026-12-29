//! NTLMv2 messages, as far as authenticating an HTTP request needs them.

use super::Res;
use crate::backend::web::hmac_md5;

const SIGNATURE: &[u8] = b"NTLMSSP\0";
/// Unicode, target request, NTLM, always sign, extended security, target
/// info, 128 and 56 bit keys.
const FLAGS: u32 = 0x1 | 0x4 | 0x200 | 0x8000 | 0x8_0000 | 0x80_0000 | 0x2000_0000 | 0x8000_0000;

fn wide(s: &str) -> Vec<u8> {
    s.encode_utf16().flat_map(u16::to_le_bytes).collect()
}

pub fn negotiate() -> Vec<u8> {
    let mut m = SIGNATURE.to_vec();
    m.extend(1u32.to_le_bytes());
    m.extend(FLAGS.to_le_bytes());
    // No domain and no workstation: two empty fields.
    m.extend([0; 16]);
    m
}

/// A length-prefixed field of a message.
fn field(m: &[u8], at: usize) -> Option<&[u8]> {
    let len = u16::from_le_bytes(m.get(at..at + 2)?.try_into().ok()?) as usize;
    let off = u32::from_le_bytes(m.get(at + 4..at + 8)?.try_into().ok()?) as usize;
    m.get(off..off.checked_add(len)?)
}

/// Answers the server's challenge.
pub fn authenticate(challenge: &[u8], user: &str, password: &str) -> Res<Vec<u8>> {
    let mut nonce = [0u8; 8];
    getrandom::getrandom(&mut nonce).map_err(|e| e.to_string())?;
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos() / 100) as u64;
    // Windows counts from 1601.
    answer(challenge, user, password, nonce, now + 116_444_736_000_000_000).ok_or_else(|| "the server sent a malformed NTLM challenge".into())
}

fn answer(c: &[u8], user: &str, password: &str, nonce: [u8; 8], now: u64) -> Option<Vec<u8>> {
    if !c.starts_with(SIGNATURE) || c.get(8..12)? != 2u32.to_le_bytes() {
        return None;
    }
    let server = c.get(24..32)?;
    let info = field(c, 40).unwrap_or_default();
    // DOMAIN\user, or user@domain which the server resolves by itself.
    let (domain, user) = user.split_once('\\').unwrap_or(("", user));

    let key = hmac_md5(&md4(&wide(password)), &[&wide(&user.to_uppercase()), &wide(domain)]);
    // The server's own clock, when it sends one, rules out skew.
    let mut stamp = now.to_le_bytes();
    let (mut rest, mut timed) = (info, false);
    while let [a, b, l, h, tail @ ..] = rest {
        let n = u16::from_le_bytes([*l, *h]) as usize;
        let v = tail.get(..n)?;
        match u16::from_le_bytes([*a, *b]) {
            0 => break,
            7 => (stamp, timed) = (v.try_into().ok()?, true),
            _ => {}
        }
        rest = &tail[n..];
    }
    let mut blob = vec![1, 1, 0, 0, 0, 0, 0, 0];
    blob.extend(stamp);
    blob.extend(nonce);
    blob.extend([0; 4]);
    blob.extend(info);
    blob.extend([0; 4]);
    let mut nt = hmac_md5(&key, &[server, &blob]).to_vec();
    nt.extend(&blob);
    let lm = if timed {
        vec![0; 24]
    } else {
        let mut v = hmac_md5(&key, &[server, &nonce]).to_vec();
        v.extend(nonce);
        v
    };

    let parts = [lm, nt, wide(domain), wide(user), Vec::new(), Vec::new()];
    let mut m = SIGNATURE.to_vec();
    m.extend(3u32.to_le_bytes());
    let mut at = 12 + parts.len() * 8 + 4;
    for p in &parts {
        let n = u16::try_from(p.len()).ok()?.to_le_bytes();
        m.extend(n);
        m.extend(n);
        m.extend((at as u32).to_le_bytes());
        at += p.len();
    }
    let flags = u32::from_le_bytes(c.get(20..24)?.try_into().ok()?) & FLAGS;
    m.extend(flags.to_le_bytes());
    parts.iter().for_each(|p| m.extend(p));
    Some(m)
}

/// The password hash NTLM is built on.
fn md4(msg: &[u8]) -> [u8; 16] {
    let mut data = msg.to_vec();
    data.push(0x80);
    data.resize(data.len().next_multiple_of(64) + if data.len() % 64 > 56 { 64 } else { 0 }, 0);
    let n = data.len();
    data[n - 8..].copy_from_slice(&(msg.len() as u64 * 8).to_le_bytes());
    let mut h: [u32; 4] = [0x6745_2301, 0xefcd_ab89, 0x98ba_dcfe, 0x1032_5476];
    for block in data.chunks_exact(64) {
        let x: Vec<u32> = block.chunks_exact(4).map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]])).collect();
        let [mut a, mut b, mut c, mut d] = h;
        for i in 0..48 {
            let (f, k, add, s) = match i / 16 {
                0 => ((b & c) | (!b & d), i, 0, [3, 7, 11, 19]),
                1 => ((b & c) | (b & d) | (c & d), (i % 4) * 4 + (i % 16) / 4, 0x5a82_7999, [3, 5, 9, 13]),
                _ => (b ^ c ^ d, [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15][i % 16], 0x6ed9_eba1, [3, 9, 11, 15]),
            };
            let t = a.wrapping_add(f).wrapping_add(x[k]).wrapping_add(add).rotate_left(s[i % 4]);
            (a, b, c, d) = (d, t, b, c);
        }
        for (h, v) in h.iter_mut().zip([a, b, c, d]) {
            *h = h.wrapping_add(v);
        }
    }
    let mut out = [0; 16];
    out.chunks_exact_mut(4).zip(h).for_each(|(o, v)| o.copy_from_slice(&v.to_le_bytes()));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(b: &[u8]) -> String {
        b.iter().map(|b| format!("{b:02x}")).collect()
    }

    #[test]
    fn md4_matches_the_published_vectors() {
        assert_eq!(hex(&md4(b"")), "31d6cfe0d16ae931b73c59d7e0c089c0");
        assert_eq!(hex(&md4(b"message digest")), "d9130a8164549fe818874806e1c7014b");
        assert_eq!(hex(&md4("1234567890".repeat(8).as_bytes())), "e33b4ddc9c38f2199c3e7b164fcc0536");
        // Lengths around the padding boundary must not lose or add a block.
        assert_eq!(hex(&md4(&wide("Password"))), "a4f49c406510bdcab6824ee7c30fd852");
    }

    /// The worked NTLMv2 example of MS-NLMP 4.2.4.
    #[test]
    fn answers_the_documented_challenge() {
        let info: Vec<u8> = [(2u16, "Domain"), (1, "Server")].iter().flat_map(|(t, s)| {
            let w = wide(s);
            [&t.to_le_bytes()[..], &(w.len() as u16).to_le_bytes(), &w].concat()
        }).chain([0; 4]).collect();
        let mut c = SIGNATURE.to_vec();
        c.extend(2u32.to_le_bytes());
        c.extend([0; 8]);
        c.extend(FLAGS.to_le_bytes());
        c.extend([0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef]);
        c.extend([0; 8]);
        c.extend((info.len() as u16).to_le_bytes());
        c.extend((info.len() as u16).to_le_bytes());
        c.extend(48u32.to_le_bytes());
        c.extend(&info);
        let m = answer(&c, "Domain\\User", "Password", [0xaa; 8], 0).unwrap();
        assert_eq!(hex(&field(&m, 20).unwrap()[..16]), "68cd0ab851e51c96aabc927bebef6a1c");
        assert_eq!(hex(field(&m, 12).unwrap()), "86c35097ac9cec102554764a57cccc19aaaaaaaaaaaaaaaa");
    }
}
