//! Just enough OpenPGP to check the detached RSA signatures on provider
//! checksum files.

use base64::Engine;
use num_bigint::BigUint;
use sha1::Sha1;
use sha2::{Digest, Sha256, Sha384, Sha512};

pub struct Key {
    pub fingerprint: [u8; 20],
    n: BigUint,
    e: BigUint,
}

impl Key {
    pub fn id(&self) -> String {
        self.fingerprint[12..].iter().map(|b| format!("{b:02X}")).collect()
    }
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (a, b) = self.0.split_at_checked(n)?;
        self.0 = b;
        Some(a)
    }

    fn uint(&mut self, n: usize) -> Option<usize> {
        Some(self.take(n)?.iter().fold(0, |a, b| a << 8 | *b as usize))
    }

    fn mpi(&mut self) -> Option<BigUint> {
        let bits = self.uint(2)?;
        Some(BigUint::from_bytes_be(self.take(bits.div_ceil(8))?))
    }

    /// Next packet as its tag and body. Partial lengths are not supported.
    fn packet(&mut self) -> Option<(u8, &'a [u8])> {
        let h = self.uint(1)? as u8;
        if h & 0x80 == 0 {
            return None;
        }
        let (tag, len) = if h & 0x40 != 0 {
            let len = match self.uint(1)? {
                l @ 0..=191 => l,
                l @ 192..=223 => ((l - 192) << 8) + self.uint(1)? + 192,
                255 => self.uint(4)?,
                _ => return None,
            };
            (h & 0x3f, len)
        } else {
            let len = match h & 3 {
                0 => self.uint(1)?,
                1 => self.uint(2)?,
                2 => self.uint(4)?,
                _ => self.0.len(),
            };
            (h >> 2 & 0xf, len)
        };
        Some((tag, self.take(len)?))
    }
}

fn dearmor(s: &str) -> Option<Vec<u8>> {
    let body = s.split_once("-----BEGIN PGP")?.1.split_once('\n')?.1;
    let body = body.split_once("-----END PGP")?.0.replace('\r', "");
    // Armor headers, if any, end at the first blank line.
    let body = body.split_once("\n\n").map_or(body.as_str(), |(_, b)| b);
    let data: String = body.lines().map(str::trim).filter(|l| !l.starts_with('=')).collect();
    base64::engine::general_purpose::STANDARD.decode(data).ok()
}

/// RSA keys and subkeys in an armored public key block.
pub fn keys(armored: &str) -> Vec<Key> {
    let Some(data) = dearmor(armored) else { return Vec::new() };
    let mut r = Reader(&data);
    let mut out = Vec::new();
    while let Some((tag, body)) = r.packet() {
        if !matches!(tag, 6 | 14) || body.first() != Some(&4) || !matches!(body.get(5), Some(1 | 3)) {
            continue;
        }
        let mut k = Reader(&body[6..]);
        if let (Some(n), Some(e)) = (k.mpi(), k.mpi()) {
            let len = (body.len() as u16).to_be_bytes();
            let fp = Sha1::new().chain_update([0x99]).chain_update(len).chain_update(body).finalize();
            out.push(Key { fingerprint: fp.into(), n, e });
        }
    }
    out
}

/// Returns the key that made a valid detached signature over `data`.
pub fn verify<'k>(keys: &'k [Key], data: &[u8], sig: &[u8]) -> Option<&'k Key> {
    let mut packets = Reader(sig);
    while let Some((tag, body)) = packets.packet() {
        if tag != 2 {
            continue;
        }
        let mut r = Reader(body);
        // Version 4, over a binary document, RSA.
        let head = r.take(4)?;
        if head[0] != 4 || head[1] != 0 || !matches!(head[2], 1 | 3) {
            continue;
        }
        let hashed_len = r.uint(2)?;
        r.take(hashed_len)?;
        let hashed = body.get(..6 + hashed_len)?;
        let unhashed = r.uint(2)?;
        r.take(unhashed)?;
        r.take(2)?;
        let s = r.mpi()?;
        let trailer = [&[4, 0xff][..], &(hashed.len() as u32).to_be_bytes()].concat();
        let parts = [data, hashed, &trailer];
        let (prefix, digest): (&[u8], Vec<u8>) = match head[3] {
            8 => (&[0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05, 0x00, 0x04, 0x20], digest::<Sha256>(&parts)),
            9 => (&[0x30, 0x41, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02, 0x05, 0x00, 0x04, 0x30], digest::<Sha384>(&parts)),
            10 => (&[0x30, 0x51, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03, 0x05, 0x00, 0x04, 0x40], digest::<Sha512>(&parts)),
            _ => continue,
        };
        for k in keys {
            let size = k.n.bits().div_ceil(8) as usize;
            // Weak keys are never trusted.
            if size < 256 || s >= k.n {
                continue;
            }
            // Rebuild the whole expected PKCS#1 v1.5 block and compare, rather
            // than parsing the attacker-controlled one.
            let mut want = vec![0, 1];
            want.resize(size - prefix.len() - digest.len() - 1, 0xff);
            want.push(0);
            want.extend_from_slice(prefix);
            want.extend_from_slice(&digest);
            if s.modpow(&k.e, &k.n) == BigUint::from_bytes_be(&want) {
                return Some(k);
            }
        }
    }
    None
}

fn digest<D: Digest>(parts: &[&[u8]]) -> Vec<u8> {
    parts.iter().fold(D::new(), |h, p| h.chain_update(p)).finalize().to_vec()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn garbage_never_verifies() {
        assert!(keys("nonsense").is_empty());
        assert!(keys("-----BEGIN PGP X-----\n\nAAAA\n-----END PGP X-----").is_empty());
        assert!(verify(&[], b"x", &[0x89, 0xff, 0xff]).is_none());
        assert!(verify(&[], b"x", &[0xc2, 3, 4, 0, 1]).is_none());
    }
}
