//! gzip exactly as Go 1.27's `compress/gzip` writes it at the default level.
//!
//! `base64gzip` results end up in resource arguments, so any difference from the
//! original's bytes would show up as a change in the plan. This follows
//! `compress/flate` (level 6) block for block.

const WINDOW: usize = 65535; // maxStoreBlockSize
const TABLE_BITS: u32 = 15;
const TABLE: usize = 1 << TABLE_BITS;
const MAX_OFFSET: i32 = 1 << 15;
const HISTORY: usize = WINDOW * 5;
const MAX_MATCH: usize = 258;
const LITERALS: usize = 286;
const OFFSETS: usize = 30;
const EOB: usize = 256;
const BAD_CODE: u8 = 255;
const PREDEFINED_MAX: usize = 250;
const FLUSH_AT: usize = 246;
const MATCH: u32 = 1 << 30;
const PENALTY: u32 = 7; // logNewTablePenalty of levels 1 to 6
const CODEGEN_ORDER: [usize; 19] = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
const LENGTH_CODES1: [u8; 256] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 29];
const OFFSET_CODES: [u32; 256] = [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15];
const OFFSET_CODES14: [u32; 256] = [14, 15, 16, 17, 18, 18, 19, 19, 20, 20, 20, 20, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29];
const LENGTH_CODES: [u8; 256] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28];
const LENGTH_EXTRA: [u8; 32] = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0, 0, 0, 0];
const LENGTH_BASE: [u8; 32] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 28, 32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 255, 0, 0, 0];
const OFFSET_EXTRA: [u8; 32] = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14];
const OFFSET_COMBINED: [u32; 32] = [0x0, 0x0, 0x0, 0x0, 0x401, 0x601, 0x802, 0xc02, 0x1003, 0x1803, 0x2004, 0x3004, 0x4005, 0x6005, 0x8006, 0xc006, 0x10007, 0x18007, 0x20008, 0x30008, 0x40009, 0x60009, 0x8000a, 0xc000a, 0x10000b, 0x18000b, 0x20000c, 0x30000c, 0x40000d, 0x60000d, 0x0, 0x0];

/// A Huffman code: the length in the low byte, the reversed bits above it.
type Code = u32;

fn code(bits: u16, len: u8) -> Code {
    len as u32 | (bits as u32) << 8
}

fn clen(c: Code) -> u32 {
    c & 0xff
}

fn reverse(x: u16, bits: u8) -> u16 {
    (x << ((16 - bits) & 15)).reverse_bits()
}

fn le32(b: &[u8], i: usize) -> u32 {
    u32::from_le_bytes(b[i..i + 4].try_into().unwrap_or_default())
}

fn le64(b: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(b[i..i + 8].try_into().unwrap_or_default())
}

fn offset_code(off: u32) -> u32 {
    if off < 256 {
        OFFSET_CODES[off as usize]
    } else {
        OFFSET_CODES14[(off >> 7) as u8 as usize]
    }
}

struct Tokens {
    extra: [u16; 32],
    off: [u16; 32],
    lit: [u16; 256],
    list: Vec<u32>,
}

impl Tokens {
    fn new() -> Tokens {
        Tokens { extra: [0; 32], off: [0; 32], lit: [0; 256], list: Vec::new() }
    }

    fn reset(&mut self) {
        self.list.clear();
        self.extra = [0; 32];
        self.off = [0; 32];
        self.lit = [0; 256];
    }

    fn literals(&mut self, b: &[u8]) {
        for &v in b {
            self.list.push(v as u32);
            self.lit[v as usize] = self.lit[v as usize].wrapping_add(1);
        }
    }

    fn matched(&mut self, mut len: i32, offset: u32) {
        let oc = offset_code(offset);
        let offset = offset | oc << 16;
        while len > 0 {
            let mut l = len;
            if l > 258 {
                l = if l > 258 + 3 { 258 } else { 258 - 3 };
            }
            len -= l;
            let l = (l - 3) as u32;
            self.extra[LENGTH_CODES1[l as u8 as usize] as usize] += 1;
            self.off[(oc & 31) as usize] += 1;
            self.list.push(MATCH | l << 22 | offset);
        }
    }

    fn end(&mut self) {
        self.list.push(EOB as u32);
        self.extra[0] += 1;
    }

    fn estimated_bits(&self, filled: usize) -> usize {
        fn log2(v: f32) -> f32 {
            let mut ux = v.to_bits() as i32;
            let log2 = (((ux >> 23) & 255) - 128) as f32;
            ux &= -0x7f80_0001;
            ux += 127 << 23;
            let u = f32::from_bits(ux as u32);
            log2 + ((-0.344_848_43f32) * u + 2.024_665_8) * u - 0.674_877_59
        }
        let cost = |n: f32, inv: f32| (-log2(n * inv)).max(1.0).min(15.0) * n;
        let (mut shannon, mut bits, mut matches) = (0f32, 0usize, 0usize);
        let total = self.list.len() + filled;
        if total > 0 {
            let inv = 1.0 / total as f32;
            for &v in self.lit.iter().filter(|v| **v > 0) {
                shannon += cost(v as f32, inv);
            }
            shannon += 15.0;
            for (i, &v) in self.extra[1..LITERALS - 256].iter().enumerate() {
                if v > 0 {
                    shannon += cost(v as f32, inv);
                    bits += LENGTH_EXTRA[i & 31] as usize * v as usize;
                    matches += v as usize;
                }
            }
        }
        if matches > 0 {
            let inv = 1.0 / matches as f32;
            for (i, &v) in self.off[..OFFSETS].iter().enumerate() {
                if v > 0 {
                    shannon += cost(v as f32, inv);
                    bits += OFFSET_EXTRA[i & 31] as usize * v as usize;
                }
            }
        }
        shannon as usize + bits
    }
}

#[derive(Clone, Copy, Default)]
struct Pair {
    cur: i32,
    prev: i32,
}

/// The level 6 match finder (`fastEncL6`).
struct Matcher {
    hist: Vec<u8>,
    cur: i32,
    short: Vec<i32>,
    long: Vec<Pair>,
}

fn hash4(u: u64) -> usize {
    ((u as u32).wrapping_mul(2654435761) >> (32 - TABLE_BITS)) as usize
}

fn hash7(u: u64) -> usize {
    ((u << 8).wrapping_mul(58295818150454627) >> (64 - TABLE_BITS)) as usize
}

fn match_len(a: &[u8], b: &[u8]) -> usize {
    a.iter().zip(b).take_while(|(x, y)| x == y).count()
}

impl Matcher {
    fn new() -> Matcher {
        Matcher { hist: Vec::new(), cur: WINDOW as i32, short: vec![0; TABLE], long: vec![Pair::default(); TABLE] }
    }

    fn reset(&mut self) {
        self.cur = self.cur.saturating_add(MAX_OFFSET + self.hist.len() as i32);
        self.hist.clear();
    }

    fn add_block(&mut self, src: &[u8]) -> usize {
        if self.hist.len() + src.len() > HISTORY {
            let drop = self.hist.len() - MAX_OFFSET as usize;
            self.hist.drain(..drop);
            self.cur = self.cur.wrapping_add(drop as i32);
        }
        let s = self.hist.len();
        self.hist.extend_from_slice(src);
        s
    }

    fn long_at(&mut self, h: usize, offset: i32) {
        let e = &mut self.long[h];
        *e = Pair { cur: offset, prev: e.cur };
    }

    /// Length of a match, stopping at the longest a single token can hold.
    fn limited(src: &[u8], s: i32, t: i32) -> i32 {
        let end = (s as usize + MAX_MATCH - 4).min(src.len());
        match_len(&src[s as usize..end], &src[t as usize..]) as i32
    }

    fn unlimited(src: &[u8], s: i32, t: i32) -> i32 {
        match_len(&src[s as usize..], &src[t as usize..]) as i32
    }

    fn encode(&mut self, dst: &mut Tokens, block: &[u8]) {
        const MARGIN: i32 = 11;
        let mut s = self.add_block(block) as i32;
        if block.len() < 13 {
            // Too short to search; the caller sees no matches at all.
            dst.literals(block);
            return;
        }
        // The history is only read from here on.
        let hist = std::mem::take(&mut self.hist);
        let src = hist.as_slice();
        let cur = self.cur;
        let mut next_emit = s;
        let limit = src.len() as i32 - MARGIN;
        let mut cv = le64(src, s as usize);
        let mut repeat = 1i32;
        let near = |s: i32, t: i32| s.wrapping_sub(t) < MAX_OFFSET;
        let same = |v: u32, t: i32| v == le32(src, t as usize);
        'blocks: loop {
            let mut next_s = s;
            let (mut l, mut t);
            loop {
                let (mut hs, mut hl) = (hash4(cv), hash7(cv));
                s = next_s;
                next_s = s + 1 + ((s - next_emit) >> 7);
                if next_s > limit {
                    break 'blocks;
                }
                let short = self.short[hs];
                let mut long = self.long[hl];
                let next = le64(src, next_s as usize);
                let entry = s.wrapping_add(cur);
                self.short[hs] = entry;
                self.long_at(hl, entry);
                hs = hash4(next);
                hl = hash7(next);
                let next_entry = next_s.wrapping_add(cur);
                l = 0;

                t = long.cur.wrapping_sub(cur);
                if near(s, t) {
                    if same(cv as u32, t) {
                        self.short[hs] = next_entry;
                        self.long_at(hl, next_entry);
                        let t2 = long.prev.wrapping_sub(cur);
                        if near(s, t2) && same(cv as u32, t2) {
                            l = Self::limited(src, s + 4, t + 4) + 4;
                            let other = Self::limited(src, s + 4, t2 + 4) + 4;
                            if other > l {
                                t = t2;
                                l = other;
                            }
                        }
                        break;
                    }
                    t = long.prev.wrapping_sub(cur);
                    if near(s, t) && same(cv as u32, t) {
                        self.short[hs] = next_entry;
                        self.long_at(hl, next_entry);
                        break;
                    }
                }

                t = short.wrapping_sub(cur);
                if near(s, t) && same(cv as u32, t) {
                    l = Self::limited(src, s + 4, t + 4) + 4;
                    long = self.long[hl];
                    self.short[hs] = next_entry;
                    self.long_at(hl, next_entry);
                    // Check the last offset used as well.
                    let t2 = s - repeat + 1;
                    if le32(src, t2 as usize) == (cv >> 8) as u32 {
                        let ml = Self::limited(src, s + 5, t2 + 4) + 4;
                        if ml > l {
                            t = t2;
                            l = ml;
                            s += 1;
                            break;
                        }
                    }
                    // A longer one may start at the next position.
                    let mut t2 = long.cur.wrapping_sub(cur);
                    if near(next_s, t2) {
                        if same(next as u32, t2) {
                            let ml = Self::limited(src, next_s + 4, t2 + 4) + 4;
                            if ml > l {
                                t = t2;
                                s = next_s;
                                l = ml;
                            }
                        }
                        t2 = long.prev.wrapping_sub(cur);
                        if near(next_s, t2) && same(next as u32, t2) {
                            let ml = Self::limited(src, next_s + 4, t2 + 4) + 4;
                            if ml > l {
                                t = t2;
                                s = next_s;
                                l = ml;
                            }
                        }
                    }
                    break;
                }
                cv = next;
            }

            if l == 0 {
                l = Self::unlimited(src, s + 4, t + 4) + 4;
            } else if l == MAX_MATCH as i32 {
                l += Self::unlimited(src, s + l, t + l);
            }

            // See whether a match ending further on beats this one.
            let at = s + l;
            if at < limit {
                const SKIP: i32 = 2;
                let e = self.long[hash7(le64(src, at as usize))];
                let mut t2 = e.cur.wrapping_sub(cur).wrapping_sub(l).wrapping_add(SKIP);
                let s2 = s + SKIP;
                let off = s2.wrapping_sub(t2);
                if off < MAX_OFFSET {
                    if off > 0 && t2 >= 0 {
                        let l2 = Self::unlimited(src, s2, t2);
                        if l2 > l {
                            t = t2;
                            l = l2;
                            s = s2;
                        }
                    }
                    t2 = e.prev.wrapping_sub(cur).wrapping_sub(l).wrapping_add(SKIP);
                    let off = s2.wrapping_sub(t2);
                    if off > 0 && off < MAX_OFFSET && t2 >= 0 {
                        let l2 = Self::unlimited(src, s2, t2);
                        if l2 > l {
                            t = t2;
                            l = l2;
                            s = s2;
                        }
                    }
                }
            }

            while t > 0 && s > next_emit && src[t as usize - 1] == src[s as usize - 1] {
                s -= 1;
                t -= 1;
                l += 1;
            }
            if next_emit < s {
                dst.literals(&src[next_emit as usize..s as usize]);
            }
            dst.matched(l, (s - t - 1) as u32);
            repeat = s - t;
            s += l;
            next_emit = s;
            if next_s >= s {
                s = next_s + 1;
            }

            if s >= limit {
                // Index the tail for the block that follows.
                let mut i = next_s + 1;
                while i < src.len() as i32 - 8 {
                    let v = le64(src, i as usize);
                    self.short[hash4(v)] = i.wrapping_add(cur);
                    self.long_at(hash7(v), i.wrapping_add(cur));
                    i += 2;
                }
                break;
            }

            let mut i = next_s + 1;
            while i < s - 1 {
                let v = le64(src, i as usize);
                let entry = i.wrapping_add(cur);
                self.short[hash4(v)] = entry;
                self.long_at(hash7(v), entry);
                self.long_at(hash7(v >> 8), entry.wrapping_add(1));
                i += 2;
            }
            cv = le64(src, s as usize);
        }
        if (next_emit as usize) < src.len() && !dst.list.is_empty() {
            dst.literals(&src[next_emit as usize..]);
        }
        self.hist = hist;
    }
}

struct Huffman {
    codes: Vec<Code>,
}

impl Huffman {
    fn new(n: usize) -> Huffman {
        Huffman { codes: vec![0; n] }
    }

    fn fixed_literals() -> Huffman {
        let codes = (0..LITERALS as u16).map(|ch| {
            let (bits, size) = match ch {
                0..=143 => (ch + 48, 8),
                144..=255 => (ch + 400 - 144, 9),
                256..=279 => (ch - 256, 7),
                _ => (ch + 192 - 280, 8),
            };
            code(reverse(bits, size), size)
        });
        Huffman { codes: codes.collect() }
    }

    fn fixed_offsets() -> Huffman {
        Huffman { codes: (0..30u16).map(|ch| code(reverse(ch, 5), 5)).collect() }
    }

    fn bit_length(&self, freq: &[u16]) -> usize {
        freq.iter().zip(&self.codes).map(|(&f, &c)| f as usize * clen(c) as usize).sum()
    }

    /// Like `bit_length`, or `None` if a symbol in use has no code.
    fn can_encode(&self, freq: &[u16]) -> Option<usize> {
        freq.iter().enumerate().try_fold(0, |n, (i, &f)| match (f, self.codes.get(i)) {
            (0, _) => Some(n),
            (_, Some(&c)) if c != 0 => Some(n + f as usize * clen(c) as usize),
            _ => None,
        })
    }

    /// How many symbols get each code length, for a list sorted by frequency.
    fn bit_counts(list: &[(u16, u16)], max_bits: usize) -> Vec<i32> {
        #[derive(Clone, Copy, Default)]
        struct Level {
            level: usize,
            last: i32,
            next_char: i32,
            next_pair: i32,
            needed: i32,
        }
        const INF: i32 = i32::MAX;
        let n = list.len();
        let freq = |i: usize| list.get(i).map_or(INF, |x| x.1 as i32);
        let max_bits = max_bits.min(n - 1);
        let mut levels = [Level::default(); 17];
        let mut leaves = [[0i32; 16]; 16];
        for level in 1..=max_bits {
            levels[level] = Level { level, last: freq(1), next_char: freq(2), next_pair: freq(0) + freq(1), needed: 0 };
            leaves[level][level] = 2;
            if level == 1 {
                levels[level].next_pair = INF;
            }
        }
        levels[max_bits].needed = 2 * n as i32 - 4;
        let mut level = max_bits;
        while level < 16 {
            let mut l = levels[level];
            if l.next_pair == INF && l.next_char == INF {
                levels[level].needed = 0;
                levels[level + 1].next_pair = INF;
                level += 1;
                continue;
            }
            let prev = l.last;
            if l.next_char < l.next_pair {
                let c = leaves[level][level] + 1;
                l.last = l.next_char;
                leaves[level][level] = c;
                l.next_char = freq(c as usize);
            } else {
                l.last = l.next_pair;
                let save = leaves[level][level];
                leaves[level] = leaves[level - 1];
                leaves[level][level] = save;
                levels[l.level - 1].needed = 2;
            }
            l.needed -= 1;
            levels[level] = l;
            if l.needed == 0 {
                if l.level == max_bits {
                    break;
                }
                levels[l.level + 1].next_pair = prev + l.last;
                level += 1;
            } else {
                while levels[level - 1].needed > 0 {
                    level -= 1;
                }
            }
        }
        let counts = &leaves[max_bits];
        let mut out = vec![0; max_bits + 1];
        for (bits, level) in (1..=max_bits).rev().enumerate() {
            out[bits + 1] = counts[level] - counts[level - 1];
        }
        out
    }

    fn generate(&mut self, freq: &[u16], max_bits: usize) {
        let mut list: Vec<(u16, u16)> = Vec::new();
        for (i, &f) in freq.iter().enumerate() {
            if f != 0 {
                list.push((i as u16, f));
            } else {
                self.codes[i] = 0;
            }
        }
        if list.len() <= 2 {
            for (i, x) in list.iter().enumerate() {
                self.codes[x.0 as usize] = code(i as u16, 1);
            }
            return;
        }
        list.sort_by_key(|x| (x.1 as u32) << 10 | x.0 as u32);
        let counts = Self::bit_counts(&list, max_bits);
        let mut end = list.len();
        let mut next = 0u16;
        for (n, &bits) in counts.iter().enumerate() {
            next = next.wrapping_shl(1);
            if n == 0 || bits == 0 {
                continue;
            }
            let chunk = &mut list[end - bits as usize..end];
            chunk.sort_by_key(|x| x.0);
            for x in chunk.iter() {
                self.codes[x.0 as usize] = code(reverse(next, n as u8), n as u8);
                next = next.wrapping_add(1);
            }
            end -= bits as usize;
        }
    }
}

/// Bits of the output, and the tables of the block that is still open.
struct Writer {
    out: Vec<u8>,
    bits: u64,
    n: u32,
    wrote_huffman: bool,
    lit: Huffman,
    off: Huffman,
    codegen_code: Huffman,
    prev_header: usize,
    lit_freq: [u16; 289],
    off_freq: [u16; 32],
    codegen_freq: [u16; 19],
    codegen: [u8; LITERALS + OFFSETS + 1],
}

impl Writer {
    fn new(out: Vec<u8>) -> Writer {
        Writer { out, bits: 0, n: 0, wrote_huffman: false, lit: Huffman::new(LITERALS), off: Huffman::new(OFFSETS), codegen_code: Huffman::new(19), prev_header: 0, lit_freq: [0; 289], off_freq: [0; 32], codegen_freq: [0; 19], codegen: [0; LITERALS + OFFSETS + 1] }
    }

    fn put(&mut self, bits: u64, n: u32) {
        self.bits |= bits << (self.n & 63);
        self.n += n;
        if self.n >= 48 {
            self.out.extend_from_slice(&self.bits.to_le_bytes()[..6]);
            self.bits >>= 48;
            self.n -= 48;
        }
    }

    fn put_code(&mut self, c: Code) {
        self.put((c >> 8) as u64, clen(c));
    }

    /// Ends a block that was left open for its tables to be used again.
    fn close_block(&mut self) {
        if self.prev_header > 0 {
            self.put_code(self.lit.codes[EOB]);
            self.prev_header = 0;
        }
    }

    fn flush(&mut self) {
        self.close_block();
        while self.n != 0 {
            self.out.push(self.bits as u8);
            self.bits >>= 8;
            self.n = self.n.saturating_sub(8);
        }
        self.bits = 0;
    }

    fn stored_header(&mut self, len: usize, eof: bool) {
        self.close_block();
        if len == 0 && eof {
            self.fixed_header(eof);
            self.put(0, 7);
            self.flush();
            return;
        }
        self.put(eof as u64, 3);
        self.flush();
        self.put(len as u64 & 0xffff, 16);
        self.put(!(len as u16) as u64, 16);
    }

    fn stored(&mut self, input: &[u8], eof: bool) {
        self.stored_header(input.len(), eof);
        while self.n != 0 {
            self.out.push(self.bits as u8);
            self.bits >>= 8;
            self.n -= 8;
        }
        self.out.extend_from_slice(input);
    }

    fn fixed_header(&mut self, eof: bool) {
        self.close_block();
        self.put(if eof { 3 } else { 2 }, 3);
    }

    fn make_codegen(&mut self, lits: usize, offs: usize, fixed_offsets: Option<&Huffman>) {
        self.codegen_freq = [0; 19];
        let offsets = fixed_offsets.unwrap_or(&self.off);
        for i in 0..lits {
            self.codegen[i] = clen(self.lit.codes[i]) as u8;
        }
        for i in 0..offs {
            self.codegen[lits + i] = clen(offsets.codes[i]) as u8;
        }
        let (g, freq) = (&mut self.codegen, &mut self.codegen_freq);
        g[lits + offs] = BAD_CODE;
        let (mut size, mut count, mut out, mut at) = (g[0], 1usize, 0usize, 1usize);
        while size != BAD_CODE {
            let next = g[at];
            at += 1;
            if next == size {
                count += 1;
                continue;
            }
            if size != 0 {
                g[out] = size;
                out += 1;
                freq[size as usize] += 1;
                count -= 1;
                while count >= 3 {
                    let n = count.min(6);
                    g[out] = 16;
                    g[out + 1] = (n - 3) as u8;
                    out += 2;
                    freq[16] += 1;
                    count -= n;
                }
            } else {
                while count >= 11 {
                    let n = count.min(138);
                    g[out] = 18;
                    g[out + 1] = (n - 11) as u8;
                    out += 2;
                    freq[18] += 1;
                    count -= n;
                }
                if count >= 3 {
                    g[out] = 17;
                    g[out + 1] = (count - 3) as u8;
                    out += 2;
                    freq[17] += 1;
                    count = 0;
                }
            }
            for _ in 0..count {
                g[out] = size;
                out += 1;
                freq[size as usize] += 1;
            }
            size = next;
            count = 1;
        }
        g[out] = BAD_CODE;
        let freq = self.codegen_freq;
        self.codegen_code.generate(&freq, 7);
    }

    fn codegen_count(&self) -> usize {
        let mut n = 19;
        while n > 4 && self.codegen_freq[CODEGEN_ORDER[n - 1]] == 0 {
            n -= 1;
        }
        n
    }

    fn header_size(&self) -> usize {
        let f = &self.codegen_freq;
        3 + 5 + 5 + 4 + 3 * self.codegen_count() + self.codegen_code.bit_length(f) + f[16] as usize * 2 + f[17] as usize * 3 + f[18] as usize * 7
    }

    fn dynamic_header(&mut self, lits: usize, offs: usize, eof: bool) {
        let gens = self.codegen_count();
        self.put(if eof { 5 } else { 4 }, 3);
        self.put((lits - 257) as u64, 5);
        self.put((offs - 1) as u64, 5);
        self.put((gens - 4) as u64, 4);
        for i in 0..gens {
            self.put(clen(self.codegen_code.codes[CODEGEN_ORDER[i]]) as u64, 3);
        }
        let mut i = 0;
        while self.codegen[i] != BAD_CODE {
            let w = self.codegen[i];
            i += 1;
            self.put_code(self.codegen_code.codes[w as usize]);
            let extra = match w {
                16 => 2,
                17 => 3,
                18 => 7,
                _ => continue,
            };
            self.put(self.codegen[i] as u64, extra);
            i += 1;
        }
    }

    fn extra_bits(&self) -> usize {
        let lengths = self.lit_freq[257..LITERALS].iter().enumerate().map(|(i, &n)| n as usize * LENGTH_EXTRA[i & 31] as usize);
        let offsets = self.off_freq[..OFFSETS].iter().enumerate().map(|(i, &n)| n as usize * OFFSET_EXTRA[i & 31] as usize);
        lengths.chain(offsets).sum()
    }

    fn fixed_size(&self, extra: usize) -> usize {
        3 + Huffman::fixed_literals().bit_length(&self.lit_freq[..LITERALS]) + Huffman::fixed_offsets().bit_length(&self.off_freq[..OFFSETS]) + extra
    }

    fn generate(&mut self) {
        let lit = self.lit_freq;
        self.lit.generate(&lit[..LITERALS], 15);
        let off = self.off_freq;
        self.off.generate(&off[..OFFSETS], 15);
    }

    fn write_tokens(&mut self, list: &[u32], lit: &[Code], off: &[Code]) {
        let (list, deferred) = match list.split_last() {
            Some((&last, rest)) if last == EOB as u32 => (rest, true),
            _ => (list, false),
        };
        for &t in list {
            if t < 256 {
                self.put_code(lit[t as usize]);
                continue;
            }
            let length = (t >> 22) as u8;
            let lc = (LENGTH_CODES[length as usize] & 31) as usize;
            self.put_code(lit[257 + lc]);
            if lc >= 8 {
                self.put((length as i32 - LENGTH_BASE[lc] as i32) as u64, LENGTH_EXTRA[lc] as u32);
            }
            let offset = t & ((1 << 22) - 1);
            let oc = ((offset >> 16) & 31) as usize;
            self.put_code(off[oc]);
            if oc >= 4 {
                let comb = OFFSET_COMBINED[oc];
                self.put((offset.wrapping_sub(comb >> 8) & 0xffff) as u64, comb & 0xff);
            }
        }
        if deferred {
            self.put_code(lit[EOB]);
        }
    }

    fn write_fixed(&mut self, t: &mut Tokens, eof: bool, sync: bool) {
        self.fixed_header(eof);
        if !sync {
            t.end();
        }
        let (lit, off) = (Huffman::fixed_literals(), Huffman::fixed_offsets());
        self.write_tokens(&t.list, &lit.codes, &off.codes);
    }

    fn can_reuse(&self, t: &Tokens) -> bool {
        let fits = |freq: &[u16], codes: &[Code]| freq.iter().zip(codes).all(|(&f, &c)| f == 0 || c != 0);
        fits(&t.off[..OFFSETS], &self.off.codes) && fits(&t.extra[..LITERALS - 256], &self.lit.codes[256..]) && fits(&t.lit, &self.lit.codes)
    }

    fn block_dynamic(&mut self, t: &mut Tokens, eof: bool, input: &[u8], sync: bool) {
        let sync = sync || eof;
        if sync {
            t.end();
        } else {
            t.extra[0] = 1;
        }
        if (self.wrote_huffman || eof) && self.prev_header > 0 {
            self.close_block();
            self.wrote_huffman = false;
        }
        if self.prev_header > 0 && !self.can_reuse(t) {
            self.close_block();
        }

        self.lit_freq[..256].copy_from_slice(&t.lit);
        self.lit_freq[256..288].copy_from_slice(&t.extra);
        self.off_freq = t.off;
        let (mut lits, mut offs) = (0, 0);
        if !t.list.is_empty() {
            lits = self.lit_freq.iter().rposition(|&f| f != 0).map_or(0, |i| i + 1);
            offs = self.off_freq.iter().rposition(|&f| f != 0).map_or(0, |i| i + 1);
            if offs == 0 {
                self.off_freq[0] = 1;
                offs = 1;
            }
        }

        let stored_size = (input.len() <= WINDOW).then(|| (input.len() + 5) * 8);
        let extra = if stored_size.is_some() || self.prev_header > 0 { self.extra_bits() } else { 0 };
        let mut size = 0;
        if self.prev_header > 0 {
            let mut new = self.prev_header + t.estimated_bits(0);
            new += clen(self.lit.codes[EOB]) as usize + (new >> PENALTY);
            let reuse = self.lit.bit_length(&self.lit_freq) + self.off.bit_length(&self.off_freq) + extra;
            if new < reuse {
                self.close_block();
                size = new;
            } else {
                size = reuse;
            }
            if t.list.len() < PREDEFINED_MAX && self.fixed_size(extra) + 7 < size {
                if stored_size.is_some_and(|s| s <= size) {
                    return self.stored(input, eof);
                }
                return self.write_fixed(t, eof, sync);
            }
            if stored_size.is_some_and(|s| s <= size) {
                return self.stored(input, eof);
            }
        }

        if self.prev_header == 0 {
            self.lit_freq[EOB] = 1;
            self.generate();
            self.make_codegen(lits, offs, None);
            size = self.header_size() + self.lit.bit_length(&self.lit_freq) + self.off.bit_length(&self.off_freq) + extra;
            if t.list.len() < PREDEFINED_MAX {
                let fixed = self.fixed_size(extra);
                if fixed <= size {
                    if stored_size.is_some_and(|s| s <= fixed) {
                        return self.stored(input, eof);
                    }
                    return self.write_fixed(t, eof, sync);
                }
            }
            if stored_size.is_some_and(|s| s <= size) {
                return self.stored(input, eof);
            }
            self.dynamic_header(lits, offs, eof);
            if !sync {
                self.prev_header = self.header_size();
            }
            self.wrote_huffman = false;
        }

        if sync {
            self.prev_header = 0;
        }
        let (lit, off) = (self.lit.codes.clone(), self.off.codes.clone());
        self.write_tokens(&t.list, &lit, &off);
    }

    fn block_huff(&mut self, eof: bool, input: &[u8], sync: bool) {
        const LITS: usize = EOB + 1;
        self.lit_freq = [0; 289];
        if !self.wrote_huffman {
            self.off_freq = [0; 32];
        }
        for &b in input {
            self.lit_freq[b as usize] = self.lit_freq[b as usize].wrapping_add(1);
        }
        let stored_size = (input.len() <= WINDOW).then(|| (input.len() + 5) * 8);
        if stored_size.is_some() && input.len() > 1024 {
            let avg = input.len() as f64 / 256.0;
            let max = (input.len() * 2) as f64;
            let mut spread = 0f64;
            for &v in &self.lit_freq[..256] {
                let d = v as f64 - avg;
                spread += d * d;
                if spread >= max {
                    break;
                }
            }
            if spread < max {
                return self.stored(input, eof);
            }
        }
        self.lit_freq[EOB] = 1;
        let mut tmp = Huffman::new(LITERALS);
        tmp.generate(&self.lit_freq[..LITS], 15);
        let est = tmp.can_encode(&self.lit_freq[..LITS]).map(|mut est| {
            est += self.prev_header;
            if self.prev_header == 0 {
                est += 70 * 8;
            }
            est + (est >> PENALTY)
        });
        let est = est.unwrap_or(i32::MAX as usize);
        if stored_size.is_some_and(|s| s <= est) {
            return self.stored(input, eof);
        }
        if self.prev_header > 0 && self.lit.can_encode(&self.lit_freq[..256]).is_none_or(|reuse| est < reuse) {
            self.close_block();
        }
        if self.prev_header == 0 {
            self.lit = tmp;
            let mut offsets = Huffman::new(OFFSETS);
            let mut one = [0u16; OFFSETS];
            one[0] = 1;
            offsets.generate(&one, 15);
            self.make_codegen(LITS, 1, Some(&offsets));
            self.dynamic_header(LITS, 1, eof);
            self.wrote_huffman = true;
            self.prev_header = self.header_size();
        }
        for &b in input {
            self.put_code(self.lit.codes[b as usize]);
        }
        if eof || sync {
            self.put_code(self.lit.codes[EOB]);
            self.prev_header = 0;
            self.wrote_huffman = false;
        }
    }
}

struct Compressor {
    w: Writer,
    matcher: Matcher,
    tokens: Tokens,
    window: Vec<u8>,
    sync: bool,
}

impl Compressor {
    /// `deflateFast`: compresses the window once it is full, or when asked to.
    fn step(&mut self) {
        let n = self.window.len();
        if n < WINDOW {
            if !self.sync {
                return;
            }
            if n < 128 {
                if n == 0 {
                    return;
                }
                if n <= 32 {
                    self.w.stored(&self.window, false);
                } else {
                    self.w.block_huff(false, &self.window, true);
                }
                self.tokens.reset();
                self.window.clear();
                self.matcher.reset();
                return;
            }
        }
        self.matcher.encode(&mut self.tokens, &self.window);
        let tokens = self.tokens.list.len();
        if tokens == 0 {
            self.w.stored(&self.window, false);
        } else if tokens > n - (n >> 4) {
            self.w.block_huff(false, &self.window, self.sync);
        } else {
            self.w.block_dynamic(&mut self.tokens, false, &self.window, self.sync);
        }
        self.tokens.reset();
        self.window.clear();
    }
}

fn crc32(data: &[u8]) -> u32 {
    let mut c = flate2::Crc::new();
    c.update(data);
    c.sum()
}

/// What `gzip.NewWriter`, one `Write`, `Flush` and `Close` produce.
pub fn gzip(mut data: &[u8]) -> Vec<u8> {
    let header = vec![0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 0xff];
    let (crc, size) = (crc32(data), data.len() as u32);
    let mut c = Compressor { w: Writer::new(header), matcher: Matcher::new(), tokens: Tokens::new(), window: Vec::new(), sync: false };
    while !data.is_empty() {
        if c.window.len() == WINDOW {
            c.step();
        }
        let n = (WINDOW - c.window.len()).min(data.len());
        c.window.extend_from_slice(&data[..n]);
        data = &data[n..];
    }
    c.sync = true;
    c.step();
    c.w.stored_header(0, false);
    c.w.flush();
    c.step();
    c.w.stored_header(0, true);
    c.w.flush();
    let mut out = c.w.out;
    out.extend(crc.to_le_bytes());
    out.extend(size.to_le_bytes());
    out
}
