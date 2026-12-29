//! The `cidr*` functions, with the address arithmetic Terraform inherits from
//! Go's `net` package and the `go-cidr` library.
//!
//! Some of that arithmetic is surprising and configurations can depend on it, so
//! it is reproduced rather than corrected: a negative subnet number is combined
//! in two's complement, an IPv4-mapped IPv6 prefix is half IPv4 and half IPv6,
//! and `cidrsubnets` reports running out of space as soon as an address wraps.

use crate::eval::FnErr;
use num_bigint::{BigInt, Sign};
use std::net::{Ipv4Addr, Ipv6Addr};

/// A network as `ParseCIDR` returns it: the masked address and prefix length.
#[derive(Clone, Copy, Debug)]
pub struct Net {
    ip: u128,
    prefix: u32,
    /// 32 for an address written as IPv4, 128 for one written as IPv6.
    bits: u32,
}

fn all(bits: u32) -> u128 {
    if bits == 32 {
        u32::MAX as u128
    } else {
        u128::MAX
    }
}

fn mask(prefix: u32, bits: u32) -> u128 {
    if prefix == 0 {
        0
    } else {
        all(bits) & (all(bits) << (bits - prefix))
    }
}

/// Whether a 16-byte address is one that stands for an IPv4 address.
fn mapped(ip: u128) -> bool {
    ip >> 32 == 0xffff
}

/// Go's `IP.String`: a mapped address is written as IPv4.
fn show_ip(ip: u128, bits: u32) -> String {
    if bits == 32 || mapped(ip) {
        Ipv4Addr::from(ip as u32).to_string()
    } else {
        Ipv6Addr::from(ip).to_string()
    }
}

/// Go's `IPNet.String`.
fn show_net(ip: u128, prefix: u32, bits: u32) -> String {
    if bits == 128 && mapped(ip) {
        // Only the last four bytes of the mask describe an IPv4 address.
        return format!("{}/{}", show_ip(ip, bits), prefix.saturating_sub(96));
    }
    format!("{}/{prefix}", show_ip(ip, bits))
}

/// Like Terraform, leading zeros in IPv4 octets are accepted.
pub fn parse(text: &str) -> Option<Net> {
    let (address, prefix) = text.split_once('/')?;
    let (ip, bits) = if address.contains(':') {
        (u128::from(address.parse::<Ipv6Addr>().ok()?), 128)
    } else {
        let octets: Vec<&str> = address.split('.').map(|o| match o.trim_start_matches('0') {
            "" if !o.is_empty() => "0",
            trimmed => trimmed,
        }).collect();
        (u32::from(octets.join(".").parse::<Ipv4Addr>().ok()?) as u128, 32)
    };
    let digits = !prefix.is_empty() && prefix.bytes().all(|c| c.is_ascii_digit());
    let prefix: u32 = prefix.parse().ok().filter(|p| digits && *p <= bits)?;
    Some(Net { ip: ip & mask(prefix, bits), prefix, bits })
}

fn invalid(text: &str) -> String {
    format!("invalid CIDR expression: invalid CIDR address: {text}")
}

fn network(text: &str) -> Result<Net, FnErr> {
    parse(text).ok_or_else(|| FnErr::new(invalid(text)))
}

/// Combines a network address with `num` shifted into place, as `go-cidr` does.
/// A negative number is taken in two's complement and the result's magnitude used.
fn insert(ip: u128, num: &BigInt, shift: u32, bits: u32) -> u128 {
    let combined = BigInt::from(ip) | (num << shift);
    let magnitude = combined.magnitude().to_bytes_be();
    let width = (bits / 8) as usize;
    let tail = &magnitude[magnitude.len().saturating_sub(width)..];
    tail.iter().fold(0u128, |v, b| v << 8 | u128::from(*b))
}

pub fn host(text: &str, num: &BigInt) -> Result<String, FnErr> {
    let net = network(text)?;
    let max = (BigInt::from(1) << (net.bits - net.prefix)) - 1;
    let mut num = num.clone();
    let mut size = num.clone();
    if num.sign() == Sign::Minus {
        size = -&num - 1;
        num = &max - &size;
    }
    if size > max {
        return Err(FnErr::new(format!("prefix of {} does not accommodate a host numbered {num}", net.prefix)));
    }
    // An address that is IPv4, however it was written, is filled from bit 32 down.
    let length = if net.bits == 32 || mapped(net.ip) { 32 } else { 128 };
    Ok(show_ip(insert(net.ip, &num, net.bits - length, net.bits), net.bits))
}

pub fn netmask(text: &str) -> Result<String, FnErr> {
    let net = network(text)?;
    if net.bits == 128 && !mapped(net.ip) {
        return Err(FnErr::new(format!("IPv6 addresses cannot have a netmask: {text}")));
    }
    Ok(show_ip(mask(net.prefix, net.bits), net.bits))
}

pub fn subnet(text: &str, new: i64, num: &BigInt) -> Result<String, FnErr> {
    let net = network(text)?;
    let total = i128::from(net.prefix) + i128::from(new);
    if total > i128::from(net.bits) {
        return Err(FnErr::new(format!("insufficient address space to extend prefix of {} by {new}", net.prefix)));
    }
    // The comparison is unsigned, so no number is too large for negative `new`.
    if num.bits() > new as u64 {
        return Err(FnErr::new(format!("prefix extension of {new} does not accommodate a subnet numbered {num}")));
    }
    let Ok(total) = u32::try_from(total) else { return Ok("<nil>".into()) };
    Ok(show_net(insert(net.ip, num, net.bits - total, net.bits), total, net.bits))
}

/// The address family `go-cidr` works in once it has a network in hand.
fn family(net: &Net) -> (u128, u32) {
    if net.bits == 128 && mapped(net.ip) {
        (net.ip & u128::from(u32::MAX), 32)
    } else {
        (net.ip, net.bits)
    }
}

/// Carves consecutive networks, each `lengths[i]` bits longer than `text`.
pub fn subnets(text: &str, lengths: &[BigInt]) -> Result<Vec<String>, FnErr> {
    let base = parse(text).ok_or_else(|| FnErr::arg(0, invalid(text)))?;
    let number = |i: usize| {
        i64::try_from(&lengths[i]).map_err(|_| FnErr::arg(i + 1, "value must be a whole number, between -9223372036854775808 and 9223372036854775807"))
    };
    let Some(first) = (!lengths.is_empty()).then(|| number(0)).transpose()? else { return Ok(Vec::new()) };
    let (start, width) = family(&base);
    // A network is `None` when its length does not fit the family, which Go
    // shows as `<nil>`.
    let mut current: Option<(u128, u32)> = {
        let length = first.saturating_add(i64::from(base.prefix));
        u32::try_from(length).ok().filter(|l| *l <= width).map(|l| (start.wrapping_sub(1) & all(width) & mask(l, width), l))
    };
    let mut out = Vec::new();
    for i in 0..lengths.len() {
        let extend = number(i)?;
        let arg = i + 1;
        if extend < 1 {
            return Err(FnErr::arg(arg, "must extend prefix by at least one bit"));
        }
        if extend > 32 {
            return Err(FnErr::arg(arg, "may not extend prefix by more than 32 bits"));
        }
        let length = extend as u32 + base.prefix;
        if length > base.bits {
            let family = if base.bits == 32 { "IPv4" } else { "IPv6" };
            return Err(FnErr::arg(arg, format!("would extend prefix to {length} bits, which is too long for an {family} address")));
        }
        let shown = current.map_or_else(|| "<nil>".to_string(), |(ip, l)| show_net(ip, l, width));
        let full = || FnErr::arg(arg, format!("not enough remaining address space for a subnet with a prefix of {length} bits after {shown}"));
        // The next network starts after the block of the new size that holds the
        // last address of the one before.
        let next = current.filter(|_| length <= width).map(|(ip, l)| {
            let last = ip | (all(width) & !mask(l, width));
            let end = (last & mask(length, width)) | (all(width) & !mask(length, width));
            let after = end.wrapping_add(1) & all(width);
            (after & mask(length, width), after == 0)
        });
        let Some((ip, wrapped)) = next else { return Err(full()) };
        let inside = if width == base.bits { ip & mask(base.prefix, width) == base.ip } else { base.prefix <= 96 || ip & mask(base.prefix - 96, 32) == start };
        if wrapped || !inside {
            return Err(full());
        }
        current = Some((ip, length));
        out.push(show_net(ip, length, width));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matches_go_on_the_odd_cases() {
        let n = |v: i64| BigInt::from(v);
        assert_eq!(subnet("10.0.0.0/8", 2, &n(-1)).unwrap(), "0.64.0.0/10");
        assert_eq!(subnet("10.0.0.0/8", -1, &n(0)).unwrap(), "10.0.0.0/7");
        assert_eq!(host("::ffff:1.2.3.4/120", &n(1)).unwrap(), "0:1::ffff:102:300");
        assert_eq!(subnet("::ffff:1.2.3.4/120", 1, &n(1)).unwrap(), "1.2.3.128/25");
        assert!(subnets("::/0", &[n(2), n(2)]).unwrap_err().msg.ends_with("after c000::/2"));
        assert_eq!(subnets("10.1.0.0/16", &[n(4), n(4), n(8), n(4)]).unwrap(), ["10.1.0.0/20", "10.1.16.0/20", "10.1.32.0/24", "10.1.48.0/20"]);
    }
}
