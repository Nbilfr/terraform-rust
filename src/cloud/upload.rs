//! Packs a configuration directory into the archive the server unpacks,
//! leaving out what `.terraformignore` names.

use std::io::Write;
use std::path::Path;

struct Rule {
    pattern: regex::Regex,
    keep: bool,
}

/// Translates a pattern of `.terraformignore`, which follows `.gitignore`.
fn rule(line: &str) -> Option<Rule> {
    let (keep, mut p) = line.strip_prefix('!').map_or((false, line), |r| (true, r));
    if p.is_empty() || line.starts_with('#') {
        return None;
    }
    let dir = p.ends_with('/');
    p = p.trim_end_matches('/');
    let anchored = p.starts_with('/') || (p.contains('/') && !p.starts_with("**/"));
    p = p.trim_start_matches('/');
    let mut re = String::from(if anchored { "^" } else { "^(?:.*/)?" });
    let mut chars = p.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '*' if chars.peek() == Some(&'*') => {
                chars.next();
                if chars.peek() == Some(&'/') {
                    chars.next();
                    re += "(?:.*/)?";
                } else {
                    re += ".*";
                }
            }
            '*' => re += "[^/]*",
            '?' => re += "[^/]",
            c => re += &regex::escape(&c.to_string()),
        }
    }
    // A directory pattern names the directory and everything inside it.
    re += if dir { "/.*$" } else { "(?:/.*)?$" };
    Some(Rule { pattern: regex::Regex::new(&re).ok()?, keep })
}

fn rules(root: &Path) -> Vec<Rule> {
    let own = std::fs::read_to_string(root.join(".terraformignore")).unwrap_or_default();
    [".git/", ".terraform/", "!.terraform/modules/"].into_iter().chain(own.lines().map(str::trim)).filter_map(rule).collect()
}

fn ignored(rules: &[Rule], path: &str) -> bool {
    rules.iter().fold(false, |out, r| if r.pattern.is_match(path) { !r.keep } else { out })
}

fn header(name: &str, size: u64, mode: u32, kind: u8) -> [u8; 512] {
    let mut h = [0u8; 512];
    let n = name.len().min(100);
    h[..n].copy_from_slice(&name.as_bytes()[..n]);
    h[100..108].copy_from_slice(format!("{mode:07o}\0").as_bytes());
    h[108..116].copy_from_slice(b"0000000\0");
    h[116..124].copy_from_slice(b"0000000\0");
    h[124..136].copy_from_slice(format!("{size:011o}\0").as_bytes());
    h[136..148].copy_from_slice(format!("{:011o}\0", crate::funcs::now().max(0)).as_bytes());
    h[148..156].copy_from_slice(b"        ");
    h[156] = kind;
    h[257..265].copy_from_slice(b"ustar\x0000");
    let sum: u32 = h.iter().map(|b| u32::from(*b)).sum();
    h[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
    h
}

fn entry(out: &mut impl Write, name: &str, data: &[u8], mode: u32, kind: u8) -> std::io::Result<()> {
    if name.len() > 100 {
        // GNU extension: the full name travels in an entry of its own.
        let mut long = name.as_bytes().to_vec();
        long.push(0);
        out.write_all(&header("././@LongLink", long.len() as u64, 0o644, b'L'))?;
        out.write_all(&long)?;
        out.write_all(&[0; 512][..(512 - long.len() % 512) % 512])?;
    }
    out.write_all(&header(name, data.len() as u64, mode, kind))?;
    out.write_all(data)?;
    out.write_all(&[0; 512][..(512 - data.len() % 512) % 512])
}

fn walk(out: &mut impl Write, root: &Path, dir: &str, rules: &[Rule], seen: &mut u32) -> std::io::Result<()> {
    let mut list: Vec<_> = std::fs::read_dir(root.join(dir))?.collect::<Result<_, _>>()?;
    list.sort_by_key(|e| e.file_name());
    for e in list {
        let name = e.file_name().to_string_lossy().into_owned();
        let path = if dir.is_empty() { name } else { format!("{dir}/{name}") };
        let meta = std::fs::metadata(e.path())?;
        if meta.is_dir() {
            // Look inside even when ignored: a later rule may keep something.
            if !ignored(rules, &format!("{path}/")) || path == ".terraform" {
                if !ignored(rules, &format!("{path}/")) {
                    entry(out, &format!("{path}/"), &[], 0o755, b'5')?;
                }
                *seen += 1;
                if *seen > 100_000 {
                    return Err(std::io::Error::other("too many directories, or a link that leads back into itself"));
                }
                walk(out, root, &path, rules, seen)?;
            }
        } else if meta.is_file() && !ignored(rules, &path) {
            entry(out, &path, &std::fs::read(e.path())?, 0o644, b'0')?;
        }
    }
    Ok(())
}

/// A gzipped tar of the directory.
pub fn pack(root: &Path) -> Result<Vec<u8>, String> {
    let mut tar = Vec::new();
    let fail = |e: std::io::Error| e.to_string();
    walk(&mut tar, root, "", &rules(root), &mut 0).map_err(fail)?;
    tar.extend_from_slice(&[0; 1024]);
    crate::backend::web::gzip(&tar)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ignore_rules_follow_gitignore() {
        let r: Vec<Rule> = [".git/", ".terraform/", "!.terraform/modules/", "*.log", "/secret", "a/**/b"].into_iter().filter_map(rule).collect();
        for (path, out) in [("x/.git/config", true), (".terraform/providers/p", true), (".terraform/modules/m.tf", false), ("d/x.log", true), ("secret", true), ("d/secret", false), ("a/b", true), ("a/x/y/b", true), ("main.tf", false)] {
            assert_eq!(ignored(&r, path), out, "{path}");
        }
    }
}
