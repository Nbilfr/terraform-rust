//! A client that replays a script of calls against any `terraform` binary, so
//! that the answers of two of them can be compared. Each line of the script is
//! `Service/Method HEX`; `RPC_EXE` and `RPC_SCRIPT` name the two. `RPC_STOP`
//! asks for a stop that many milliseconds into an apply.

use crate::wire::{field, Fields, Msg};
use std::io::{BufRead, Write};

/// Whether bytes are a message from end to end, rather than some other data.
fn is_message(mut b: &[u8]) -> bool {
    fn varint(b: &mut &[u8]) -> Option<u64> {
        let mut n = 0u64;
        for i in 0..10 {
            let (x, rest) = b.split_first()?;
            *b = rest;
            n |= u64::from(x & 0x7f) << (7 * i);
            if x & 0x80 == 0 {
                return Some(n);
            }
        }
        None
    }
    while !b.is_empty() {
        let Some(tag) = varint(&mut b).filter(|t| t >> 3 != 0) else { return false };
        let skip = match tag & 7 {
            0 => varint(&mut b).map(|_| 0),
            1 => Some(8),
            2 => varint(&mut b),
            5 => Some(4),
            _ => None,
        };
        match skip.and_then(|n| b.get(n as usize..)) {
            Some(rest) => b = rest,
            None => return false,
        }
    }
    true
}

/// A message as field numbers and values, however deep it nests.
fn dump(msg: &[u8], depth: usize, out: &mut String) {
    for (n, f) in Fields(msg) {
        let pad = "  ".repeat(depth);
        match f {
            crate::wire::Field::Int(i) => out.push_str(&format!("{pad}{n}: {i}\n")),
            crate::wire::Field::Bytes(b) => match std::str::from_utf8(b) {
                Ok(s) if s.chars().all(|c| !c.is_control() || c == '\n') => out.push_str(&format!("{pad}{n}: {s:?}\n")),
                _ if !is_message(b) => out.push_str(&format!("{pad}{n}: b\"{}\"\n", b.escape_ascii())),
                _ => {
                    out.push_str(&format!("{pad}{n} {{\n"));
                    dump(b, depth + 1, out);
                    out.push_str(&format!("{pad}}}\n"));
                }
            },
        }
    }
}

#[test]
#[ignore = "needs RPC_EXE and RPC_SCRIPT"]
fn replay() {
    let exe = std::env::var("RPC_EXE").expect("RPC_EXE");
    let script = std::fs::read_to_string(std::env::var("RPC_SCRIPT").expect("RPC_SCRIPT")).expect("script");
    let mut child = std::process::Command::new(exe)
        .arg("rpcapi")
        .env(super::COOKIE.0, super::COOKIE.1)
        .env("PLUGIN_PROTOCOL_VERSIONS", "1")
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .expect("start");
    let mut line = String::new();
    std::io::BufReader::new(child.stdout.take().expect("stdout")).read_line(&mut line).expect("handshake");
    let hs = crate::plugin::Handshake::parse(&line, &[1]).expect("handshake line");
    let http = crate::plugin::connect(hs.place, None).expect("connect");
    let mut all = String::new();
    // What earlier calls answered: plan records, and the state they led to.
    let mut plan: Vec<Vec<u8>> = Vec::new();
    let mut state: std::collections::BTreeMap<String, Vec<u8>> = Default::default();
    for call in script.lines().filter(|l| !l.trim().is_empty()) {
        let (path, hex) = call.split_once(' ').unwrap_or((call, ""));
        // Several messages of one request stream are separated by `;`.
        let mut body = Vec::new();
        let items: Vec<Vec<u8>> = match hex.trim() {
            "@plan" => std::mem::take(&mut plan).iter().map(|r| Msg::new().msg(1, r).0).collect(),
            "@state" => state.iter().map(|(k, v)| Msg::new().msg(1, &Msg::new().str(1, k).msg(2, v).0).0).collect(),
            hex => hex.split(';').map(|hex| (0..hex.len() / 2).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex")).collect()).collect(),
        };
        for msg in items {
            body.push(0);
            body.extend((msg.len() as u32).to_be_bytes());
            body.extend(msg);
        }
        all.push_str(&format!("== {path}\n"));
        let http = http.clone();
        let uri = format!("http://localhost/{path}");
        if let Some(ms) = std::env::var("RPC_STOP").ok().filter(|_| path.ends_with("/ApplyStackChanges")).and_then(|s| s.parse().ok()) {
            let http = http.clone();
            std::thread::spawn(move || {
                std::thread::sleep(std::time::Duration::from_millis(ms));
                let uri = "http://localhost/terraform1.setup.Setup/Stop".to_string();
                crate::plugin::wait(async move { crate::plugin::messages(http, uri, vec![0; 5].into(), Vec::new(), |_| true).await })
            });
        }
        let started = std::time::Instant::now();
        let (tx, rx) = std::sync::mpsc::channel();
        let end = crate::plugin::wait(async move {
            crate::plugin::messages(http, uri, body.into(), Vec::new(), |m| tx.send(m).is_ok()).await
        })
        .expect("call");
        if std::env::var_os("RPC_STOP").is_some() {
            eprintln!("{path} took {:?}", started.elapsed());
        }
        for m in rx {
            let of = |n: u32, inner: u32| Fields(field(&m, n).map_or(&[][..], |f| f.bytes())).filter(move |(k, _)| *k == inner).map(|(_, f)| f.bytes().to_vec()).collect::<Vec<_>>();
            if path.ends_with("/PlanStackChanges") {
                plan.extend(of(1, 1));
            } else if path.ends_with("/ApplyStackChanges") {
                for r in of(1, 1) {
                    let key = field(&r, 1).map_or("", |f| f.str()).to_string();
                    match field(&r, 2) {
                        Some(v) => drop(state.insert(key, v.bytes().to_vec())),
                        None => drop(state.remove(&key)),
                    }
                }
            }
            all.push_str("--\n");
            dump(&m, 1, &mut all);
        }
        if let Err(e) = end {
            all.push_str(&format!("!! {e}\n"));
        }
    }
    let _ = child.kill();
    let _ = child.wait();
    std::io::stdout().write_all(format!("<<<\n{all}>>>\n").as_bytes()).expect("print");
}
