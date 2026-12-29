#![allow(dead_code)]
// What cannot be printed is dropped. The standard macros panic when the reader
// has gone away or the disk is full, which would abandon an apply half way.
// These stand in for them in every module declared below.
macro_rules! emit {
    ($to:ident, $($t:tt)*) => {{
        let _ = std::io::Write::write_fmt(&mut std::io::$to(), format_args!($($t)*));
    }};
}
macro_rules! print {
    ($($t:tt)*) => { emit!(stdout, $($t)*) };
}
macro_rules! println {
    () => { emit!(stdout, "\n") };
    ($($t:tt)*) => { emit!(stdout, "{}\n", format_args!($($t)*)) };
}
macro_rules! eprint {
    ($($t:tt)*) => { emit!(stderr, $($t)*) };
}
macro_rules! eprintln {
    () => { emit!(stderr, "\n") };
    ($($t:tt)*) => { emit!(stderr, "{}\n", format_args!($($t)*)) };
}
mod actions;
mod analysis;
mod apply;
mod backend;
mod cidr;
mod cli;
mod codepages;
mod cliconf;
mod cloud;
mod commands;
mod config;
mod core;
mod decode;
mod diag;
mod dot;
mod early;
mod ephemeral;
mod eval;
mod fmt;
mod funcs;
mod genconfig;
mod getter;
mod godeflate;
mod gobase64;
mod goregex;
mod gotime;
mod graph;
mod hcl;
mod imports;
mod introspect;
mod json;
mod jsonout;
mod log;
mod loader;
mod login;
mod migrate;
mod mock;
mod modules;
mod moves;
mod num;
mod objchange;
mod oldstate;
mod pgp;
mod plan;
mod planfile;
mod plugin;
mod pluginshared;
mod policy;
mod provider;
mod query;
mod refcheck;
mod refine;
mod refs;
mod registry;
mod remote;
mod render;
mod rpcapi;
mod stack;
mod schema;
mod session;
mod snapshot;
mod state;
#[cfg(feature = "experiments")]
mod statestore;
mod statefile;
mod suite;
mod term;
mod testing;
mod typeexpr;
mod ui;
mod textfn;
mod value;
mod version;
mod view;
mod wire;
mod wiring;

/// Runs `f` on a thread with room for deeply nested expressions; the main
/// thread only gets 1 MiB on Windows. The memory is reserved, not committed.
pub fn with_big_stack<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|s| {
        let t = std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(s, f);
        match t.expect("cannot start thread").join() {
            Ok(v) => v,
            Err(e) => std::panic::resume_unwind(e),
        }
    })
}

fn main() {
    let code = cli::main();
    let stuck = session::UNRELEASED.load(std::sync::atomic::Ordering::Relaxed);
    std::process::exit(if code == 0 && stuck { 1 } else { code });
}
