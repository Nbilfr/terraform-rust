//! Diagnostic logs, controlled by the `TF_LOG` family of variables.

use crate::json::Json;
use std::collections::BTreeMap;
use std::io::Write;
use std::sync::{Mutex, OnceLock};

#[derive(Clone, Copy, Debug, PartialEq, PartialOrd)]
pub enum Level {
    Trace,
    Debug,
    Info,
    Warn,
    Error,
    Off,
}

const NAMES: [(&str, Level); 6] = [("TRACE", Level::Trace), ("DEBUG", Level::Debug), ("INFO", Level::Info), ("WARN", Level::Warn), ("ERROR", Level::Error), ("OFF", Level::Off)];
/// A plugin's stack trace is cut off after this many lines.
const MAX_TRACE: usize = 100;

fn level(s: &str) -> Option<Level> {
    NAMES.iter().find(|(n, _)| s.eq_ignore_ascii_case(n)).map(|(_, l)| *l)
}

struct Log {
    core: Level,
    plugins: Level,
    json: bool,
    out: Mutex<Box<dyn Write + Send>>,
    /// A second destination that takes everything, for crash reports.
    sink: Option<Mutex<std::fs::File>>,
}

fn log() -> &'static Log {
    static LOG: OnceLock<Log> = OnceLock::new();
    LOG.get_or_init(|| {
        let get = |k: &str| std::env::var(k).ok().filter(|v| !v.is_empty());
        let read = |v: Option<String>| match v {
            None => Level::Off,
            Some(v) if v.eq_ignore_ascii_case("json") => Level::Trace,
            Some(v) => level(&v).unwrap_or_else(|| {
                eprintln!("[WARN] Invalid log level: {}. Defaulting to level: TRACE. Valid levels are: [TRACE DEBUG INFO WARN ERROR OFF]", crate::value::go_quote(&v.to_uppercase()));
                Level::Trace
            }),
        };
        let (all, own, theirs) = (get("TF_LOG"), get("TF_LOG_CORE"), get("TF_LOG_PROVIDER"));
        let core = all.clone().or(own);
        let json = core.as_ref().is_some_and(|v| v.eq_ignore_ascii_case("json"));
        let mut out: Box<dyn Write + Send> = Box::new(std::io::stderr());
        if let Some(p) = get("TF_LOG_PATH") {
            match std::fs::OpenOptions::new().create(true).append(true).open(p) {
                Ok(f) => out = Box::new(f),
                Err(e) => eprintln!("Error opening log file: {e}"),
            }
        }
        // Reading the same variable twice would repeat its warning.
        let same = theirs.is_none() && all.is_some();
        let core = read(core);
        let sink = get("TF_TEMP_LOG_PATH").and_then(|p| std::fs::OpenOptions::new().read(true).append(true).open(p).ok()).map(Mutex::new);
        Log { core, plugins: if same { core } else { read(theirs) }, json, out: Mutex::new(out), sink }
    })
}

fn time() -> String {
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap_or_default();
    crate::funcs::rfc3339(now.as_secs() as i64).replace('Z', &format!(".{:03}Z", now.subsec_millis()))
}

fn put(l: Level, name: &str, msg: &str, more: &[(String, Json)]) {
    let log = log();
    let word = NAMES[l as usize].0;
    let line = if log.json {
        let mut o = vec![("@level".to_string(), Json::str(word.to_lowercase())), ("@message".into(), Json::str(msg))];
        if !name.is_empty() {
            o.push(("@module".into(), Json::str(name)));
        }
        o.push(("@timestamp".into(), Json::str(time())));
        o.extend(more.iter().cloned());
        Json::Obj(o).compact()
    } else {
        let mut t = format!("{} {:<7} {name}{}{msg}", time(), format!("[{word}]"), if name.is_empty() { "" } else { ": " });
        for (i, (k, v)) in more.iter().enumerate() {
            let v = match v {
                Json::Str(s) if !s.is_empty() && !s.contains([' ', '"', '=', '\n', '\t']) => s.to_string(),
                v => v.compact(),
            };
            t += &format!("{} {k}={v}", if i == 0 { ":" } else { "" });
        }
        t
    };
    // A log that cannot be written must not stop the actual work.
    if let Some(s) = &log.sink {
        let _ = writeln!(crate::core::lock(s), "{line}");
    }
    let wanted = if name.is_empty() { log.core } else { log.plugins };
    if l >= wanted {
        let _ = writeln!(crate::core::lock(&log.out), "{line}");
    }
}

/// Records what this program itself does.
pub fn event(l: Level, msg: impl FnOnce() -> String) {
    if l >= log().core || log().sink.is_some() {
        put(l, "", &msg(), &[]);
    }
}

fn traces() -> &'static Mutex<BTreeMap<String, Vec<String>>> {
    static T: Mutex<BTreeMap<String, Vec<String>>> = Mutex::new(BTreeMap::new());
    &T
}

/// Follows what one plugin writes to its error stream.
pub struct Follower {
    name: String,
    crashed: bool,
}

impl Follower {
    pub fn new(exe: &std::path::Path) -> Follower {
        let name = exe.file_name().unwrap_or_default().to_string_lossy().into_owned();
        crate::core::lock(traces()).remove(&name);
        Follower { name, crashed: false }
    }

    pub fn line(&mut self, t: &str) {
        let t = t.trim_end_matches('\r');
        self.crashed |= t.starts_with("panic: ") || t.starts_with("fatal error: ");
        if self.crashed {
            let mut all = crate::core::lock(traces());
            let own = all.entry(self.name.clone()).or_default();
            if own.len() <= MAX_TRACE {
                own.push(t.into());
            }
        }
        let min = log().plugins;
        if min == Level::Off && log().sink.is_none() {
            return;
        }
        let module = format!("provider.{}", self.name);
        let j = if t.starts_with('{') { Json::parse(t).ok() } else { None };
        if let Some(Json::Obj(o)) = j {
            let get = |k: &str| o.iter().find(|(n, _)| n == k).and_then(|(_, v)| v.as_str());
            if let Some(m) = get("@message") {
                let l = get("@level").and_then(level).unwrap_or(Level::Debug);
                if l >= min {
                    let more: Vec<_> = o.iter().filter(|(k, _)| !matches!(&**k, "@message" | "@level" | "@timestamp" | "@module")).cloned().collect();
                    put(l, &module, m, &more);
                }
                return;
            }
        }
        let tag = t.strip_prefix('[').and_then(|r| r.split_once(']')).and_then(|(w, r)| Some((level(w)?, r.trim_start())));
        let (l, m) = tag.unwrap_or((if self.crashed { Level::Error } else { Level::Debug }, t));
        if l >= min {
            put(l, &module, m, &[]);
        }
    }
}

/// Reports on plugins that crashed, for the end of a failed command.
pub fn crashes() -> Vec<String> {
    crate::core::lock(traces()).iter().map(|(n, t)| format!("\nStack trace from the {n} plugin:\n\n{}\n\nError: The {n} plugin crashed!\n\nThis is always indicative of a bug within the plugin. It would be immensely\nhelpful if you could report the crash with the plugin's maintainers so that it\ncan be fixed. The output above should help diagnose the issue.\n", t.join("\n"))).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stack_traces_of_plugins_are_kept() {
        let mut f = Follower::new(std::path::Path::new("dir/terraform-provider-log-test"));
        f.line("just a note");
        f.line("panic: oh no\r");
        (0..500).for_each(|i| f.line(&format!("frame {i}")));
        let all = crashes();
        let own = all.iter().find(|c| c.contains("terraform-provider-log-test")).unwrap();
        assert!(own.contains("panic: oh no\nframe 0\n") && !own.contains("just a note") && !own.contains("frame 400"));
        assert_eq!((level("warn"), level("loud")), (Some(Level::Warn), None));
        assert_eq!(time().len(), "2006-01-02T15:04:05.000Z".len());
    }
}
