//! Evaluation by the Terraform policy engine, a separate program that is asked
//! about providers, modules and resources and may ask for other objects while
//! it decides. What it says is reported; it never changes what is done.

use crate::core::{lock, Core, Phase};
use crate::diag::{Diag, Diags};
use crate::hcl::{self, line_col, Range};
use crate::json::Json;
use crate::plugin::{self, Handshake, Identity};
use crate::render::Action;
use crate::state::mod_str;
use crate::value::{go_quote, Value, SENSITIVE, V};
use crate::wire::{Field, Fields, Msg};
use bytes::Bytes;
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::sync::{mpsc, Mutex};
use std::time::{Duration, Instant};

const COOKIE: (&str, &str) = ("TF_POLICY_PLUGIN", "6F11ED78A2AB");
const PROGRAM: &str = "tfpolicy-plugin";
const START_TIMEOUT: Duration = Duration::from_secs(60);

// ---- The connection ----

enum Event {
    /// The engine asks for something while it evaluates.
    Ask(String, Vec<u8>, tokio::sync::oneshot::Sender<Result<Vec<u8>, String>>),
    Done(Result<Vec<u8>, String>),
}

struct Client {
    child: Child,
    http: h2::client::SendRequest<Bytes>,
    events: (mpsc::Sender<Event>, mpsc::Receiver<Event>),
    /// Kept open for as long as the engine may dial back.
    _broker: h2::SendStream<Bytes>,
    evaluations: AtomicU32,
}

impl Drop for Client {
    fn drop(&mut self) {
        let _ = self.invoke("/plugin.GRPCController/Shutdown", &[], &mut |_, _| Err("shutting down".into()));
        let until = Instant::now() + Duration::from_secs(2);
        while Instant::now() < until && matches!(self.child.try_wait(), Ok(None)) {
            std::thread::sleep(Duration::from_millis(10));
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Client {
    fn connect(program: &str) -> Result<Client, String> {
        let id = Identity::generate()?;
        let mut child = Command::new(program)
            .arg("rpcapi")
            .env(COOKIE.0, COOKIE.1)
            .env("PLUGIN_CLIENT_CERT", &id.pem)
            .env("PLUGIN_MIN_PORT", "10000")
            .env("PLUGIN_MAX_PORT", "25000")
            .env("PLUGIN_PROTOCOL_VERSIONS", "1")
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| {
                let why = if e.kind() == std::io::ErrorKind::NotFound { format!("executable file not found in {}", if cfg!(windows) { "%PATH%" } else { "$PATH" }) } else { e.to_string() };
                format!("failed to connect to plugin: exec: {}: {why}", go_quote(program))
            })?;
        let (stdout, stderr) = (child.stdout.take(), child.stderr.take());
        let mut follower = crate::log::Follower::new(std::path::Path::new(program));
        std::thread::spawn(move || {
            for line in stderr.into_iter().flat_map(|s| BufReader::new(s).split(b'\n')).map_while(Result::ok) {
                follower.line(&String::from_utf8_lossy(&line));
            }
        });
        let kill = |mut c: Child, e: String| {
            let _ = c.kill();
            let _ = c.wait();
            format!("failed to connect to plugin: {e}")
        };
        match Client::handshake(id, stdout) {
            Ok((http, events, broker)) => Ok(Client { child, http, events, _broker: broker, evaluations: AtomicU32::new(0) }),
            Err(e) => Err(kill(child, e)),
        }
    }

    #[allow(clippy::type_complexity)]
    fn handshake(id: Identity, stdout: Option<std::process::ChildStdout>) -> Result<(h2::client::SendRequest<Bytes>, (mpsc::Sender<Event>, mpsc::Receiver<Event>), h2::SendStream<Bytes>), String> {
        let (tx, rx) = mpsc::channel();
        std::thread::spawn(move || {
            let Some(out) = stdout else { return };
            let mut out = BufReader::new(out);
            let mut line = String::new();
            let _ = tx.send(out.read_line(&mut line).map(|_| line));
            let _ = std::io::copy(&mut out, &mut std::io::sink());
        });
        let line = match rx.recv_timeout(START_TIMEOUT) {
            Ok(Ok(l)) => l,
            Ok(Err(e)) => return Err(format!("reading plugin handshake: {e}")),
            Err(_) => return Err("timeout while waiting for plugin to start".into()),
        };
        let hs = Handshake::parse(&line, &[1])?;
        if hs.cert.is_empty() {
            return Err("the plugin did not provide a TLS certificate".into());
        }
        let server = id.server_config(hs.cert.clone())?;
        let http = plugin::connect(hs.place, Some(id.client_config(hs.cert)?))?;

        let events = mpsc::channel();
        let asks = events.0.clone();
        let address = plugin::wait(serve(server, asks))??;

        // The broker tells the plugin where the callback service listens.
        let mut open = http.clone();
        let broker = plugin::wait(async move {
            let fail = |e: h2::Error| format!("opening the plugin broker: {e}");
            open = open.ready().await.map_err(fail)?;
            let req = http::Request::post("https://localhost/plugin.GRPCBroker/StartStream").header("content-type", "application/grpc").header("te", "trailers").body(()).map_err(|e| e.to_string())?;
            let (response, mut send) = open.send_request(req, false).map_err(fail)?;
            tokio::spawn(async move {
                let Ok(response) = response.await else { return };
                let mut body = response.into_body();
                while let Some(Ok(chunk)) = body.data().await {
                    let _ = body.flow_control().release_capacity(chunk.len());
                }
            });
            let info = Msg::new().int(1, BROKER_ID as i64).str(2, "tcp").str(3, &address).0;
            send.send_data(framed(&info).into(), false).map_err(fail)?;
            Ok::<_, String>(send)
        })??;
        Ok((http, events, broker))
    }

    /// Calls the engine, answering what it asks in the meantime.
    fn invoke(&self, path: &str, msg: &[u8], answer: &mut dyn FnMut(&str, &[u8]) -> Result<Vec<u8>, String>) -> Result<Vec<u8>, String> {
        let (http, uri, body) = (self.http.clone(), format!("https://localhost{path}"), Bytes::from(framed(msg)));
        let done = self.events.0.clone();
        plugin::spawn(async move {
            let _ = done.send(Event::Done(plugin::invoke(http, uri, body).await));
        });
        loop {
            match self.events.1.recv() {
                Ok(Event::Ask(method, body, reply)) => {
                    let _ = reply.send(answer(&method, &body));
                }
                Ok(Event::Done(r)) => return r,
                Err(_) => return Err("the plugin connection was lost".into()),
            }
        }
    }
}

const BROKER_ID: u32 = 1;

fn framed(msg: &[u8]) -> Vec<u8> {
    let mut out = vec![0];
    out.extend((msg.len() as u32).to_be_bytes());
    out.extend_from_slice(msg);
    out
}

/// Listens for the engine's requests and returns the address.
async fn serve(tls: std::sync::Arc<rustls::ServerConfig>, events: mpsc::Sender<Event>) -> Result<String, String> {
    let fail = |e: std::io::Error| format!("starting the callback service: {e}");
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.map_err(fail)?;
    let address = listener.local_addr().map_err(fail)?.to_string();
    let acceptor = tokio_rustls::TlsAcceptor::from(tls);
    tokio::spawn(async move {
        while let Ok((tcp, _)) = listener.accept().await {
            let (acceptor, events) = (acceptor.clone(), events.clone());
            tokio::spawn(async move {
                let Ok(stream) = acceptor.accept(tcp).await else { return };
                let Ok(mut conn) = h2::server::handshake(stream).await else { return };
                while let Some(Ok((request, respond))) = conn.accept().await {
                    tokio::spawn(answer_one(request, respond, events.clone()));
                }
            });
        }
    });
    Ok(address)
}

async fn answer_one(request: http::Request<h2::RecvStream>, mut respond: h2::server::SendResponse<Bytes>, events: mpsc::Sender<Event>) {
    let method = request.uri().path().rsplit('/').next().unwrap_or("").to_string();
    let mut body = request.into_body();
    let mut data = Vec::new();
    while let Some(Ok(chunk)) = body.data().await {
        let _ = body.flow_control().release_capacity(chunk.len());
        data.extend_from_slice(&chunk);
        // Far more than any filter needs.
        if data.len() > 64 << 20 {
            return;
        }
    }
    let msg = data.get(5..).unwrap_or(&[]).to_vec();
    let (reply, answered) = tokio::sync::oneshot::channel();
    let answer = match events.send(Event::Ask(method, msg, reply)) {
        Ok(()) => answered.await.unwrap_or_else(|_| Err("no answer".into())),
        Err(e) => Err(e.to_string()),
    };
    let Ok(head) = http::Response::builder().header("content-type", "application/grpc").body(()) else { return };
    let Ok(mut send) = respond.send_response(head, false) else { return };
    let mut trailers = http::HeaderMap::new();
    match answer {
        Ok(out) => {
            if send.send_data(framed(&out).into(), false).is_err() {
                return;
            }
            trailers.insert("grpc-status", http::HeaderValue::from_static("0"));
        }
        Err(e) => {
            // UNKNOWN, as any plain error becomes.
            trailers.insert("grpc-status", http::HeaderValue::from_static("2"));
            let text: String = e.bytes().map(|b| if (b' '..=b'~').contains(&b) && b != b'%' { (b as char).to_string() } else { format!("%{b:02X}") }).collect();
            if let Ok(v) = http::HeaderValue::from_str(&text) {
                trailers.insert("grpc-message", v);
            }
        }
    }
    let _ = send.send_trailers(trailers);
}

// ---- What the engine says ----

const RESULTS: [&str; 6] = ["InvalidResult", "UnknownResult", "PolicyErrorResult", "AllowResult", "DenyResult", "SetupErrorResult"];

fn result_name(n: i64) -> &'static str {
    usize::try_from(n).ok().and_then(|n| RESULTS.get(n)).unwrap_or(&RESULTS[0])
}

#[derive(Clone, Default)]
struct Pos {
    line: i64,
    column: i64,
    byte: i64,
}

#[derive(Clone, Default)]
struct Span {
    file: String,
    start: Pos,
    end: Pos,
}

/// Source text of the policy a problem comes from.
#[derive(Clone, Default, PartialEq, Debug)]
pub struct Snippet {
    pub context: Option<String>,
    pub code: String,
    pub start_line: i64,
    pub from: i64,
    pub to: i64,
    /// Absent when the engine told of no expressions at all.
    pub values: Option<Vec<(String, String)>>,
}

/// What a diagnostic says about the policy it comes from.
#[derive(Clone, PartialEq, Debug)]
pub struct Note {
    pub file: String,
    /// Line, column and byte of the start and the end.
    pub range: [i64; 6],
    pub snippet: Option<Snippet>,
}

struct Meta {
    set: String,
    path: String,
    name: String,
    file: String,
    level: String,
    index: Option<i64>,
}

impl Meta {
    fn json(&self) -> Json {
        let mut o: Vec<(&str, Json)> = [("policy_set_name", &self.set), ("policy_set_path", &self.path), ("policy_name", &self.name), ("file_name", &self.file), ("enforcement_level", &self.level)].into_iter().filter(|(_, v)| !v.is_empty()).map(|(k, v)| (k, Json::str(v))).collect();
        if let Some(i) = self.index {
            o.push(("enforce_index", Json::int(i)));
        }
        crate::ui::obj(o)
    }
}

struct Problem {
    error: bool,
    summary: String,
    detail: String,
    note: Option<Note>,
    result: i64,
    meta: Meta,
}

struct Enforcement {
    result: i64,
    message: String,
    range: Option<Span>,
    snippet: Option<Snippet>,
    policy: usize,
    index: i64,
}

struct Policy {
    result: i64,
    address: String,
    directory: String,
    file: String,
    set: String,
    level: String,
}

impl Policy {
    fn meta(&self, index: Option<i64>) -> Meta {
        Meta { set: self.set.clone(), path: self.directory.clone(), name: self.address.clone(), file: self.file.clone(), level: self.level.clone(), index }
    }
}

struct Response {
    overall: i64,
    problems: Vec<Problem>,
    policies: Vec<Policy>,
    enforcements: Vec<Enforcement>,
}

impl Response {
    fn empty(&self) -> bool {
        self.overall == 3 && self.problems.is_empty() && self.enforcements.is_empty()
    }

    fn failed(summary: &str, detail: String) -> Response {
        let meta = Meta { set: String::new(), path: String::new(), name: String::new(), file: String::new(), level: String::new(), index: None };
        Response { overall: 2, problems: vec![Problem { error: true, summary: summary.into(), detail, note: None, result: 0, meta }], policies: Vec::new(), enforcements: Vec::new() }
    }
}

fn first<'a>(msg: &'a [u8], n: u32) -> Option<Field<'a>> {
    Fields(msg).filter(|f| f.0 == n).map(|f| f.1).last()
}

fn text(msg: &[u8], n: u32) -> String {
    first(msg, n).map_or(String::new(), |f| String::from_utf8_lossy(f.bytes()).into_owned())
}

fn num(msg: &[u8], n: u32) -> i64 {
    first(msg, n).map_or(0, Field::int)
}

fn all(msg: &[u8], n: u32) -> impl Iterator<Item = &[u8]> {
    Fields(msg).filter(move |f| f.0 == n).map(|f| f.1.bytes())
}

fn span(msg: &[u8]) -> Span {
    let pos = |n| first(msg, n).map_or(Pos::default(), |p| Pos { line: num(p.bytes(), 1), column: num(p.bytes(), 2), byte: num(p.bytes(), 3) });
    Span { file: text(msg, 1), start: pos(2), end: pos(3) }
}

fn snippet(msg: &[u8]) -> Snippet {
    Snippet { context: first(msg, 1).map(|f| String::from_utf8_lossy(f.bytes()).into_owned()), code: text(msg, 2), start_line: num(msg, 3), from: num(msg, 4), to: num(msg, 5), values: None }
}

/// An attribute path such as `attrs.input[0]`.
fn path_text(msg: &[u8]) -> String {
    let mut out = String::new();
    for step in all(msg, 1) {
        match Fields(step).next() {
            Some((1, f)) if out.is_empty() => out = f.str().to_string(),
            Some((1, f)) => out += &format!(".{}", f.str()),
            Some((2, f)) => out += &format!("[{}]", go_quote(f.str())),
            Some((3, f)) => out += &format!("[{}]", f.int()),
            _ => {}
        }
    }
    out
}

/// Reads a diagnostic, taking the policy it belongs to from `meta` or else
/// from the diagnostic itself.
fn problem(msg: &[u8], meta: Option<Meta>) -> Problem {
    let meta = meta.unwrap_or_else(|| {
        let set = first(msg, 11).map_or(&[][..], Field::bytes);
        Meta { set: text(set, 1), path: text(set, 2), name: String::new(), file: String::new(), level: String::new(), index: None }
    });
    let shown = first(msg, 8).map(|s| {
        let mut s = snippet(s.bytes());
        s.values = all(msg, 9).next().map(|_| Vec::new());
        for v in all(msg, 9) {
            let name = first(v, 1).map_or(String::new(), |p| path_text(p.bytes()));
            let value = first(v, 2).and_then(|b| crate::wire::unpack(b.bytes(), &crate::value::Type::Dyn).ok());
            if let Some(statement) = value.and_then(|v| crate::core::statement(&v)) {
                if let Some(values) = s.values.as_mut().filter(|all| !all.iter().any(|(n, _)| *n == name)) {
                    values.push((name, statement));
                }
            }
        }
        s
    });
    let note = first(msg, 4).map(|r| {
        let r = span(r.bytes());
        Note { file: r.file, range: [r.start.line, r.start.column, r.start.byte, r.end.line, r.end.column, r.end.byte], snippet: shown.clone() }
    });
    Problem {
        error: num(msg, 1) == 2,
        summary: text(msg, 2),
        detail: text(msg, 3),
        note,
        result: first(msg, 6).map_or(0, |r| num(r.bytes(), 1)),
        meta,
    }
}

fn response(msg: &[u8]) -> Response {
    let mut out = Response { overall: num(msg, 1), problems: Vec::new(), policies: Vec::new(), enforcements: Vec::new() };
    for d in all(msg, 2) {
        let range = first(d, 4).map(|r| span(r.bytes())).unwrap_or_default();
        let file = if range.file.is_empty() { String::new() } else { range.file.rsplit(['/', '\\']).next().unwrap_or("").to_string() };
        let at = out.policies.len();
        out.policies.push(Policy { result: num(d, 2), address: text(d, 1), directory: text(d, 3), file, set: text(d, 5), level: text(d, 6) });
        let own: Vec<Problem> = all(d, 8).map(|p| problem(p, Some(out.policies[at].meta(None)))).collect();
        out.problems.extend(own);
        for e in all(d, 7) {
            let index = num(e, 7);
            out.enforcements.push(Enforcement { result: num(e, 1), message: text(e, 3), range: first(e, 4).map(|r| span(r.bytes())), snippet: first(e, 6).map(|s| snippet(s.bytes())), policy: at, index });
            let found: Vec<Problem> = all(e, 5).map(|p| problem(p, Some(out.policies[at].meta(Some(index))))).collect();
            out.problems.extend(found);
        }
    }
    out
}

// ---- The session ----

struct Engine {
    client: Client,
    color: bool,
    width: usize,
    /// Where installed modules are recorded.
    data: std::path::PathBuf,
}

static ENGINE: Mutex<Option<Engine>> = Mutex::new(None);
static ACTIVE: AtomicBool = AtomicBool::new(false);

/// Whether the engine is to be asked now.
pub fn active() -> bool {
    ACTIVE.load(Ordering::Acquire)
}

static LOADED: AtomicBool = AtomicBool::new(false);

/// Whether an engine is running, asked at present or not.
pub fn loaded() -> bool {
    LOADED.load(Ordering::Acquire)
}

/// Keeps quiet while `apply` makes the plan it is about to carry out.
pub fn hold(on: bool) {
    ACTIVE.store(!on && loaded(), Ordering::Release);
}

/// Ends the engine, if one is running.
pub fn stop() {
    ACTIVE.store(false, Ordering::Release);
    LOADED.store(false, Ordering::Release);
    lock(&ENGINE).take();
}

/// Who may see the policies' results, as HCP Terraform knows them.
pub struct Entitlement {
    pub host: String,
    pub token: String,
    pub org: String,
}

/// Starts the engine with the given policies. Problems are reported here and
/// leave the command to run without it.
pub fn start(paths: &[&str], entitlement: Option<Entitlement>, color: bool, width: usize, data: &std::path::Path) -> bool {
    stop();
    if paths.is_empty() {
        return false;
    }
    let setup_error = |summary: &str, detail: String| Response::failed(summary, detail);
    let program = std::env::var("TF_POLICY_PLUGIN").ok().filter(|p| !p.is_empty()).unwrap_or_else(|| PROGRAM.into());
    let client = match Client::connect(&program) {
        Ok(c) => c,
        Err(e) => return show_setup(&setup_error("Failed to connect to policy engine", format!("Failed to connect to policy engine: {e}.")).problems, color, width),
    };
    let mut req = Msg::new().msg(1, &[]);
    for p in paths {
        req = req.msg(2, p.as_bytes());
    }
    req = req.int(3, BROKER_ID as i64);
    if let Some(e) = entitlement {
        req = req.msg(4, &Msg::new().str(1, &e.host).str(2, &e.token).str(3, &e.org).0);
    }
    let answer = client.invoke("/proto.Policy/Setup", &req.0, &mut |_, _| Err("no evaluation is running".into()));
    let msg = match answer {
        Ok(m) => m,
        Err(e) => return show_setup(&setup_error("Failed to setup Terraform Policy connection", format!("Failed to setup Terraform Policy connection: {e}.")).problems, color, width),
    };
    let problems: Vec<Problem> = all(&msg, 2).map(|p| problem(p, None)).collect();
    let failed = problems.iter().any(|p| p.error);
    show_setup(&problems, color, width);
    if failed {
        return true;
    }
    if let Some(caps) = first(&msg, 1) {
        let mut required: BTreeMap<String, String> = BTreeMap::new();
        for entry in all(caps.bytes(), 1) {
            required.insert(text(entry, 1), first(entry, 2).map_or(String::new(), |c| text(c.bytes(), 1)));
        }
        let mut bad = Vec::new();
        let mut unmet = false;
        let version = crate::version::Version::parse(crate::config::VERSION);
        for (file, wanted) in &required {
            match crate::version::Constraint::parse(wanted) {
                Ok(c) => unmet |= !version.as_ref().is_some_and(|v| c.allows(v)),
                Err(e) => bad.extend(setup_error("Failed to validate required Terraform version", format!("The policy file {file} had a Terraform version constraint that could not be parsed: {e}.")).problems),
            }
        }
        if bad.is_empty() && unmet {
            bad = setup_error("Invalid Terraform version for policies", format!("The current version of Terraform is {}, and it is not compatible with the versions of Terraform required by the selected policies.", crate::config::VERSION)).problems;
        }
        if !bad.is_empty() {
            return show_setup(&bad, color, width);
        }
    }
    *lock(&ENGINE) = Some(Engine { client, color, width, data: data.to_path_buf() });
    LOADED.store(true, Ordering::Release);
    ACTIVE.store(true, Ordering::Release);
    false
}

// ---- Showing results ----

/// Reports problems of setting up, and returns whether any is an error.
fn show_setup(problems: &[Problem], color: bool, width: usize) -> bool {
    if problems.is_empty() {
        return false;
    }
    if crate::ui::json() {
        problems.iter().for_each(|p| emit_problem(p, None, None));
    } else {
        print_diags(problems.iter().map(|p| diag(p, None)).collect(), color, width);
    }
    problems.iter().any(|p| p.error)
}

fn diag(p: &Problem, at: Option<Range>) -> Diag {
    let mut d = if p.error { Diag::error(&*p.summary, &*p.detail) } else { Diag::warning(&*p.summary, &*p.detail) };
    d.range = at;
    d.policy = p.note.clone().map(Box::new);
    d
}

fn print_diags(d: Diags, color: bool, width: usize) {
    for d in crate::diag::consolidate(d) {
        let t = crate::diag::render(&d, color, width);
        if d.error {
            let _ = std::io::stdout().flush();
            eprint!("{t}");
        } else {
            print!("{t}");
        }
    }
    let _ = std::io::stdout().flush();
}

fn level(error: bool) -> &'static str {
    if error { "error" } else { "warn" }
}

fn problem_json(p: &Problem, at: Option<Range>) -> Json {
    let mut json = crate::jsonout::diag(&diag(p, at));
    if let (Some(n), Json::Obj(o)) = (&p.note, &mut json) {
        let pos = |a: usize| crate::ui::obj(vec![("line", Json::int(n.range[a])), ("column", Json::int(n.range[a + 1])), ("byte", Json::int(n.range[a + 2]))]);
        o.push(("policy_range".into(), crate::ui::obj(vec![("filename", Json::str(&n.file)), ("start", pos(0)), ("end", pos(3))])));
        if let Some(s) = &n.snippet {
            o.push(("policy_snippet".into(), snippet_json(s)));
        }
    }
    json
}

fn emit_problem(p: &Problem, at: Option<Range>, target: Option<&str>) {
    let json = problem_json(p, at);
    let mut payload = vec![("@policy", Json::str("true")), ("policy_diagnostic", json), ("policy_metadata", p.meta.json()), ("result", Json::str(result_name(p.result)))];
    if let Some(t) = target {
        payload.push(("target_address", Json::str(t)));
    }
    let word = if p.error { "Error" } else { "Warning" };
    crate::ui::emit(level(p.error), &format!("{word}: {}", p.summary), "policy_diagnostic", payload);
}

fn snippet_json(s: &Snippet) -> Json {
    let mut o = vec![
        ("context", s.context.as_ref().map_or(Json::Null, Json::str)),
        ("code", Json::str(&s.code)),
        ("start_line", Json::int(s.start_line)),
        ("highlight_start_offset", Json::int(s.from)),
        ("highlight_end_offset", Json::int(s.to)),
    ];
    o.push(("values", s.values.as_ref().map_or(Json::Null, |all| Json::Arr(all.iter().map(|(k, v)| crate::ui::obj(vec![("traversal", Json::str(k)), ("statement", Json::str(v))])).collect()))));
    crate::ui::obj(o)
}

/// The source of a declaration, and its range as a position in a file.
fn declared(at: Range) -> Option<(String, u32, String)> {
    let src = hcl::source(at.file)?;
    let text = src.text.get(at.start as usize..at.end as usize)?.to_string();
    Some((src.name.clone(), line_col(&src.text, at.start).0 as u32, text))
}

fn report(e: &Engine, target: &str, r: &Response, at: Option<Range>) {
    if r.empty() {
        return;
    }
    if crate::ui::json() {
        for x in r.enforcements.iter().filter(|x| !x.message.is_empty()) {
            let policy = &r.policies[x.policy];
            let range = |file: &str, start: (i64, i64, i64), end: (i64, i64, i64)| {
                let pos = |p: (i64, i64, i64)| crate::ui::obj(vec![("line", Json::int(p.0)), ("column", Json::int(p.1)), ("byte", Json::int(p.2))]);
                crate::ui::obj(vec![("filename", Json::str(file)), ("start", pos(start)), ("end", pos(end))])
            };
            let mut info = vec![("message", Json::str(&x.message))];
            if let Some(s) = &x.range {
                info.push(("policy_range", range(&s.file, (s.start.line, s.start.column, s.start.byte), (s.end.line, s.end.column, s.end.byte))));
            }
            if let Some(s) = &x.snippet {
                info.push(("policy_snippet", snippet_json(s)));
            }
            if let Some(local) = at.and_then(|a| crate::jsonout::diag(&Diag::warning("", "").at(a)).get("range").cloned().map(|r| (r, crate::jsonout::diag(&Diag::warning("", "").at(a)).get("snippet").cloned()))) {
                info.push(("range", local.0));
                info.extend(local.1.map(|s| ("snippet", s)));
            }
            let payload = vec![("@policy", Json::str("true")), ("target_address", Json::str(target)), ("policy_info", crate::ui::obj(info)), ("result", Json::str(result_name(x.result))), ("policy_metadata", policy.meta(Some(x.index)).json())];
            crate::ui::emit("info", "Policy info", "policy_info", payload);
        }
        r.problems.iter().for_each(|p| emit_problem(p, at, Some(target)));
        for p in &r.policies {
            let payload = vec![("@policy", Json::str("true")), ("result", Json::str(result_name(p.result))), ("target_address", Json::str(target)), ("policy_address", Json::str(&p.address)), ("policy_metadata", p.meta(None).json())];
            crate::ui::emit("info", "Policy Result", "policy_result", payload);
        }
        return;
    }
    let mut info = String::new();
    for x in r.enforcements.iter().filter(|x| !x.message.is_empty()) {
        info += "Policy Info:\n";
        match (&x.range, &x.snippet) {
            (Some(s), Some(c)) => info += &format!("on {} line {}, in {}\n", s.file, s.start.line, c.code),
            _ => info += &format!("in policy {}\n", r.policies[x.policy].address),
        }
        info += &format!("{}\n", go_quote(&x.message));
        if let Some((file, line, code)) = at.and_then(declared) {
            info += &format!("\non {file} line {line}, in {code}\n");
        }
        info.push('\n');
    }
    print_diags(r.problems.iter().map(|p| diag(p, at)).collect(), e.color, e.width);
    if !info.is_empty() {
        println!("\n{info}");
    }
}

// ---- Asking ----

/// The paths of the sensitive parts of a value.
fn redacted(v: &Value, path: &mut Vec<Vec<u8>>, out: &mut Vec<Vec<u8>>) {
    if v.marks & SENSITIVE != 0 {
        out.push(path.iter().fold(Msg::new(), |m, s| m.msg(1, s)).0);
    }
    let mut step = |m: Msg, x: &Value| {
        path.push(m.0);
        redacted(x, path, out);
        path.pop();
    };
    let object = matches!(v.ty, crate::value::Type::Object(_));
    match &v.v {
        V::Unknown(_) | V::Null => {}
        _ => match v.entries() {
            Some(m) => m.iter().for_each(|(k, x)| step(Msg::new().str(if object { 1 } else { 2 }, k), x)),
            None => v.seq().iter().enumerate().for_each(|(i, x)| step(Msg::new().int(3, i as i64), x)),
        },
    }
}

/// A `ResourceAttributes` message.
fn attributes(v: &Value) -> Vec<u8> {
    let mut paths = Vec::new();
    redacted(v, &mut Vec::new(), &mut paths);
    paths.iter().fold(Msg::new().bytes(1, &crate::wire::pack(&v.unmark_deep(), &crate::value::Type::Dyn)), |m, p| m.msg(2, p)).0
}

fn empty_object() -> Value {
    Value::object(BTreeMap::new())
}

fn evaluate(e: &Engine, method: &str, msg: &[u8], answer: &mut dyn FnMut(&str, &[u8]) -> Result<Vec<u8>, String>) -> Response {
    match e.client.invoke(&format!("/proto.Policy/{method}"), msg, answer) {
        Ok(m) => response(&m),
        Err(err) => Response::failed("Failed to evaluate Terraform Policy", format!("Failed to evaluate Terraform Policy: {err}.")),
    }
}

/// Asks about every module call of a configuration. Returns whether an error
/// was found.
pub fn modules(cfg: &crate::config::Config) -> bool {
    if !active() {
        return false;
    }
    let Some(data) = lock(&ENGINE).as_ref().map(|e| e.data.clone()) else { return false };
    let installed = std::fs::read_to_string(data.join("modules/modules.json")).ok().and_then(|t| Json::parse(&t).ok());
    let mut bad = false;
    for m in &cfg.modules {
        let Some(parent) = m.parent else { continue };
        let name = &m.path[m.path.len() - 1];
        let Some(call) = cfg.modules[parent].calls.get(name) else { continue };
        let key = m.path.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(".");
        let version = installed.as_ref().and_then(|j| j.get("Modules")).map(Json::as_arr).unwrap_or(&[]).iter().find(|e| e.get("Key").and_then(Json::as_str) == Some(&key)).and_then(|e| e.get("Version")).and_then(Json::as_str).unwrap_or("");
        let target = m.path.iter().map(|p| format!("module.{p}")).collect::<Vec<_>>().join(".");
        bad |= module(&target, &call.source, version, Some(call.range));
    }
    bad
}

/// Asks about a module call. Returns whether an error was found.
fn module(target: &str, source: &str, version: &str, at: Option<Range>) -> bool {
    let guard = lock(&ENGINE);
    let Some(e) = guard.as_ref() else { return false };
    let meta = Msg::new().str(1, version).str(2, target).0;
    let msg = Msg::new().str(1, source).msg(2, &attributes(&Value::unknown(crate::value::Type::Dyn))).msg(3, &meta).0;
    let r = evaluate(e, "EvaluateModule", &msg, &mut |_, _| Err("modules have no callbacks".into()));
    report(e, target, &r, at);
    r.problems.iter().any(|p| p.error)
}

/// A provider to be asked about once the walk is over.
struct Later {
    target: String,
    addr: crate::registry::ProviderAddr,
    alias: Option<String>,
    version: String,
    config: Value,
    at: Option<Range>,
}

static LATER: Mutex<Vec<Later>> = Mutex::new(Vec::new());

/// Holds back the question about a provider: what a destroy plan refreshes
/// comes first.
pub fn provider_later(target: &str, addr: &crate::registry::ProviderAddr, alias: Option<&str>, version: &str, config: &Value, at: Option<Range>) {
    lock(&LATER).push(Later { target: target.into(), addr: addr.clone(), alias: alias.map(String::from), version: version.into(), config: config.clone(), at });
}

/// Asks about a provider. Returns whether an error was found.
#[allow(clippy::too_many_arguments)]
pub fn provider(target: &str, addr: &crate::registry::ProviderAddr, alias: Option<&str>, version: &str, config: &Value, at: Option<Range>) -> bool {
    if !active() {
        return false;
    }
    let guard = lock(&ENGINE);
    let Some(e) = guard.as_ref() else { return false };
    let source = addr.to_string();
    let mut parts = source.rsplit('/');
    let (ty, namespace) = (parts.next().unwrap_or(""), parts.next().unwrap_or(""));
    let meta = Msg::new().str(1, ty).str(2, alias.unwrap_or("")).str(3, namespace).str(4, &source).str(5, version).0;
    let msg = Msg::new().str(1, ty).msg(2, &attributes(config)).msg(3, &meta).0;
    let r = evaluate(e, "EvaluateProvider", &msg, &mut |_, _| Err("providers have no callbacks".into()));
    report(e, target, &r, at);
    r.problems.iter().any(|p| p.error)
}

/// What an operation does to an object, as the engine names it.
#[derive(Clone, Copy)]
pub enum Operation {
    Create = 0,
    Update = 1,
    Delete = 2,
    NoOp = 3,
}

/// One object for the engine to judge.
struct Subject {
    addr: crate::state::Addr,
    provider: String,
    operation: Operation,
    after: Value,
    before: Value,
}

/// What applying has done, in the order it was done.
static APPLIED: Mutex<Vec<Subject>> = Mutex::new(Vec::new());

/// Notes an object to be judged that no change in the plan stands for. An
/// object that is not there is told as `None`.
pub fn record(addr: &crate::state::Addr, provider: &str, operation: Operation, after: Option<&Value>, before: Option<&Value>) {
    if active() && !addr.res.data {
        let or_empty = |v: Option<&Value>| v.cloned().unwrap_or_else(empty_object);
        lock(&APPLIED).push(Subject { addr: addr.clone(), provider: provider.to_string(), operation, after: or_empty(after), before: or_empty(before) });
    }
}

/// What the plan proposes. Objects set aside earlier are not judged yet.
fn planned(core: &Core) -> Vec<Subject> {
    let changes = lock(&core.changes);
    let mut out = Vec::new();
    for ((addr, deposed), c) in changes.iter() {
        if addr.res.data || deposed.is_some() {
            continue;
        }
        let mut add = |operation, after: Value, before: Value| out.push(Subject { addr: addr.clone(), provider: c.provider.clone(), operation, after, before });
        match c.action {
            Action::Create => add(Operation::Create, c.after.clone(), c.before.clone()),
            Action::Update => add(Operation::Update, c.after.clone(), c.before.clone()),
            // Nothing, in the shape the object had.
            Action::Delete => add(Operation::Delete, Value::null(c.before.ty.clone()), c.before.clone()),
            Action::NoOp => add(Operation::NoOp, c.after.clone(), c.before.clone()),
            Action::DeleteThenCreate | Action::CreateThenDelete => {
                add(Operation::Create, c.after.clone(), empty_object());
                add(Operation::Delete, empty_object(), c.before.clone());
            }
            Action::ForgetThenCreate | Action::CreateThenForget => add(Operation::Create, c.after.clone(), empty_object()),
            Action::Read | Action::Forget => {}
        }
    }
    out
}

/// The object the state holds for an instance.
fn stored(core: &Core, state: &crate::state::State, addr: &crate::state::Addr) -> Option<Value> {
    let inst = state.resources.get(addr)?;
    let o = inst.current.as_ref()?;
    let r = crate::graph::ProvRef::from_state(&core.cfg, &inst.provider)?;
    let provider = core.provider(&r).ok()?;
    let schema = provider.schema(&(false, addr.res.ty.clone()))?;
    crate::plan::load(core, &provider, &schema, &addr.to_string(), addr, o).ok()
}

/// Asks about one object, answering what the engine asks about meanwhile.
#[allow(clippy::too_many_arguments)]
fn judge(e: &Engine, core: &Core, provider: &crate::provider::Provider, provider_type: &str, module: &str, operation: i64, ty: &str, after: &Value, before: &Value, listed: bool) -> Response {
    let meta = Msg::new().str(1, provider_type).int(2, operation).str(3, module).0;
    let evaluation = e.client.evaluations.fetch_add(1, Ordering::Relaxed) + 1;
    let msg = Msg::new().int(1, evaluation as i64).str(2, ty).msg(3, &attributes(after)).msg(4, &meta).msg(5, &attributes(before)).0;
    evaluate(e, "EvaluateResource", &msg, &mut |method, body| {
        if num(body, 3) != evaluation as i64 {
            return Err(format!("no callback registered for ID {} (request type: {})", num(body, 3), text(body, 1)));
        }
        let wanted = text(body, 1);
        let filter = crate::wire::unpack(first(body, 2).map_or(&[][..], Field::bytes), &crate::value::Type::Dyn).map_err(|err| format!("failed to unserialize {}: {err}", if method == "GetResources" { "attributes" } else { "config" }))?;
        match method {
            // What a query finds may be related to objects nobody manages.
            "GetResources" => Ok(get_resources(core, &wanted, &filter, listed)),
            "GetDataSource" => get_data(core, provider, &wanted, &filter),
            m => Err(format!("unknown method {m}")),
        }
    })
}

/// Asks about every resource instance the run has planned or applied.
pub fn resources(core: &Core) {
    if !active() {
        return;
    }
    let mut subjects = match core.phase() {
        Phase::Apply => Vec::new(),
        _ => planned(core),
    };
    subjects.extend(std::mem::take(&mut *lock(&APPLIED)));
    subjects.sort_by(|a, b| a.addr.cmp(&b.addr));
    // Starting a provider asks the engine about it, so that happens first.
    let used: Vec<String> = subjects.iter().map(|s| s.provider.clone()).chain(lock(&core.state).resources.values().map(|i| i.provider.clone())).chain(lock(&core.changes).values().map(|c| c.provider.clone())).collect();
    for r in used.iter().filter_map(|p| crate::graph::ProvRef::from_state(&core.cfg, p)) {
        let _ = core.provider(&r);
    }
    // What a destroy plan held back.
    if core.opts.destroy && core.phase() == Phase::Plan {
        modules(&core.cfg);
    }
    for later in std::mem::take(&mut *lock(&LATER)) {
        provider(&later.target, &later.addr, later.alias.as_deref(), &later.version, &later.config, later.at);
    }
    let guard = lock(&ENGINE);
    let Some(e) = guard.as_ref() else { return };
    for s in subjects {
        let Some(r) = crate::graph::ProvRef::from_state(&core.cfg, &s.provider) else { continue };
        let Ok(provider) = core.provider(&r) else { continue };
        let response = judge(e, core, &provider, &provider_type(&r), &mod_str(&s.addr.module), s.operation as i64, &s.addr.res.ty, &s.after, &s.before, false);
        report(e, &s.addr.to_string(), &response, declaration(core, &s.addr));
    }
}

fn provider_type(r: &crate::graph::ProvRef) -> String {
    r.addr.to_string().rsplit('/').next().unwrap_or("").to_string()
}

fn declaration(core: &Core, addr: &crate::state::Addr) -> Option<Range> {
    let m = core.cfg.modules.iter().find(|m| m.path.len() == addr.module.len() && m.path.iter().zip(&addr.module).all(|(a, b)| *a == b.0))?;
    m.resources.iter().find(|(k, _)| !k.data && k.ty == addr.res.ty && k.name == addr.res.name).map(|(_, r)| r.range)
}

/// Every known instance of a managed resource type that matches the filter.
fn get_resources(core: &Core, ty: &str, filter: &Value, listed: bool) -> Vec<u8> {
    let mut out = Msg::new();
    let mut partial = false;
    let wanted = filter.unmark_deep();
    let applying = core.phase() == Phase::Apply;
    let changes = lock(&core.changes);
    let state = lock(&core.state);
    let mut found: Vec<Value> = Vec::new();
    for ((addr, deposed), c) in changes.iter() {
        if addr.res.data || &*addr.res.ty != ty || deposed.is_some() {
            continue;
        }
        let value = if applying {
            match stored(core, &state, addr) {
                Some(v) => v,
                None => continue,
            }
        } else {
            c.after.clone()
        };
        if value.is_null() {
            continue;
        }
        // Compared without marks, so that a sensitive attribute can be matched.
        let value = value.unmark_deep();
        let (mut matched, mut unknown) = (true, false);
        for (name, want) in wanted.entries().into_iter().flatten() {
            match value.attr(name).map(|v| v.equals(want)) {
                None | Some(Some(false)) => {
                    matched = false;
                    unknown = false;
                    break;
                }
                Some(None) => unknown = true,
                Some(Some(true)) => {}
            }
        }
        if matched && !unknown {
            found.push(value);
        }
        partial |= unknown;
    }
    partial |= listed && found.is_empty();
    for v in found {
        out = out.msg(1, &crate::wire::pack(&v, &crate::value::Type::Dyn));
    }
    out.int(2, partial as i64).0
}

/// Reads a data source on the engine's behalf.
fn get_data(core: &Core, provider: &crate::provider::Provider, ty: &str, given: &Value) -> Result<Vec<u8>, String> {
    let kind = (true, crate::value::Str::from(ty));
    let schema = provider.schema(&kind).ok_or_else(|| format!("no data source found for {ty}"))?;
    let invalid = |e: String| format!("invalid attributes for {}: {e}", go_quote(ty));
    let want = schema.ty();
    let crate::value::Type::Object(fields) = &want else { return Err(invalid("not an object".into())) };
    let given = given.entries().cloned().unwrap_or_default();
    if let Some(extra) = given.keys().find(|k| !fields.attrs.contains_key(*k)) {
        return Err(invalid(format!("unexpected attribute {}", go_quote(extra))));
    }
    if let Some((name, _)) = schema.attrs.iter().find(|(n, a)| a.required && !given.contains_key(*n)) {
        return Err(invalid(format!("attribute {} is required", go_quote(name))));
    }
    let empty = schema.empty();
    let mut whole = empty.entries().cloned().unwrap_or_default();
    for (k, v) in given {
        let v = v.convert(&fields.attrs[&k]).map_err(|e| invalid(format!("{k}: {e}")))?;
        whole.insert(k, v);
    }
    let config = Value::object(whole);
    let problems = |d: &[crate::provider::PDiag]| d.iter().filter(|d| d.diag.error).map(|d| format!("{}: {}", d.diag.summary, d.diag.detail)).collect::<Vec<_>>().join(", ");
    let bad = provider.validate_resource(&kind, &schema, &config);
    if crate::provider::errors(&bad) {
        return Err(format!("failed to validate data source configuration: {}", problems(&bad)));
    }
    let (state, diags) = provider.read_data(ty, &schema, &config, std::path::Path::new(""), &core.meta(0, provider));
    if crate::provider::errors(&diags) {
        return Err(format!("failed to read data source: {}", problems(&diags)));
    }
    let state = state.unwrap_or_else(|| Value::null(want.clone()));
    Ok(Msg::new().bytes(1, &crate::wire::pack(&state.unmark_deep(), &crate::value::Type::Dyn)).0)
}

// ---- What `query` finds ----

/// One object a `list` block found.
pub struct Listed {
    /// The list block instance.
    pub block: String,
    /// The name the object would have if it were managed.
    pub target: String,
    pub provider: crate::graph::ProvRef,
    pub ty: String,
    /// The arguments that would make it, where they can be told.
    pub generated: Option<Value>,
    pub identity: BTreeMap<String, String>,
    pub at: Range,
}

static LISTED: Mutex<Vec<Listed>> = Mutex::new(Vec::new());

pub fn listed(item: Listed) {
    lock(&LISTED).push(item);
}

#[derive(Clone, Copy, PartialEq)]
enum Verdict {
    Pass,
    Fail,
    Unknown,
    Error,
    Unmatched,
}

impl Verdict {
    fn of(result: i64) -> Verdict {
        match result {
            3 => Verdict::Pass,
            4 => Verdict::Fail,
            1 => Verdict::Unknown,
            _ => Verdict::Error,
        }
    }

    fn word(self) -> &'static str {
        ["pass", "fail", "unknown", "error", "n/a"][self as usize]
    }

    fn label(self, color: bool) -> String {
        match self {
            Verdict::Pass => "Passed".into(),
            Verdict::Fail => crate::render::color("[red]Failed[reset]", color),
            Verdict::Unknown => "Unknown".into(),
            Verdict::Error => "Error".into(),
            Verdict::Unmatched => "N/A".into(),
        }
    }

    fn overall(all: &[Row]) -> Verdict {
        if all.is_empty() {
            return Verdict::Pass;
        }
        let mut out = Verdict::Unmatched;
        for r in all {
            match r.verdict {
                Verdict::Error => return Verdict::Error,
                Verdict::Fail => out = Verdict::Fail,
                Verdict::Unknown if out != Verdict::Fail => out = Verdict::Unknown,
                Verdict::Pass if out == Verdict::Unmatched => out = Verdict::Pass,
                _ => {}
            }
        }
        out
    }
}

/// Orders policies as summaries list them: name, directory, set.
type PolicyKey = (String, String, String);

struct Judged {
    key: PolicyKey,
    meta: Json,
    level: String,
    verdict: Verdict,
    /// The summaries and the whole of what was found wrong.
    problems: Vec<(String, Json)>,
}

struct Row {
    identity: BTreeMap<String, String>,
    target: String,
    verdict: Verdict,
    policies: Vec<Judged>,
}

impl Row {
    fn json(&self) -> Json {
        let mut o = Vec::new();
        if !self.identity.is_empty() {
            o.push(("identity", Json::Obj(self.identity.iter().map(|(k, v)| (k.clone(), Json::str(v))).collect())));
        }
        o.push(("target_address", Json::str(&self.target)));
        o.push(("result", Json::str(self.verdict.word())));
        o.push(("policies", Json::Arr(self.policies.iter().map(|p| {
            let problems = if p.problems.is_empty() { Json::Null } else { Json::Arr(p.problems.iter().map(|x| x.1.clone()).collect()) };
            crate::ui::obj(vec![("policy_metadata", p.meta.clone()), ("diagnostics", problems), ("result", Json::str(p.verdict.word()))])
        }).collect())));
        crate::ui::obj(o)
    }
}

/// Judges everything the query found and tells the results block by block.
pub fn query(core: &Core) {
    let mut found = std::mem::take(&mut *lock(&LISTED));
    if !active() || found.is_empty() {
        return;
    }
    found.sort_by(|a, b| (&a.block, &a.target).cmp(&(&b.block, &b.target)));
    let providers: Vec<_> = found.iter().map(|f| core.provider(&f.provider).ok()).collect();
    let guard = lock(&ENGINE);
    let Some(e) = guard.as_ref() else { return };
    let mut blocks: BTreeMap<String, (Vec<Row>, BTreeMap<PolicyKey, Json>)> = BTreeMap::new();
    for (f, provider) in found.into_iter().zip(providers) {
        let response = match (&f.generated, &provider) {
            (Some(config), Some(p)) if !config.is_null() => judge(e, core, p, &provider_type(&f.provider), "", Operation::Create as i64, &f.ty, config, &Value::null(config.ty.clone()), true),
            (Some(config), None) if !config.is_null() => Response::failed("Failed to evaluate Terraform Policy", format!("Terraform could not prepare policy evaluation for {}: the provider is not available.", f.target)),
            _ => Response { overall: 1, problems: Vec::new(), policies: Vec::new(), enforcements: Vec::new() },
        };
        let mut taken = vec![false; response.problems.len()];
        let mut judged = Vec::new();
        let block = blocks.entry(f.block.clone()).or_default();
        for p in &response.policies {
            let key = (p.address.clone(), p.directory.clone(), p.set.clone());
            block.1.insert(key.clone(), p.meta(None).json());
            let mut problems = Vec::new();
            for (i, x) in response.problems.iter().enumerate() {
                if !taken[i] && !x.meta.name.is_empty() && (&x.meta.name, &x.meta.path, &x.meta.set) == (&key.0, &key.1, &key.2) {
                    taken[i] = true;
                    let mut json = problem_json(x, Some(f.at));
                    // The source of the configuration is not quoted here.
                    if let Json::Obj(o) = &mut json {
                        o.retain(|(k, _)| k != "snippet");
                    }
                    problems.push((x.summary.clone(), json));
                }
            }
            judged.push(Judged { key, meta: p.meta(None).json(), level: p.level.clone(), verdict: Verdict::of(p.result), problems });
        }
        let mut verdict = Verdict::of(response.overall);
        if verdict == Verdict::Pass && judged.is_empty() {
            verdict = Verdict::Unmatched;
        }
        judged.sort_by(|a, b| a.key.cmp(&b.key));
        block.0.push(Row { identity: f.identity, target: f.target.clone(), verdict, policies: judged });
        // What belongs to no policy is told like any other result.
        let mut left = taken.into_iter();
        let rest = Response { overall: 0, problems: response.problems.into_iter().filter(|_| !left.next().unwrap_or(false)).collect(), policies: Vec::new(), enforcements: Vec::new() };
        if !rest.problems.is_empty() {
            report(e, &f.target, &rest, Some(f.at));
        }
    }
    for (rows, _) in blocks.values_mut() {
        rows.sort_by(|a, b| a.target.cmp(&b.target));
    }
    if crate::ui::json() {
        for (address, (rows, seen)) in &blocks {
            let payload = vec![
                ("@policy", Json::str("true")),
                ("list_block_address", Json::str(address)),
                ("overall_result", Json::str(Verdict::overall(rows).word())),
                ("results", Json::Arr(rows.iter().map(Row::json).collect())),
                ("passed_policies", Json::Arr(seen.values().cloned().collect())),
            ];
            crate::ui::emit("info", "Policy query summary", "policy_query_summary", payload);
        }
        return;
    }
    let names: std::collections::BTreeSet<&PolicyKey> = blocks.values().flat_map(|b| b.1.keys()).collect();
    let mut out = format!("Evaluated {} policies.", names.len());
    for n in names {
        out += &format!("\n{}", n.0);
    }
    let mut counts = [0usize; 4];
    for (address, (rows, _)) in &blocks {
        let mut part = format!("Policy results for {address} - {}\n", Verdict::overall(rows).label(e.color));
        let shown = |r: &Row| match r.identity.is_empty() {
            true => "<unknown identity>".to_string(),
            false => r.identity.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(", "),
        };
        let width = rows.iter().map(|r| shown(r).chars().count()).max().unwrap_or(0);
        for r in rows {
            if r.verdict != Verdict::Unmatched && !(r.verdict == Verdict::Pass && r.policies.is_empty()) {
                counts[r.verdict as usize] += 1;
            }
            part += &format!("  {:<width$}  {}\n", shown(r), r.verdict.label(e.color));
            for p in r.policies.iter().filter(|p| matches!(p.verdict, Verdict::Fail | Verdict::Error)) {
                for (summary, _) in &p.problems {
                    part += &format!("    - {}: {summary} ({})\n", p.key.0, p.level);
                }
            }
        }
        out += "\n\n";
        out += part.trim_end_matches('\n');
    }
    out += &format!("\n\nSummary: {} failed, {} passed, {} unknown, {} errored", counts[1], counts[0], counts[2], counts[3]);
    println!("\n{out}");
}
