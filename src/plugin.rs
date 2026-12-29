//! Launches provider executables and talks gRPC to them.
//!
//! This is the client half of HashiCorp's go-plugin: a handshake line on
//! stdout, then HTTP/2 over loopback protected by one-off mutual TLS.

use base64::Engine;
use bytes::Bytes;
use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::crypto::{ring, verify_tls12_signature, verify_tls13_signature, CryptoProvider};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer, ServerName, UnixTime};
use rustls::{DigitallySignedStruct, SignatureScheme};
use std::io::{BufRead, BufReader, Read};
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{mpsc, Arc, OnceLock};
use std::time::Duration;
use tokio::io::{AsyncRead, AsyncWrite};
use tokio::net::TcpStream;
use tokio::runtime::Handle;

const COOKIE: (&str, &str) =
    ("TF_PLUGIN_MAGIC_COOKIE", "d602bf8f470bc67ca7faa0386276bbdd4330efaf76d1a219cb4d6991ca9872b2");
const START_TIMEOUT: Duration = Duration::from_secs(60);

/// All connections share one I/O thread; callers block on their own threads.
pub(crate) fn runtime() -> &'static Handle {
    static RT: OnceLock<Handle> = OnceLock::new();
    RT.get_or_init(|| {
        let (tx, rx) = mpsc::channel();
        std::thread::spawn(move || {
            let rt = tokio::runtime::Builder::new_current_thread().enable_all().build();
            let rt = rt.expect("cannot start I/O runtime");
            let _ = tx.send(rt.handle().clone());
            rt.block_on(std::future::pending::<()>());
        });
        rx.recv().expect("I/O thread exited early")
    })
}

/// Runs a future on the I/O thread and waits for it.
pub(crate) fn wait<T: Send + 'static>(f: impl std::future::Future<Output = T> + Send + 'static) -> Result<T, String> {
    let (tx, rx) = mpsc::sync_channel(1);
    runtime().spawn(async move {
        let _ = tx.send(f.await);
    });
    rx.recv().map_err(|_| "the provider connection was lost".into())
}

pub struct Plugin {
    /// The process, unless something else started it.
    child: Option<std::sync::Mutex<Child>>,
    /// Set once the process has closed its error stream.
    ended: Arc<AtomicBool>,
    http: h2::client::SendRequest<Bytes>,
    /// Negotiated plugin protocol: 5 or 6.
    pub protocol: u32,
}

impl Drop for Plugin {
    fn drop(&mut self) {
        if let Some(c) = &mut self.child {
            let child = c.get_mut().unwrap_or_else(|e| e.into_inner());
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

fn unstarted(exe: &Path, e: &std::io::Error) -> String {
    let e = e.to_string();
    format!("fork/exec {}: {}", exe.display(), e.split(" (os error").next().unwrap_or(&e))
}

/// Kills the process if the handshake does not complete.
struct Guard(Option<Child>);

impl Drop for Guard {
    fn drop(&mut self) {
        if let Some(c) = &mut self.0 {
            let _ = c.kill();
            let _ = c.wait();
        }
    }
}

/// Starts a plugin that runs one command (go-plugin without TLS), sends it a
/// request and passes on each message it answers with. The plugin may itself
/// call the services at `offered`, which it knows as number one and up.
pub fn run_command(exe: &Path, cookie: (&str, &str), service: &str, headers: &[(String, String)], msg: &[u8], offered: &[std::net::SocketAddr], f: &mut dyn FnMut(&[u8]) -> bool) -> Result<(), CommandError> {
    let start = |e: String| CommandError::Start(e);
    let mut child = Command::new(exe)
        .env(cookie.0, cookie.1)
        .env("PLUGIN_MIN_PORT", "10000")
        .env("PLUGIN_MAX_PORT", "25000")
        .env("PLUGIN_PROTOCOL_VERSIONS", "1")
        .stdin(Stdio::inherit())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| start(unstarted(exe, &e)))?;
    let stdout = child.stdout.take();
    let stderr = child.stderr.take();
    let _guard = Guard(Some(child));
    let mut follower = crate::log::Follower::new(exe);
    std::thread::spawn(move || {
        for line in stderr.into_iter().flat_map(|s| BufReader::new(s).split(b'\n')).map_while(Result::ok) {
            follower.line(&String::from_utf8_lossy(&line));
        }
    });
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let Some(out) = stdout else { return };
        let mut out = BufReader::new(out);
        let mut line = String::new();
        let _ = tx.send(out.read_line(&mut line).map(|_| line));
        let _ = std::io::copy(&mut out.by_ref(), &mut std::io::sink());
    });
    let line = match rx.recv_timeout(START_TIMEOUT) {
        Ok(Ok(l)) => l,
        Ok(Err(e)) => return Err(start(format!("reading plugin handshake: {e}"))),
        Err(_) => return Err(start("timeout while waiting for plugin to start".into())),
    };
    let hs = Handshake::parse(&line, &[1]).map_err(start)?;
    let http = connect(hs.place, None).map_err(start)?;
    let _broker = match offered {
        [] => None,
        all => Some(announce(http.clone(), all).map_err(start)?),
    };
    let mut body = vec![0];
    body.extend((msg.len() as u32).to_be_bytes());
    body.extend_from_slice(msg);
    let (uri, headers) = (format!("http://localhost{service}"), headers.to_vec());
    let (tx, rx) = mpsc::channel();
    runtime().spawn(async move {
        let end = messages(http, uri, body.into(), headers, |m| tx.send(Ok(m)).is_ok()).await;
        let _ = tx.send(Err(end));
    });
    loop {
        match rx.recv_timeout(Duration::from_millis(100)) {
            Ok(Ok(m)) => {
                if !f(&m) {
                    return Ok(());
                }
            }
            Ok(Err(end)) => return end.map_err(CommandError::Call),
            // Only commands that call back can be told to stop.
            Err(mpsc::RecvTimeoutError::Timeout) if !offered.is_empty() && crate::term::INTERRUPTS.load(Ordering::Relaxed) > 0 => {
                print!("\n\nOperation Interrupted, any remote operations started will continue\n\n");
                return Err(CommandError::Call(describe("1", "context canceled")));
            }
            Err(mpsc::RecvTimeoutError::Timeout) => {}
            Err(mpsc::RecvTimeoutError::Disconnected) => return Err(CommandError::Call("the plugin connection was lost".into())),
        }
    }
}

/// Tells a plugin where the services are that it may call. It forgets them
/// once the result is dropped.
fn announce(http: h2::client::SendRequest<Bytes>, offered: &[std::net::SocketAddr]) -> Result<tokio::sync::oneshot::Sender<()>, String> {
    let mut data = Vec::new();
    for (i, a) in offered.iter().enumerate() {
        let m = crate::wire::Msg::new().int(1, i as i64 + 1).str(2, "tcp").str(3, &a.to_string()).0;
        data.push(0);
        data.extend((m.len() as u32).to_be_bytes());
        data.extend(m);
    }
    let (done, over) = tokio::sync::oneshot::channel::<()>();
    wait(async move {
        let mut http = http.ready().await.map_err(lost)?;
        let req = http::Request::post("http://localhost/plugin.GRPCBroker/StartStream")
            .version(http::Version::HTTP_2)
            .header("content-type", "application/grpc")
            .header("te", "trailers")
            .body(())
            .map_err(|e| e.to_string())?;
        let (answer, mut tx) = http.send_request(req, false).map_err(lost)?;
        tx.send_data(data.into(), false).map_err(lost)?;
        // The stream stays open, or the plugin gives up on its broker.
        tokio::spawn(async move {
            let _ = over.await;
            drop((answer, tx));
        });
        Ok::<(), String>(())
    })??;
    Ok(done)
}

pub enum CommandError {
    Start(String),
    Call(String),
}

/// Where a plugin listens. Never anywhere but on this machine.
#[derive(Clone, Debug, PartialEq)]
pub enum Place {
    Tcp(std::net::SocketAddr),
    /// The path of a Unix domain socket, which plugins use wherever there are any.
    Socket(String),
}

impl Place {
    pub fn parse(network: &str, addr: &str) -> Result<Place, String> {
        match network {
            "tcp" => {
                let sock: std::net::SocketAddr = addr.parse().map_err(|_| format!("invalid plugin address: {addr}"))?;
                if sock.ip().is_loopback() { Ok(Place::Tcp(sock)) } else { Err(format!("plugin address {sock} is not a loopback address")) }
            }
            "unix" if cfg!(unix) => Ok(Place::Socket(addr.into())),
            n => Err(format!("unsupported plugin address type: {n}")),
        }
    }

    async fn dial(&self) -> Result<Box<dyn Stream>, String> {
        let fail = |e: std::io::Error| format!("connecting to plugin: {e}");
        match self {
            Place::Tcp(a) => {
                let tcp = TcpStream::connect(a).await.map_err(fail)?;
                let _ = tcp.set_nodelay(true);
                Ok(Box::new(tcp))
            }
            #[cfg(unix)]
            Place::Socket(p) => Ok(Box::new(tokio::net::UnixStream::connect(p).await.map_err(fail)?)),
            #[cfg(not(unix))]
            Place::Socket(p) => Err(format!("connecting to plugin: no Unix sockets here for {p}")),
        }
    }
}

trait Stream: AsyncRead + AsyncWrite + Send + Unpin {}
impl<T: AsyncRead + AsyncWrite + Send + Unpin> Stream for T {}

async fn open(place: Place, tls: Option<Arc<rustls::ClientConfig>>) -> Result<h2::client::SendRequest<Bytes>, String> {
    let mut s = place.dial().await?;
    if let Some(tls) = tls {
        let name = ServerName::try_from("localhost").map_err(|e| e.to_string())?;
        let t = tokio_rustls::TlsConnector::from(tls).connect(name, s).await;
        s = Box::new(t.map_err(|e| format!("plugin TLS handshake: {e}"))?);
    }
    let (http, conn) = h2::client::Builder::new()
        .initial_window_size(4 << 20)
        .initial_connection_window_size(8 << 20)
        .max_frame_size(1 << 20)
        .handshake::<_, Bytes>(s)
        .await
        .map_err(|e| format!("plugin HTTP/2 handshake: {e}"))?;
    tokio::spawn(conn);
    Ok(http)
}

pub(crate) fn connect(place: Place, tls: Option<Arc<rustls::ClientConfig>>) -> Result<h2::client::SendRequest<Bytes>, String> {
    wait(async move {
        tokio::time::timeout(START_TIMEOUT, open(place, tls)).await.unwrap_or_else(|_| Err("timeout while connecting to plugin".into()))
    })?
}

impl Plugin {
    /// Connects to a plugin that is already running, as under a debugger.
    pub fn attach(place: &Place, protocol: u32) -> Result<Plugin, String> {
        let http = connect(place.clone(), None)?;
        Ok(Plugin { child: None, ended: Arc::new(AtomicBool::new(true)), http, protocol })
    }

    pub fn launch(exe: &Path) -> Result<Plugin, String> {
        crate::log::event(crate::log::Level::Debug, || format!("starting plugin: path={}", exe.display()));
        // `TF_DISABLE_PLUGIN_TLS` exists for watching a provider's traffic.
        let id = match std::env::var_os("TF_DISABLE_PLUGIN_TLS").is_some_and(|v| !v.is_empty()) {
            true => None,
            false => Some(Identity::generate()?),
        };
        let mut command = Command::new(exe);
        if let Some(id) = &id {
            command.env("PLUGIN_CLIENT_CERT", &id.pem);
        }
        let mut child = command
            .env(COOKIE.0, COOKIE.1)
            .env("PLUGIN_MIN_PORT", "10000")
            .env("PLUGIN_MAX_PORT", "25000")
            .env("PLUGIN_PROTOCOL_VERSIONS", "5,6")
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| unstarted(exe, &e))?;
        let stdout = child.stdout.take();
        let stderr = child.stderr.take();
        let mut guard = Guard(Some(child));

        // Providers log to stderr; it must be drained even when not shown.
        let ended = Arc::new(AtomicBool::new(false));
        let mut follower = crate::log::Follower::new(exe);
        let done = ended.clone();
        std::thread::spawn(move || {
            for line in stderr.into_iter().flat_map(|s| BufReader::new(s).split(b'\n')).map_while(Result::ok) {
                follower.line(&String::from_utf8_lossy(&line));
            }
            done.store(true, Ordering::Release);
        });
        let (tx, rx) = mpsc::channel();
        std::thread::spawn(move || {
            let Some(out) = stdout else { return };
            let mut out = BufReader::new(out);
            let mut line = String::new();
            let _ = tx.send(out.read_line(&mut line).map(|_| line));
            let _ = std::io::copy(&mut out.by_ref(), &mut std::io::sink());
        });
        let line = match rx.recv_timeout(START_TIMEOUT) {
            Ok(Ok(l)) => l,
            Ok(Err(e)) => return Err(format!("reading plugin handshake: {e}")),
            Err(_) => return Err("timeout while waiting for plugin to start".into()),
        };
        let hs = Handshake::parse(&line, &[5, 6])?;
        let tls = match id {
            Some(_) if hs.cert.is_empty() => return Err("the plugin did not provide a TLS certificate".into()),
            Some(id) => Some(id.client_config(hs.cert)?),
            None => None,
        };
        let http = connect(hs.place, tls)?;
        let child = guard.0.take().ok_or("plugin process is gone")?;
        Ok(Plugin { child: Some(std::sync::Mutex::new(child)), ended, http, protocol: hs.protocol })
    }

    /// Calls a method that answers with a series of messages. The call is
    /// dropped as soon as `f` returns false.
    pub fn stream(&self, method: &str, msg: &[u8], f: &mut dyn FnMut(&[u8]) -> bool) -> Result<(), String> {
        let (uri, body) = self.request(method, msg);
        let http = self.http.clone();
        let (tx, rx) = mpsc::channel();
        runtime().spawn(async move {
            let end = messages(http, uri, body, Vec::new(), |m| tx.send(Ok(m)).is_ok()).await;
            let _ = tx.send(Err(end));
        });
        for m in rx {
            match m {
                Ok(m) => {
                    if !f(&m) {
                        return Ok(());
                    }
                }
                Err(end) => return end,
            }
        }
        Err("the provider connection was lost".into())
    }

    fn request(&self, method: &str, msg: &[u8]) -> (String, Bytes) {
        let uri = format!("https://localhost/tfplugin{}.Provider/{method}", self.protocol);
        let mut body = Vec::with_capacity(msg.len() + 5);
        body.push(0);
        body.extend((msg.len() as u32).to_be_bytes());
        body.extend_from_slice(msg);
        (uri, body.into())
    }

    /// Performs a call that takes a series of messages and answers once.
    #[cfg(feature = "experiments")]
    pub fn upload(&self, method: &str, msgs: &[Vec<u8>]) -> Result<Vec<u8>, String> {
        let uri = self.request(method, &[]).0;
        let mut body = Vec::new();
        for m in msgs {
            body.push(0);
            body.extend((m.len() as u32).to_be_bytes());
            body.extend_from_slice(m);
        }
        let http = self.http.clone();
        wait(unary(http, uri, body.into()))?.map_err(|e| self.explain(method, e))
    }

    /// Performs one unary call on the provider service.
    pub fn call(&self, method: &str, msg: &[u8]) -> Result<Vec<u8>, String> {
        let (uri, body) = self.request(method, msg);
        let http = self.http.clone();
        crate::log::event(crate::log::Level::Trace, || format!("GRPCProvider: {method}"));
        wait(unary(http, uri, body))?.map_err(|e| self.explain(method, e))
    }

    /// Describes a failed call. What a plugin reports about its actual work
    /// comes with its answers, so this is about the plugin itself.
    fn explain(&self, method: &str, e: Failure) -> String {
        let name = match method {
            "GetSchema" => "GetProviderSchema",
            "Configure" => "ConfigureProvider",
            "ValidateResourceTypeConfig" => "ValidateResourceConfig",
            "ValidateDataSourceConfig" => "ValidateDataResourceConfig",
            "PrepareProviderConfig" => "ValidateProviderConfig",
            m => m,
        };
        let name = format!("plugin{}.(*GRPCProvider).{name}", if self.protocol == 6 { "6" } else { "" });
        let text = match e {
            Failure::Unimplemented => return "unimplemented".into(),
            Failure::Lost(why) => {
                crate::log::event(crate::log::Level::Error, || format!("{name}: {why}"));
                // What it still has to say may explain the crash.
                for _ in 0..100 {
                    if self.ended.load(Ordering::Acquire) {
                        break;
                    }
                    std::thread::sleep(Duration::from_millis(10));
                }
                format!("{SILENT}{name} call. The plugin logs may contain more details.")
            }
            Failure::Cancelled => format!("The {name} request{CANCELLED}"),
            Failure::Other(m) => format!("The plugin returned an unexpected error from {name}: {m}"),
        };
        crate::log::event(crate::log::Level::Error, || text.clone());
        text
    }
}

/// How a message about a plugin that is gone begins.
pub const SILENT: &str = "The plugin encountered an error, and failed to respond to the ";
/// How a message about a cancelled call ends.
pub const CANCELLED: &str = " was cancelled.";

/// Why a call has no answer.
enum Failure {
    Unimplemented,
    Cancelled,
    Lost(String),
    Other(String),
}

impl From<String> for Failure {
    fn from(m: String) -> Failure {
        Failure::Lost(m)
    }
}

const CODES: [&str; 17] = ["OK", "Canceled", "Unknown", "InvalidArgument", "DeadlineExceeded", "NotFound", "AlreadyExists", "PermissionDenied", "ResourceExhausted", "FailedPrecondition", "Aborted", "OutOfRange", "Unimplemented", "Internal", "Unavailable", "DataLoss", "Unauthenticated"];

fn describe(code: &str, message: &str) -> String {
    let name = code.parse::<usize>().ok().and_then(|n| CODES.get(n)).map_or(format!("Code({code})"), |c| c.to_string());
    format!("rpc error: code = {name} desc = {message}")
}

fn lost(e: h2::Error) -> String {
    format!("the plugin connection failed: {e}")
}

async fn send(http: h2::client::SendRequest<Bytes>, uri: String, body: Bytes, headers: &[(String, String)]) -> Result<(http::response::Parts, h2::RecvStream), String> {
    let mut http = http.ready().await.map_err(lost)?;
    let mut req = http::Request::post(uri)
        .version(http::Version::HTTP_2)
        .header("content-type", "application/grpc")
        .header("te", "trailers");
    for (name, value) in headers {
        req = req.header(name.as_str(), value.as_str());
    }
    let req = req
        .body(())
        .map_err(|e| e.to_string())?;
    let (resp, mut tx) = http.send_request(req, false).map_err(lost)?;
    tx.send_data(body, true).map_err(lost)?;
    Ok(resp.await.map_err(lost)?.into_parts())
}

/// The status a call ended with: its code and message.
async fn status(head: &http::response::Parts, rx: &mut h2::RecvStream) -> Result<(String, String), String> {
    let trailers = rx.trailers().await.map_err(lost)?;
    let get = |k: &str| {
        let from = trailers.as_ref().and_then(|t| t.get(k)).or(head.headers.get(k));
        from.and_then(|v| v.to_str().ok()).unwrap_or("").to_string()
    };
    let code = get("grpc-status");
    if code.is_empty() {
        return Err(format!("the plugin sent an invalid response (HTTP {})", head.status));
    }
    Ok((code, percent_decode(&get("grpc-message"))))
}

/// Passes on every message of a response until `f` returns false.
pub(crate) async fn messages(http: h2::client::SendRequest<Bytes>, uri: String, body: Bytes, headers: Vec<(String, String)>, mut f: impl FnMut(Vec<u8>) -> bool) -> Result<(), String> {
    let (head, mut rx) = send(http, uri, body, &headers).await?;
    let mut data: Vec<u8> = Vec::new();
    while let Some(chunk) = rx.data().await {
        let chunk = chunk.map_err(|e| describe("14", &format!("error reading from server: {e}")))?;
        let _ = rx.flow_control().release_capacity(chunk.len());
        data.extend_from_slice(&chunk);
        let mut at = 0;
        while let Some(h) = data.get(at..at + 5) {
            if h[0] != 0 {
                return Err("the plugin sent a malformed message".into());
            }
            let len = u32::from_be_bytes([h[1], h[2], h[3], h[4]]) as usize;
            let Some(m) = data.get(at + 5..at + 5 + len) else { break };
            if !f(m.to_vec()) {
                return Ok(());
            }
            at += 5 + len;
        }
        data.drain(..at);
    }
    let (code, message) = status(&head, &mut rx).await?;
    match code.parse::<usize>() {
        Ok(0) if data.is_empty() => Ok(()),
        Ok(0) => Err("the plugin sent a truncated message".into()),
        _ => Err(describe(&code, &message)),
    }
}

/// Runs something on the I/O thread without waiting for it.
pub(crate) fn spawn(f: impl std::future::Future<Output = ()> + Send + 'static) {
    runtime().spawn(f);
}

/// One unary call whose failure is described as gRPC describes it.
pub(crate) async fn invoke(http: h2::client::SendRequest<Bytes>, uri: String, body: Bytes) -> Result<Vec<u8>, String> {
    unary(http, uri, body).await.map_err(|e| match e {
        Failure::Unimplemented => describe("12", "unimplemented"),
        Failure::Cancelled => describe("1", "context canceled"),
        Failure::Lost(m) => describe("14", &m),
        Failure::Other(m) => m,
    })
}

async fn unary(http: h2::client::SendRequest<Bytes>, uri: String, body: Bytes) -> Result<Vec<u8>, Failure> {
    let (head, mut rx) = send(http, uri, body, &[]).await?;
    let mut data = Vec::new();
    while let Some(chunk) = rx.data().await {
        let chunk = chunk.map_err(lost)?;
        let _ = rx.flow_control().release_capacity(chunk.len());
        data.extend_from_slice(&chunk);
    }
    match status(&head, &mut rx).await? {
        (c, _) if c == "0" => {}
        (c, _) if c == "12" => return Err(Failure::Unimplemented),
        (c, _) if c == "1" => return Err(Failure::Cancelled),
        (c, m) if c == "14" => return Err(Failure::Lost(m)),
        (c, m) => return Err(Failure::Other(describe(&c, &m))),
    }
    // One uncompressed length-prefixed message is expected.
    if data.len() < 5 || data[0] != 0 {
        return Err(Failure::Other("the plugin sent a malformed message".into()));
    }
    let len = u32::from_be_bytes([data[1], data[2], data[3], data[4]]) as usize;
    if data.len() - 5 != len {
        return Err(Failure::Other("the plugin sent a truncated message".into()));
    }
    data.drain(..5);
    Ok(data)
}

fn percent_decode(s: &str) -> String {
    let b = s.as_bytes();
    let (mut out, mut i) = (Vec::new(), 0);
    while i < b.len() {
        let hex = s.get(i + 1..i + 3).filter(|_| b[i] == b'%').and_then(|h| u8::from_str_radix(h, 16).ok());
        out.push(hex.unwrap_or(b[i]));
        i += if hex.is_some() { 3 } else { 1 };
    }
    String::from_utf8_lossy(&out).into_owned()
}

#[derive(Debug)]
pub(crate) struct Handshake {
    protocol: u32,
    pub(crate) place: Place,
    pub(crate) cert: Vec<u8>,
}

impl Handshake {
    /// Parses `CORE|APP|NETWORK|ADDRESS|PROTOCOL|CERT`.
    pub(crate) fn parse(line: &str, versions: &[u32]) -> Result<Handshake, String> {
        let p: Vec<&str> = line.trim().split('|').collect();
        if p.len() < 4 {
            return Err(format!("Unrecognized remote plugin message: {}\nThis usually means\n  the plugin was not compiled for this architecture,\n  the plugin is missing dynamic-link libraries necessary to run,\n  the plugin is not executable by this process due to file permissions, or\n  the plugin failed to negotiate the initial go-plugin protocol handshake", line.trim()));
        }
        if p[0] != "1" {
            return Err(format!("incompatible core API version with plugin. Plugin version: {}, Core version: 1", p[0]));
        }
        let protocol = p[1].parse().ok().filter(|v| versions.contains(v));
        let known = versions.iter().map(u32::to_string).collect::<Vec<_>>().join(" ");
        let protocol = protocol.ok_or(format!("Incompatible API version with plugin. Plugin version: {}, Client versions: [{known}]", p[1]))?;
        let place = Place::parse(p[2], p[3])?;
        if p.get(4) != Some(&"grpc") {
            return Err(format!("unsupported plugin protocol {:?}. Supported: [grpc]", p.get(4).unwrap_or(&"netrpc")));
        }
        let cert = base64::engine::general_purpose::STANDARD_NO_PAD.decode(p.get(5).unwrap_or(&""));
        let cert = cert.map_err(|e| format!("error parsing server cert: {e}"))?;
        Ok(Handshake { protocol, place, cert })
    }
}

/// The certificate this process presents to one plugin.
pub(crate) struct Identity {
    pub(crate) pem: String,
    cert: CertificateDer<'static>,
    key: PrivateKeyDer<'static>,
}

impl Identity {
    pub(crate) fn generate() -> Result<Identity, String> {
        use rcgen::{BasicConstraints, CertificateParams, DnType, ExtendedKeyUsagePurpose as E, IsCa, KeyPair, KeyUsagePurpose as U};
        let err = |e: rcgen::Error| format!("generating client certificate: {e}");
        let key = KeyPair::generate().map_err(err)?;
        let mut p = CertificateParams::new(vec!["localhost".to_string()]).map_err(err)?;
        p.distinguished_name.push(DnType::CommonName, "localhost");
        p.distinguished_name.push(DnType::OrganizationName, "HashiCorp");
        // The plugin trusts this certificate as its own authority.
        p.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
        p.key_usages = vec![U::DigitalSignature, U::KeyEncipherment, U::KeyAgreement, U::KeyCertSign];
        p.extended_key_usages = vec![E::ClientAuth, E::ServerAuth];
        let cert = p.self_signed(&key).map_err(err)?;
        Ok(Identity {
            pem: cert.pem(),
            cert: cert.der().clone(),
            key: PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(key.serialize_der())),
        })
    }

    pub(crate) fn der(&self) -> &[u8] {
        self.cert.as_ref()
    }

    /// What the plugin must present to call back.
    pub(crate) fn server_config(&self, plugin: Vec<u8>) -> Result<Arc<rustls::ServerConfig>, String> {
        #[allow(deprecated)]
        let provider = Arc::new(ring::default_provider());
        let mut cfg = rustls::ServerConfig::builder_with_provider(provider.clone())
            .with_safe_default_protocol_versions()
            .map_err(|e| e.to_string())?
            .with_client_cert_verifier(Arc::new(Pinned { cert: plugin, provider }))
            .with_single_cert(vec![self.cert.clone()], self.key.clone_key())
            .map_err(|e| e.to_string())?;
        cfg.alpn_protocols = vec![b"h2".to_vec()];
        Ok(Arc::new(cfg))
    }

    pub(crate) fn client_config(self, server: Vec<u8>) -> Result<Arc<rustls::ClientConfig>, String> {
        // Loopback only, with a key that lives as long as one plugin process.
        #[allow(deprecated)]
        let provider = Arc::new(ring::default_provider());
        let mut cfg = rustls::ClientConfig::builder_with_provider(provider.clone())
            .with_safe_default_protocol_versions()
            .map_err(|e| e.to_string())?
            .dangerous()
            .with_custom_certificate_verifier(Arc::new(Pinned { cert: server, provider }))
            .with_client_auth_cert(vec![self.cert], self.key)
            .map_err(|e| e.to_string())?;
        cfg.alpn_protocols = vec![b"h2".to_vec()];
        Ok(Arc::new(cfg))
    }
}

/// Accepts exactly the certificate announced on the plugin's stdout.
///
/// go-plugin uses P-521 keys, which *ring* cannot verify, so that one
/// signature scheme is checked with the `p521` crate.
#[derive(Debug)]
struct Pinned {
    cert: Vec<u8>,
    provider: Arc<CryptoProvider>,
}

impl Pinned {
    fn check(
        &self,
        msg: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
        other: impl FnOnce() -> Result<HandshakeSignatureValid, rustls::Error>,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        if dss.scheme != SignatureScheme::ECDSA_NISTP521_SHA512 {
            return other();
        }
        use p521::ecdsa::{signature::Verifier, Signature, VerifyingKey};
        let bad = || rustls::Error::InvalidCertificate(rustls::CertificateError::BadSignature);
        let key = VerifyingKey::from_sec1_bytes(p521_point(cert).ok_or_else(bad)?).map_err(|_| bad())?;
        let sig = Signature::from_der(dss.signature()).map_err(|_| bad())?;
        key.verify(msg, &sig).map_err(|_| bad())?;
        Ok(HandshakeSignatureValid::assertion())
    }
}

/// Finds the public key point after the secp521r1 identifier in a certificate.
fn p521_point(cert: &[u8]) -> Option<&[u8]> {
    const HEAD: [u8; 11] = [0x06, 0x05, 0x2b, 0x81, 0x04, 0x00, 0x23, 0x03, 0x81, 0x86, 0x00];
    let at = cert.windows(HEAD.len()).position(|w| w == HEAD)? + HEAD.len();
    cert.get(at..at + 133)
}

impl rustls::server::danger::ClientCertVerifier for Pinned {
    fn root_hint_subjects(&self) -> &[rustls::DistinguishedName] {
        &[]
    }

    fn verify_client_cert(&self, end_entity: &CertificateDer<'_>, _: &[CertificateDer<'_>], _: UnixTime) -> Result<rustls::server::danger::ClientCertVerified, rustls::Error> {
        if end_entity.as_ref() == self.cert {
            Ok(rustls::server::danger::ClientCertVerified::assertion())
        } else {
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::UnknownIssuer))
        }
    }

    fn verify_tls12_signature(&self, m: &[u8], c: &CertificateDer<'_>, d: &DigitallySignedStruct) -> Result<HandshakeSignatureValid, rustls::Error> {
        self.check(m, c, d, || verify_tls12_signature(m, c, d, &self.provider.signature_verification_algorithms))
    }

    fn verify_tls13_signature(&self, m: &[u8], c: &CertificateDer<'_>, d: &DigitallySignedStruct) -> Result<HandshakeSignatureValid, rustls::Error> {
        self.check(m, c, d, || verify_tls13_signature(m, c, d, &self.provider.signature_verification_algorithms))
    }

    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        ServerCertVerifier::supported_verify_schemes(self)
    }
}

impl ServerCertVerifier for Pinned {
    fn verify_server_cert(
        &self,
        end_entity: &CertificateDer<'_>,
        _: &[CertificateDer<'_>],
        _: &ServerName<'_>,
        _: &[u8],
        _: UnixTime,
    ) -> Result<ServerCertVerified, rustls::Error> {
        if end_entity.as_ref() == self.cert {
            Ok(ServerCertVerified::assertion())
        } else {
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::UnknownIssuer))
        }
    }

    fn verify_tls12_signature(&self, m: &[u8], c: &CertificateDer<'_>, d: &DigitallySignedStruct) -> Result<HandshakeSignatureValid, rustls::Error> {
        self.check(m, c, d, || verify_tls12_signature(m, c, d, &self.provider.signature_verification_algorithms))
    }

    fn verify_tls13_signature(&self, m: &[u8], c: &CertificateDer<'_>, d: &DigitallySignedStruct) -> Result<HandshakeSignatureValid, rustls::Error> {
        self.check(m, c, d, || verify_tls13_signature(m, c, d, &self.provider.signature_verification_algorithms))
    }

    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        let mut s = self.provider.signature_verification_algorithms.supported_schemes();
        s.push(SignatureScheme::ECDSA_NISTP521_SHA512);
        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn handshake_line_is_validated() {
        let ok = Handshake::parse("1|5|tcp|127.0.0.1:10000|grpc|AAAA\n", &[5, 6]).unwrap();
        assert_eq!((ok.protocol, &ok.place, ok.cert.len()), (5, &Place::Tcp(([127, 0, 0, 1], 10000).into()), 3));
        for bad in [
            "", "hello", "2|5|tcp|127.0.0.1:1|grpc|AAAA", "1|4|tcp|127.0.0.1:1|grpc|AAAA",
            "1|5|tcp|10.0.0.1:1|grpc|AAAA", "1|5|unix|/tmp/x|grpc|AAAA", "1|5|tcp|127.0.0.1:1|netrpc|AAAA",
            "1|5|tcp|127.0.0.1:1|grpc|!!",
        ] {
            assert!(Handshake::parse(bad, &[5, 6]).is_err(), "{bad}");
        }
    }

    #[test]
    fn grpc_messages_are_percent_decoded() {
        assert_eq!(percent_decode("a%20b%zz%"), "a b%zz%");
    }

    /// Talks to a real provider when one is available locally.
    #[test]
    fn real_provider_answers_schema_request() {
        let Ok(exe) = std::env::var("TFRS_TEST_PROVIDER") else { return };
        let p = Plugin::launch(Path::new(&exe)).unwrap();
        let method = if p.protocol == 5 { "GetSchema" } else { "GetProviderSchema" };
        let resp = p.call(method, &[]).unwrap();
        let types = crate::wire::Fields(&resp).filter(|(n, _)| *n == 2).count();
        eprintln!("protocol {} with {types} resource types, {} bytes", p.protocol, resp.len());
        assert!(types > 0);
        assert!(p.call("NoSuchMethod", &[]).is_err());
    }
}
