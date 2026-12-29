//! SSH connections, with file transfer over the `scp` protocol.

use super::{ip_format, Args, Failure, Lines, Res, Say};
use crate::core::STOP;
use russh::client::{self, AuthResult, Handle, KeyboardInteractiveAuthResponse, Msg};
use russh::keys::agent::client::AgentClient;
use russh::keys::agent::AgentIdentity;
use russh::keys::{ssh_key, Certificate, PrivateKey, PrivateKeyWithHashAlg, PublicKey, PublicKeyOrCertificate};
use russh::{Channel, ChannelMsg, ChannelWriteHalf, Pty};
use std::future::Future;
use std::io::Read;
use std::path::Path;
use std::sync::atomic::Ordering;
use std::sync::Arc;
use std::time::{Duration, Instant, SystemTime};
use tokio::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt};
use tokio::net::TcpStream;
use tokio::sync::mpsc;

const DIAL: Duration = Duration::from_secs(15);
const SHEBANG: &[u8] = b"#!/bin/sh\n";

trait Duplex: AsyncRead + AsyncWrite + Send + Unpin {}
impl<T: AsyncRead + AsyncWrite + Send + Unpin> Duplex for T {}
type Stream = Box<dyn Duplex>;

/// How to reach and enter one host.
struct Target {
    /// The host as written in a URL: IPv6 addresses are bracketed.
    host: String,
    port: u16,
    user: String,
    password: String,
    key: Option<Arc<PrivateKey>>,
    cert: Option<Certificate>,
    host_key: Option<PublicKey>,
}

struct Proxy {
    scheme: String,
    addr: String,
    user: String,
    password: String,
}

pub struct Ssh {
    rt: tokio::runtime::Runtime,
    main: Target,
    bastion: Option<Target>,
    proxy: Option<Proxy>,
    agent: Option<String>,
    windows: bool,
    pub script_path: String,
    pub timeout: Duration,
    session: Option<Handle<Client>>,
    /// Carries the main session, so it must live as long.
    jump: Option<Handle<Client>>,
}

fn private_key(pem: &str) -> Res<Option<Arc<PrivateKey>>> {
    if pem.is_empty() {
        return Ok(None);
    }
    if !pem.contains("-----BEGIN ") {
        return Err("Failed to read ssh private key: no key found".into());
    }
    let locked = "Failed to read ssh private key: password protected keys are\nnot supported. Please decrypt the key prior to use.";
    if pem.contains("Proc-Type: 4,ENCRYPTED") {
        return Err(locked.into());
    }
    let k = russh::keys::decode_secret_key(pem, None).map_err(|e| format!("Failed to parse ssh private key: {e}"))?;
    if k.is_encrypted() {
        return Err(locked.into());
    }
    Ok(Some(Arc::new(k)))
}

impl Target {
    fn new(a: &Args, prefix: &str, port: u16) -> Res<Target> {
        let f = |n: &str| a.text(&format!("{prefix}{n}"));
        let (cert, host_key) = (f("certificate"), f("host_key"));
        let key = private_key(&f("private_key"))?;
        Ok(Target {
            host: ip_format(&f("host")), port, user: f("user"), password: f("password"),
            cert: match key.is_some() && !cert.is_empty() {
                true => Some(Certificate::from_openssh(cert.trim()).map_err(|e| format!("failed to parse certificate: {e}"))?),
                false => None,
            },
            key,
            host_key: match host_key.trim() {
                "" => None,
                k => Some(PublicKey::from_openssh(k).map_err(|e| format!("invalid host key: {e}"))?),
            },
        })
    }

    fn addr(&self) -> String {
        format!("{}:{}", self.host, self.port)
    }

    fn describe(&self, agent: bool) -> String {
        format!(
            "  User: {}\n  Password: {}\n  Private key: {}\n  Certificate: {}\n  SSH Agent: {agent}\n  Checking Host Key: {}",
            self.user, !self.password.is_empty(), self.key.is_some(), self.cert.is_some(), self.host_key.is_some()
        )
    }
}

impl Ssh {
    pub fn new(a: &Args) -> Res<Ssh> {
        let agent = a.flag("agent").unwrap_or_else(|| std::env::var_os("SSH_AUTH_SOCK").is_some_and(|v| !v.is_empty()));
        if a.text("host").is_empty() {
            return Err("host for provisioner cannot be empty".into());
        }
        let or = |p: u16, d: u16| if p == 0 { d } else { p };
        let mut main = Target::new(a, "", or(a.port("port")?, 22))?;
        if main.user.is_empty() {
            main.user = "root".into();
        }
        let windows = match &*a.text("target_platform") {
            "" | "unix" => false,
            "windows" => true,
            _ => return Err("target_platform for provisioner has to be either unix or windows".into()),
        };
        let mut script_path = a.text("script_path");
        if script_path.is_empty() {
            script_path = if windows { "C:/windows/temp/terraform_%RAND%.cmd" } else { "/tmp/terraform_%RAND%.sh" }.into();
        }
        let mut bastion = None;
        if !a.text("bastion_host").is_empty() {
            let mut b = Target::new(a, "bastion_", or(a.port("bastion_port")?, main.port))?;
            if b.user.is_empty() {
                b.user.clone_from(&main.user);
            }
            if b.password.is_empty() {
                b.password.clone_from(&main.password);
            }
            if b.key.is_none() {
                b.key.clone_from(&main.key);
            }
            if b.cert.is_none() && b.key.is_some() {
                b.cert.clone_from(&main.cert);
            }
            bastion = Some(b);
        }
        let proxy = match &*a.text("proxy_host") {
            "" => None,
            h => Some(Proxy {
                scheme: Some(a.text("proxy_scheme")).filter(|s| !s.is_empty()).unwrap_or("http".into()),
                addr: format!("{}:{}", ip_format(h), a.port("proxy_port")?), user: a.text("proxy_user_name"), password: a.text("proxy_user_password"),
            }),
        };
        let rt = tokio::runtime::Builder::new_current_thread().enable_all().build().map_err(|e| e.to_string())?;
        if agent {
            rt.block_on(agent_stream())?;
        }
        Ok(Ssh { rt, main, bastion, proxy, agent: agent.then(|| a.text("agent_identity")), windows, script_path, timeout: a.timeout(), session: None, jump: None })
    }

    pub(super) fn connect(&mut self, say: Option<Say>, end: Instant) -> Result<(), Failure> {
        (self.session, self.jump) = (None, None);
        if let Some(say) = say {
            let agent = self.agent.is_some();
            let lines = |t: String| Lines::default().feed(format!("{t}\n").as_bytes(), say);
            lines(format!("Connecting to remote host via SSH...\n  Host: {}\n{}\n  Target Platform: {}", self.main.host, self.main.describe(agent), if self.windows { "windows" } else { "unix" }));
            if let Some(b) = &self.bastion {
                lines(format!("Using configured bastion host...\n  Host: {}\n{}", b.host, b.describe(agent)));
            }
            if let Some(p) = &self.proxy {
                let (h, port) = p.addr.rsplit_once(':').unwrap_or((&p.addr, ""));
                lines(format!("Using configured proxy host...\n  ProxyHost: {h}\n  ProxyPort: {port}\n  ProxyUserName: {}\n  ProxyUserPassword: {}", p.user, !p.password.is_empty()));
            }
        }
        let left = end.saturating_duration_since(Instant::now()).max(Duration::from_secs(1));
        let f = async { tokio::time::timeout(left, self.open()).await.unwrap_or_else(|_| Err(Failure::Retry(super::CUT_SHORT.into()))) };
        let r = self.rt.block_on(guard(f)).unwrap_or_else(|e| Err(Failure::Fatal(e)))?;
        (self.session, self.jump) = (Some(r.0), r.1);
        if let Some(say) = say {
            say("Connected!");
        }
        Ok(())
    }

    async fn open(&self) -> Result<(Handle<Client>, Option<Handle<Client>>), Failure> {
        let first = self.bastion.as_ref().unwrap_or(&self.main);
        let tcp = match &self.proxy {
            Some(p) => p.dial(&first.addr()).await,
            None => dial(&first.addr()).await,
        };
        let session = self.enter(first, tcp.map_err(Failure::Retry)?).await;
        let Some(_) = &self.bastion else { return Ok((session?, None)) };
        let jump = session.map_err(|e| match e {
            Failure::Retry(e) => Failure::Retry(format!("Error connecting to bastion: {e}")),
            f => f,
        })?;
        let host = self.main.host.trim_matches(['[', ']']);
        let ch = jump.channel_open_direct_tcpip(host, self.main.port.into(), "127.0.0.1", 0).await.map_err(|e| Failure::Retry(format!("cannot reach {} from the bastion: {e}", self.main.addr())))?;
        Ok((self.enter(&self.main, Box::new(ch.into_stream())).await?, Some(jump)))
    }

    /// Performs the handshake and logs in.
    async fn enter(&self, t: &Target, io: Stream) -> Result<Handle<Client>, Failure> {
        let fail = |e: String| Failure::Retry(format!("SSH authentication failed ({}@{}): ssh: handshake failed: {e}", t.user, t.addr()));
        let mut conf = client::Config::default();
        (conf.keepalive_interval, conf.keepalive_max, conf.nodelay) = (Some(Duration::from_secs(2)), 60, true);
        let h = Client { key: t.host_key.clone(), host: t.host.trim_matches(['[', ']']).into(), forward: self.agent.is_some() };
        let mut s = client::connect_stream(Arc::new(conf), io, h).await.map_err(|e| fail(match e {
            russh::Error::UnknownKey => "knownhosts: key mismatch".into(),
            e => e.to_string(),
        }))?;
        let mut tried = vec!["none"];
        if self.login(&mut s, t, &mut tried).await.map_err(fail)? {
            return Ok(s);
        }
        tried.dedup();
        Err(fail(format!("ssh: unable to authenticate, attempted methods [{}], no supported methods remain", tried.join(" "))))
    }

    async fn login(&self, s: &mut Handle<Client>, t: &Target, tried: &mut Vec<&str>) -> Res<bool> {
        let err = |e: russh::Error| e.to_string();
        if s.authenticate_none(&t.user).await.map_err(err)?.success() {
            return Ok(true);
        }
        if let Some(k) = &t.key {
            tried.push("publickey");
            let hash = s.best_supported_rsa_hash().await.map_err(err)?.flatten();
            let k = PrivateKeyWithHashAlg::new(k.clone(), hash);
            let r = match &t.cert {
                Some(c) => s.authenticate_openssh_cert(&t.user, k, c.clone()).await,
                None => s.authenticate_publickey(&t.user, k).await,
            };
            if r.map_err(err)?.success() {
                return Ok(true);
            }
        }
        if !t.password.is_empty() {
            tried.push("password");
            if s.authenticate_password(&t.user, &t.password).await.map_err(err)?.success() {
                return Ok(true);
            }
            tried.push("keyboard-interactive");
            let mut r = s.authenticate_keyboard_interactive_start(&t.user, None).await.map_err(err)?;
            // A server asking endlessly is not going to be satisfied.
            for _ in 0..10 {
                r = match r {
                    KeyboardInteractiveAuthResponse::Success => return Ok(true),
                    KeyboardInteractiveAuthResponse::Failure { .. } => break,
                    KeyboardInteractiveAuthResponse::InfoRequest { prompts, .. } => {
                        s.authenticate_keyboard_interactive_respond(vec![t.password.clone(); prompts.len()]).await.map_err(err)?
                    }
                };
            }
        }
        if let Some(id) = &self.agent {
            tried.push("publickey");
            let mut agent = AgentClient::connect(agent_stream().await?);
            let mut ids = agent.request_identities().await.map_err(|e| format!("cannot list the SSH agent's keys: {e}"))?;
            prefer(&mut ids, id);
            let hash = s.best_supported_rsa_hash().await.map_err(err)?.flatten();
            for i in ids {
                let r = match i {
                    AgentIdentity::PublicKey { key, .. } => {
                        let hash = hash.filter(|_| key.algorithm().is_rsa());
                        s.authenticate_publickey_with(&t.user, key, hash, &mut agent).await
                    }
                    AgentIdentity::Certificate { certificate, .. } => {
                        let hash = hash.filter(|_| certificate.algorithm().is_rsa());
                        s.authenticate_certificate_with(&t.user, certificate, hash, &mut agent).await
                    }
                };
                // One key the agent cannot use says nothing about the others.
                if matches!(r, Ok(AuthResult::Success)) {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    // ---- commands ----

    /// Opens a channel, reconnecting once if the session has died.
    fn channel(&mut self) -> Res<Channel<Msg>> {
        if let Some(s) = &self.session {
            if let Ok(c) = self.rt.block_on(guard(s.channel_open_session()))? {
                return Ok(c);
            }
        }
        self.connect(None, Instant::now() + self.timeout).map_err(|e| match e {
            Failure::Retry(e) | Failure::Fatal(e) => e,
        })?;
        let s = self.session.as_ref().ok_or("ssh client is not connected")?;
        self.rt.block_on(guard(s.channel_open_session()))?.map_err(|e| e.to_string())
    }

    pub fn run(&mut self, cmd: &str, say: Say) -> Res<()> {
        let mut ch = self.channel()?;
        let (pty, forward) = (!self.windows, self.agent.is_some());
        let fail = |e: String| format!("error executing {}: {e}", crate::value::go_quote(cmd));
        let work = async {
            let err = |e: russh::Error| e.to_string();
            if forward {
                // Scripts work without it unless they use the agent themselves.
                let _ = ch.agent_forward(false).await;
            }
            if pty {
                ch.request_pty(true, "xterm", 40, 80, 0, 0, &[(Pty::ECHO, 0), (Pty::TTY_OP_ISPEED, 14400), (Pty::TTY_OP_OSPEED, 14400)]).await.map_err(err)?;
                accepted(&mut ch).await.map_err(|()| "ssh: pty-req failed")?;
            }
            ch.exec(true, format!("{}\n", cmd.trim())).await.map_err(err)?;
            accepted(&mut ch).await.map_err(|()| "ssh: the server refused to run the command")?;
            let (mut out, mut errs) = (Lines::default(), Lines::default());
            let mut status = None;
            while let Some(m) = ch.wait().await {
                match m {
                    ChannelMsg::Data { data } => out.feed(&data, say),
                    ChannelMsg::ExtendedData { data, .. } => errs.feed(&data, say),
                    ChannelMsg::ExitStatus { exit_status } => status = Some(Ok(exit_status)),
                    ChannelMsg::ExitSignal { signal_name, .. } => status = Some(Err(signal_name)),
                    _ => {}
                }
            }
            out.finish(say);
            errs.finish(say);
            match status {
                Some(Ok(0)) => Ok(()),
                Some(Ok(n)) => Err(format!("Process exited with status {n}")),
                Some(Err(s)) => Err(format!("Process exited from signal {s:?}")),
                None => Err("wait: remote command exited without exit status or exit signal".into()),
            }
        };
        self.rt.block_on(guard(work)).and_then(|r| r).map_err(fail)
    }

    // ---- scp ----

    pub fn upload(&mut self, dst: &str, src: &mut dyn Read, size: u64) -> Res<()> {
        let path = if self.windows || cfg!(windows) { dst.replace('\\', "/") } else { dst.into() };
        let t = path.trim_end_matches('/');
        let (dir, name) = match t.rsplit_once('/') {
            _ if t.is_empty() => ("/", "/"),
            // Without its slash a trailing directory is the file's own name.
            Some(_) if t.len() < path.len() => (t, t.rsplit('/').next().unwrap_or(t)),
            Some(("", n)) => ("/", n),
            Some(p) => p,
            None => (".", t),
        };
        let name = name.to_string();
        self.scp(&["scp", "-vt", dir], async |s| s.file(&name, src, size).await)
    }

    pub fn upload_script(&mut self, dst: &str, text: &[u8]) -> Res<()> {
        let mut body = Vec::with_capacity(text.len() + SHEBANG.len());
        if !self.windows && !text.starts_with(b"#!") {
            body.extend_from_slice(SHEBANG);
        }
        body.extend_from_slice(text);
        self.upload(dst, &mut &*body, body.len() as u64)?;
        if !self.windows {
            let said = std::cell::RefCell::new(String::new());
            self.run(&format!("chmod 0777 {dst}"), &|l| said.borrow_mut().push_str(l)).map_err(|e| format!("Error chmodding script file to 0777 in remote machine {e}: {}", said.borrow()))?;
        }
        Ok(())
    }

    /// Sends a directory, or only what is in it.
    pub fn upload_dir(&mut self, dst: &str, src: &Path, contents: bool) -> Res<()> {
        let name = src.canonicalize().ok().and_then(|p| p.file_name().map(|n| n.to_string_lossy().into_owned())).unwrap_or("/".into());
        self.scp(&["scp", "-rvt", dst], async |s| {
            if contents { s.entries(src).await } else { s.dir(&name, src).await }
        })
    }

    fn scp(&mut self, argv: &[&str], f: impl AsyncFnOnce(&mut Scp) -> Result<(), Option<String>>) -> Res<()> {
        let mut ch = self.channel()?;
        let cmd = argv.iter().map(|a| if self.windows { quote_windows(a) } else { quote_posix(a) }).collect::<Vec<_>>().join(" ");
        let work = async {
            ch.exec(true, cmd).await.map_err(|e| e.to_string())?;
            accepted(&mut ch).await.map_err(|()| "ssh: the server refused to run scp")?;
            let (mut rd, wr) = ch.split();
            let (tx, rx) = mpsc::unbounded_channel();
            // Reading apart from writing keeps a chatty server from
            // filling the channel while a file is still being sent.
            let status = tokio::spawn(async move {
                let mut status = None;
                while let Some(m) = rd.wait().await {
                    match m {
                        ChannelMsg::Data { data } => drop(tx.send(data)),
                        ChannelMsg::ExitStatus { exit_status } => status = Some(exit_status),
                        _ => {}
                    }
                }
                status
            });
            let out = Box::new(wr.make_writer());
            let mut s = Scp { out, rx, buf: bytes::Bytes::new() };
            match f(&mut s).await {
                // A server that hangs up early explains itself by its status.
                Ok(()) | Err(None) => {}
                Err(Some(e)) => return Err(e),
            }
            finish(wr).await;
            match status.await.map_err(|e| e.to_string())? {
                Some(0) => Ok(()),
                Some(127) => Err("SCP failed to start. This usually means that SCP is not\nproperly installed on the remote system.".into()),
                Some(n) => Err(format!("Process exited with status {n}")),
                None => Err("wait: remote command exited without exit status or exit signal".into()),
            }
        };
        self.rt.block_on(guard(work)).and_then(|r| r)
    }
}

async fn finish(wr: ChannelWriteHalf<Msg>) {
    let _ = wr.eof().await;
}

impl Drop for Ssh {
    fn drop(&mut self) {
        for s in [self.session.take(), self.jump.take()].into_iter().flatten() {
            let bye = s.disconnect(russh::Disconnect::ByApplication, "", "");
            let _ = self.rt.block_on(async { tokio::time::timeout(Duration::from_secs(2), bye).await });
        }
    }
}

/// Runs a future until it ends or the user interrupts.
async fn guard<T>(f: impl Future<Output = T>) -> Res<T> {
    let stop = async {
        while !STOP.load(Ordering::Relaxed) {
            tokio::time::sleep(Duration::from_millis(200)).await;
        }
    };
    tokio::select! {
        r = f => Ok(r),
        () = stop => Err(super::INTERRUPTED.into()),
    }
}

/// Waits for the server's answer to the last channel request.
async fn accepted(ch: &mut Channel<Msg>) -> Result<(), ()> {
    loop {
        match ch.wait().await {
            Some(ChannelMsg::Success) => return Ok(()),
            Some(ChannelMsg::Failure | ChannelMsg::Close) | None => return Err(()),
            Some(_) => {}
        }
    }
}

/// The sending side of the scp protocol. An error without text means the
/// server closed the stream.
struct Scp {
    out: Box<dyn AsyncWrite + Send + Unpin>,
    rx: mpsc::UnboundedReceiver<bytes::Bytes>,
    buf: bytes::Bytes,
}

type Sent = Result<(), Option<String>>;

impl Scp {
    async fn byte(&mut self) -> Result<u8, Option<String>> {
        while self.buf.is_empty() {
            self.buf = self.rx.recv().await.ok_or(None)?;
        }
        Ok(self.buf.split_to(1)[0])
    }

    async fn ack(&mut self) -> Sent {
        if self.byte().await? == 0 {
            return Ok(());
        }
        let mut msg = Vec::new();
        while let Ok(b) = self.byte().await {
            if b == b'\n' {
                break;
            }
            msg.push(b);
        }
        Err(Some(String::from_utf8_lossy(&msg).into_owned()))
    }

    async fn write(&mut self, b: &[u8]) -> Sent {
        self.out.write_all(b).await.map_err(|_| None)
    }

    async fn file(&mut self, name: &str, src: &mut dyn Read, size: u64) -> Sent {
        self.write(format!("C0644 {size} {name}\n").as_bytes()).await?;
        self.ack().await?;
        let (mut left, mut buf) = (size, vec![0u8; 32 * 1024]);
        while left > 0 {
            let want = left.min(buf.len() as u64) as usize;
            let n = src.read(&mut buf[..want]).map_err(|e| Some(format!("cannot read {name}: {e}")))?;
            if n == 0 {
                return Err(Some(format!("{name} became shorter while it was being sent")));
            }
            self.write(&buf[..n]).await?;
            left -= n as u64;
        }
        self.write(b"\0").await?;
        self.ack().await
    }

    async fn dir(&mut self, name: &str, path: &Path) -> Sent {
        self.write(format!("D0755 0 {name}\n").as_bytes()).await?;
        self.ack().await?;
        Box::pin(self.entries(path)).await?;
        self.write(b"E\n").await?;
        self.ack().await
    }

    async fn entries(&mut self, path: &Path) -> Sent {
        let io = |p: &Path, e: std::io::Error| Some(format!("cannot read {}: {e}", p.display()));
        let mut all: Vec<_> = std::fs::read_dir(path).and_then(|d| d.collect::<Result<_, _>>()).map_err(|e| io(path, e))?;
        all.sort_by_key(|e| e.file_name());
        for e in all {
            let (p, name) = (e.path(), e.file_name().to_string_lossy().into_owned());
            let info = std::fs::metadata(&p).map_err(|e| io(&p, e))?;
            if info.is_dir() {
                self.dir(&name, &p).await?;
            } else {
                let mut f = std::fs::File::open(&p).map_err(|e| io(&p, e))?;
                self.file(&name, &mut f, info.len()).await?;
            }
        }
        Ok(())
    }
}

fn quote_posix(a: &str) -> String {
    if !a.is_empty() && a.bytes().all(|b| b.is_ascii_alphanumeric() || b"-_./:,+@%".contains(&b)) {
        return a.into();
    }
    format!("'{}'", a.replace('\'', "'\\''"))
}

fn quote_windows(a: &str) -> String {
    if !a.is_empty() && !a.contains([' ', '\t', '\n', '"']) {
        return a.into();
    }
    let (mut out, mut slashes) = (String::from("\""), 0);
    for c in a.chars() {
        match c {
            '\\' => slashes += 1,
            '"' => {
                out.push_str(&"\\".repeat(slashes + 1));
                slashes = 0;
            }
            _ => slashes = 0,
        }
        out.push(c);
    }
    out + &"\\".repeat(slashes) + "\""
}

// ---- reaching the host ----

async fn dial(addr: &str) -> Res<Stream> {
    let s = tokio::time::timeout(DIAL, TcpStream::connect(addr)).await.map_err(|_| format!("dial tcp {addr}: i/o timeout"))?;
    let s = s.map_err(|e| {
        let why = e.to_string();
        let why = why.split(" (os error").next().unwrap_or(&why);
        if cfg!(windows) { format!("dial tcp {addr}: connectex: {why}") } else { format!("dial tcp {addr}: connect: {}", why.to_lowercase()) }
    })?;
    let _ = s.set_nodelay(true);
    Ok(Box::new(s))
}

impl Proxy {
    async fn dial(&self, to: &str) -> Res<Stream> {
        let wrap = |e: String| format!("Error connecting to proxy: {e}");
        let mut s = dial(&self.addr).await.map_err(wrap)?;
        let talk = async {
            match &*self.scheme {
                "http" | "https" => self.http(&mut s, to).await,
                "socks5" | "socks5h" => self.socks(&mut s, to).await,
                o => Err(format!("proxy: unknown scheme: {o}")),
            }
        };
        tokio::time::timeout(DIAL, talk).await.unwrap_or_else(|_| Err("i/o timeout".into())).map_err(wrap)?;
        Ok(s)
    }

    async fn http(&self, s: &mut Stream, to: &str) -> Res<()> {
        use base64::Engine;
        let mut r = format!("CONNECT {to} HTTP/1.1\r\nHost: {to}\r\n");
        if !self.user.is_empty() {
            let login = base64::engine::general_purpose::STANDARD.encode(format!("{}:{}", self.user, self.password));
            r += &format!("Proxy-Authorization: Basic {login}\r\n");
        }
        s.write_all(format!("{r}\r\n").as_bytes()).await.map_err(|e| e.to_string())?;
        // Byte by byte: what follows the headers belongs to the SSH stream.
        let mut head = Vec::new();
        while !head.ends_with(b"\r\n\r\n") {
            if head.len() > 64 * 1024 {
                return Err("the proxy's answer is too long".into());
            }
            head.push(s.read_u8().await.map_err(|e| e.to_string())?);
        }
        let head = String::from_utf8_lossy(&head);
        match head.split_whitespace().nth(1) {
            Some("200") => Ok(()),
            code => Err(format!("Connection Error: StatusCode: {}", code.unwrap_or("0"))),
        }
    }

    async fn socks(&self, s: &mut Stream, to: &str) -> Res<()> {
        let io = |e: std::io::Error| e.to_string();
        let (host, port) = to.rsplit_once(':').ok_or("missing port in address")?;
        let port: u16 = port.parse().map_err(|_| "invalid port in address")?;
        let short = |t: &str| u8::try_from(t.len()).map_err(|_| "proxy: a name is too long for SOCKS5".to_string());
        s.write_all(if self.user.is_empty() { &[5, 1, 0] } else { &[5, 2, 0, 2] }).await.map_err(io)?;
        let mut r = [0u8; 2];
        s.read_exact(&mut r).await.map_err(io)?;
        match r {
            [5, 0] => {}
            [5, 2] if !self.user.is_empty() => {
                let mut b = vec![1, short(&self.user)?];
                b.extend(self.user.bytes());
                b.push(short(&self.password)?);
                b.extend(self.password.bytes());
                s.write_all(&b).await.map_err(io)?;
                s.read_exact(&mut r).await.map_err(io)?;
                if r[1] != 0 {
                    return Err("proxy: the SOCKS5 login was rejected".into());
                }
            }
            _ => return Err("proxy: no acceptable SOCKS5 authentication method".into()),
        }
        let mut b = vec![5, 1, 0];
        match host.trim_matches(['[', ']']).parse::<std::net::IpAddr>() {
            Ok(std::net::IpAddr::V4(a)) => {
                b.push(1);
                b.extend(a.octets());
            }
            Ok(std::net::IpAddr::V6(a)) => {
                b.push(4);
                b.extend(a.octets());
            }
            Err(_) => {
                b.extend([3, short(host)?]);
                b.extend(host.bytes());
            }
        }
        b.extend(port.to_be_bytes());
        s.write_all(&b).await.map_err(io)?;
        let mut h = [0u8; 4];
        s.read_exact(&mut h).await.map_err(io)?;
        if h[1] != 0 {
            return Err(format!("proxy: the SOCKS5 server cannot connect (code {})", h[1]));
        }
        let n = match h[3] {
            1 => 4,
            4 => 16,
            3 => s.read_u8().await.map_err(io)? as usize,
            _ => return Err("proxy: malformed SOCKS5 answer".into()),
        };
        s.read_exact(&mut vec![0u8; n + 2]).await.map_err(io)?;
        Ok(())
    }
}

// ---- agent ----

#[cfg(unix)]
async fn agent_stream() -> Res<Stream> {
    let p = std::env::var_os("SSH_AUTH_SOCK").filter(|p| !p.is_empty()).ok_or("SSH Agent requested but SSH_AUTH_SOCK not-specified")?;
    let s = tokio::net::UnixStream::connect(p).await.map_err(|e| format!("Error connecting to SSH_AUTH_SOCK: {e}"))?;
    Ok(Box::new(s))
}

#[cfg(windows)]
async fn agent_stream() -> Res<Stream> {
    use tokio::net::windows::named_pipe::ClientOptions;
    let named = std::env::var("SSH_AUTH_SOCK").ok().filter(|p| p.starts_with(r"\\.\pipe\"));
    if let Ok(p) = ClientOptions::new().open(named.as_deref().unwrap_or(r"\\.\pipe\openssh-ssh-agent")) {
        return Ok(Box::new(p));
    }
    match pageant::PageantStream::new().await {
        Ok(p) => Ok(Box::new(p)),
        Err(_) => Err("SSH agent requested but could not detect Pageant or Windows native SSH agent".into()),
    }
}

/// Moves the wanted identity to the front, since servers only allow a few
/// attempts.
fn prefer(ids: &mut [AgentIdentity], want: &str) {
    if want.is_empty() {
        return;
    }
    let read = |p: String| std::fs::read_to_string(p).ok();
    let file = read(want.into()).into_iter().chain(read(format!("{want}.pub"))).find_map(|t| {
        let private = russh::keys::decode_secret_key(&t, None).map(|k| k.public_key().clone());
        private.ok().or_else(|| PublicKey::from_openssh(&t).ok())
    });
    ids.sort_by_key(|i| {
        let (key, comment) = match i {
            AgentIdentity::PublicKey { key, comment } => (key.key_data(), comment),
            AgentIdentity::Certificate { certificate, comment } => (certificate.public_key(), comment),
        };
        if file.as_ref().is_some_and(|f| f.key_data() == key) || comment == want {
            0
        } else if comment.ends_with(want) {
            1
        } else {
            2
        }
    });
}

// ---- events from the server ----

struct Client {
    key: Option<PublicKey>,
    host: String,
    forward: bool,
}

impl Client {
    fn trusts(&self, k: &PublicKeyOrCertificate) -> bool {
        let Some(want) = &self.key else { return true };
        match k {
            PublicKeyOrCertificate::PublicKey { key, .. } => key.key_data() == want.key_data(),
            PublicKeyOrCertificate::Certificate(c) => {
                let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).map_or(0, |d| d.as_secs());
                let named = c.valid_principals().is_empty() || c.valid_principals().iter().any(|p| *p == self.host);
                c.cert_type().is_host() && named && c.validate_at(now, [&want.fingerprint(ssh_key::HashAlg::Sha256)]).is_ok()
            }
        }
    }
}

impl client::Handler for Client {
    type Error = russh::Error;

    async fn check_server_key(&mut self, k: &PublicKeyOrCertificate) -> Result<bool, russh::Error> {
        Ok(self.trusts(k))
    }

    async fn server_channel_open_agent_forward(&mut self, ch: Channel<Msg>, reply: client::ChannelOpenHandle, _: &mut client::Session) -> Result<(), russh::Error> {
        // Only a server we asked to forward may reach the user's agent.
        if self.forward {
            if let Ok(mut agent) = agent_stream().await {
                reply.accept().await;
                tokio::spawn(async move {
                    let _ = tokio::io::copy_bidirectional(&mut ch.into_stream(), &mut agent).await;
                });
            }
        }
        Ok(())
    }
}
