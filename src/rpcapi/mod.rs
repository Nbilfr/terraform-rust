//! `terraform rpcapi`: the server half of HashiCorp's go-plugin, offering
//! Terraform's services to whatever wraps it.

pub mod bundle;
mod services;
mod stacks;

use crate::wire::Msg;
use base64::Engine;
use bytes::Bytes;
use std::sync::Arc;
use tokio::io::{AsyncRead, AsyncWrite};

const COOKIE: (&str, &str) = ("TERRAFORM_RPCAPI_COOKIE", "fba0991c9bcd453982f0d88e2da95940");

/// A call that failed, with its gRPC status code.
pub struct Status {
    pub code: u8,
    pub message: String,
}

impl Status {
    pub fn unknown(m: impl Into<String>) -> Status {
        Status { code: 2, message: m.into() }
    }

    pub fn invalid(m: impl Into<String>) -> Status {
        Status { code: 3, message: m.into() }
    }

    pub fn precondition(m: impl Into<String>) -> Status {
        Status { code: 9, message: m.into() }
    }

    pub fn internal(m: impl Into<String>) -> Status {
        Status { code: 13, message: m.into() }
    }

    fn unimplemented(m: impl Into<String>) -> Status {
        Status { code: 12, message: m.into() }
    }
}

/// Passes one response message on; false once the caller has gone away.
pub type Send<'a> = dyn FnMut(Msg) -> bool + 'a;

pub fn run(args: &[String]) -> i32 {
    if args.iter().any(|a| matches!(&**a, "-h" | "-help" | "--help")) {
        println!("Usage: terraform [global options] rpcapi\n\n  Starts a gRPC server for programmatic access to Terraform Core from\n  wrapping automation.\n\n  This interface is currently intended only for HCP Terraform and is\n  subject to breaking changes even in patch releases. Do not use this.");
        return 0;
    }
    if !args.is_empty() {
        eprintln!("This command does not accept any arguments.");
        return 1;
    }
    if std::env::var(COOKIE.0).as_deref() != Ok(COOKIE.1) {
        eprint!("\nThis subcommand is for use by HCP Terraform and is not intended for direct use.\nIts behavior is not subject to Terraform compatibility promises. To interact\nwith Terraform using the CLI workflow, refer to the main set of subcommands by\nrunning the following command:\n    terraform help\n\n");
        return 1;
    }
    match serve() {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("Failed to start RPC server: {e}.");
            1
        }
    }
}

trait Stream: AsyncRead + AsyncWrite + Unpin + std::marker::Send {}
impl<T: AsyncRead + AsyncWrite + Unpin + std::marker::Send> Stream for T {}

fn pem_der(pem: &str) -> Result<Vec<u8>, String> {
    let body: String = pem.lines().filter(|l| !l.starts_with("-----")).map(str::trim).collect();
    base64::engine::general_purpose::STANDARD.decode(body).map_err(|e| format!("invalid client certificate: {e}"))
}

async fn listen() -> std::io::Result<tokio::net::TcpListener> {
    let port = |k: &str, d: u16| std::env::var(k).ok().and_then(|v| v.parse().ok()).unwrap_or(d);
    for p in port("PLUGIN_MIN_PORT", 10000)..=port("PLUGIN_MAX_PORT", 25000) {
        match tokio::net::TcpListener::bind(("127.0.0.1", p)).await {
            Ok(l) => return Ok(l),
            Err(e) if matches!(e.kind(), std::io::ErrorKind::AddrInUse | std::io::ErrorKind::PermissionDenied) => {}
            Err(e) => return Err(e),
        }
    }
    tokio::net::TcpListener::bind("127.0.0.1:0").await
}

/// Announces the address on stdout and answers until told to shut down.
fn serve() -> Result<(), String> {
    // With a client certificate both ends authenticate, as go-plugin expects.
    let (tls, cert) = match std::env::var("PLUGIN_CLIENT_CERT").ok().filter(|v| !v.is_empty()) {
        Some(pem) => {
            let id = crate::plugin::Identity::generate()?;
            let cert = base64::engine::general_purpose::STANDARD_NO_PAD.encode(id.der());
            (Some(tokio_rustls::TlsAcceptor::from(id.server_config(pem_der(&pem)?)?)), cert)
        }
        None => (None, String::new()),
    };
    let services = Arc::new(services::Services::default());
    crate::plugin::wait(async move {
        let listener = listen().await.map_err(|e| e.to_string())?;
        let address = listener.local_addr().map_err(|e| e.to_string())?;
        println!("1|1|tcp|{address}|grpc|{cert}");
        std::io::Write::flush(&mut std::io::stdout()).map_err(|e| e.to_string())?;
        accept(listener, tls, services, None).await
    })?
}

/// Offers services to a plugin that this process runs, each at an address of
/// its own.
pub fn offer(names: [&'static str; 3]) -> Result<[std::net::SocketAddr; 3], String> {
    let services = Arc::new(services::Services::active());
    crate::plugin::wait(async move {
        let mut out = [std::net::SocketAddr::from(([127, 0, 0, 1], 0)); 3];
        for (name, at) in names.into_iter().zip(&mut out) {
            let listener = listen().await.map_err(|e| e.to_string())?;
            *at = listener.local_addr().map_err(|e| e.to_string())?;
            tokio::spawn(accept(listener, None, services.clone(), Some(name)));
        }
        Ok(out)
    })?
}

/// Answers whoever connects, about one service or all of them.
async fn accept(listener: tokio::net::TcpListener, tls: Option<tokio_rustls::TlsAcceptor>, services: Arc<services::Services>, only: Option<&'static str>) -> Result<(), String> {
    loop {
        let (tcp, _) = listener.accept().await.map_err(|e| e.to_string())?;
        let _ = tcp.set_nodelay(true);
        let (tls, services) = (tls.clone(), services.clone());
        tokio::spawn(async move {
            let stream: Box<dyn Stream> = match tls {
                Some(t) => match t.accept(tcp).await {
                    Ok(s) => Box::new(s),
                    Err(_) => return,
                },
                None => Box::new(tcp),
            };
            let Ok(mut conn) = h2::server::handshake(stream).await else { return };
            while let Some(Ok((request, respond))) = conn.accept().await {
                tokio::spawn(answer(request, respond, services.clone(), only));
            }
        });
    }
}

/// The percent encoding of `grpc-message`.
fn escaped(s: &str) -> String {
    s.bytes().map(|b| if (b' '..=b'~').contains(&b) && b != b'%' { (b as char).to_string() } else { format!("%{b:02X}") }).collect()
}

fn framed(msg: &[u8]) -> Bytes {
    let mut out = Vec::with_capacity(msg.len() + 5);
    out.push(0);
    out.extend((msg.len() as u32).to_be_bytes());
    out.extend_from_slice(msg);
    out.into()
}

async fn answer(request: http::Request<h2::RecvStream>, mut respond: h2::server::SendResponse<Bytes>, services: Arc<services::Services>, only: Option<&str>) {
    let path = request.uri().path().trim_start_matches('/').to_string();
    let (service, method) = path.split_once('/').unwrap_or((&path, ""));
    let (service, method) = (service.to_string(), method.to_string());
    let Ok(head) = http::Response::builder().header("content-type", "application/grpc").body(()) else { return };
    // These two streams stay open for as long as the plugin lives.
    if matches!((&*service, &*method), ("plugin.GRPCStdio", "StreamStdio") | ("plugin.GRPCBroker", "StartStream")) {
        let Ok(send) = respond.send_response(head, false) else { return };
        std::future::pending::<()>().await;
        drop(send);
        return;
    }
    let served = only.is_none_or(|o| o == service);
    let mut body = request.into_body();
    let mut data = Vec::new();
    while let Some(Ok(chunk)) = body.data().await {
        let _ = body.flow_control().release_capacity(chunk.len());
        data.extend_from_slice(&chunk);
        if data.len() > 256 << 20 {
            return;
        }
    }
    // Calls that stream their request are handed every frame.
    let msg = if matches!(&*method, "OpenState" | "OpenPlan") { data } else { data.get(5..).unwrap_or(&[]).to_vec() };
    let shutdown = served && service == "plugin.GRPCController" && method == "Shutdown";
    let (tx, mut rx) = tokio::sync::mpsc::unbounded_channel::<Result<Vec<u8>, Option<Status>>>();
    std::thread::spawn(move || {
        let out = tx.clone();
        let mut send = move |m: Msg| out.send(Ok(m.0)).is_ok();
        let end = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| match served {
            true => services.call(&service, &method, &msg, &mut send),
            false => Err(Status::unimplemented(format!("unknown service {service}"))),
        }));
        let end = end.unwrap_or_else(|_| Err(Status::internal("the request handler stopped unexpectedly")));
        let _ = tx.send(Err(end.err()));
    });
    let Ok(mut send) = respond.send_response(head, false) else { return };
    let mut status = None;
    while let Some(m) = rx.recv().await {
        match m {
            Ok(m) => {
                if send.send_data(framed(&m), false).is_err() {
                    return;
                }
            }
            Err(end) => {
                status = end;
                break;
            }
        }
    }
    let mut trailers = http::HeaderMap::new();
    let code = status.as_ref().map_or(0, |s| s.code);
    trailers.insert("grpc-status", http::HeaderValue::from(u16::from(code)));
    if let Some(v) = status.and_then(|s| http::HeaderValue::from_str(&escaped(&s.message)).ok()) {
        trailers.insert("grpc-message", v);
    }
    let _ = send.send_trailers(trailers);
    if shutdown {
        tokio::time::sleep(std::time::Duration::from_millis(100)).await;
        std::process::exit(0);
    }
}

#[cfg(test)]
mod client;
