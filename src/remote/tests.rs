//! Exercises the provisioners against an SSH server living in this process.

use super::*;
use russh::keys::ssh_key::LineEnding;
use russh::keys::{Algorithm, PrivateKey};
use russh::server::{self, Auth, Msg, Session};
use russh::{Channel, ChannelId, Pty};
use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, Mutex};

#[derive(Default)]
struct World {
    /// What was uploaded where; directories end in a slash.
    files: BTreeMap<String, Vec<u8>>,
    log: Vec<String>,
}

/// The receiving side of one `scp -t`.
struct Sink {
    dir: Vec<String>,
    buf: Vec<u8>,
    /// The file being received and how many bytes it still needs.
    file: Option<(String, usize)>,
}

#[derive(Clone)]
struct Host {
    world: Arc<Mutex<World>>,
    key: String,
    sinks: Arc<Mutex<HashMap<ChannelId, Sink>>>,
}

impl Host {
    /// Feeds received bytes to the protocol, returning what to answer.
    fn receive(&self, k: &mut Sink, data: &[u8]) -> Vec<u8> {
        k.buf.extend_from_slice(data);
        let mut w = self.world.lock().unwrap();
        let mut out = Vec::new();
        loop {
            if let Some((path, need)) = &k.file {
                // The contents are followed by a zero byte.
                if k.buf.len() <= *need {
                    return out;
                }
                let mut body: Vec<u8> = k.buf.drain(..=*need).collect();
                assert_eq!(body.pop(), Some(0));
                w.files.insert(path.clone(), body);
                k.file = None;
            } else {
                let Some(i) = k.buf.iter().position(|b| *b == b'\n') else { return out };
                let line = String::from_utf8(k.buf.drain(..=i).collect()).unwrap();
                let line = line.trim_end();
                let name = line.splitn(3, ' ').nth(2).unwrap_or("").to_string();
                match line.as_bytes()[0] {
                    b'C' if name == "refused" => {
                        out.extend_from_slice(b"\x01scp: refused: Permission denied\n");
                        continue;
                    }
                    b'C' => {
                        let size = line.split(' ').nth(1).unwrap().parse().unwrap();
                        k.file = Some((format!("{}/{name}", k.dir.join("/")), size));
                    }
                    b'D' => {
                        k.dir.push(name);
                        w.files.insert(format!("{}/", k.dir.join("/")), Vec::new());
                    }
                    _ => drop(k.dir.pop()),
                }
            }
            out.push(0);
        }
    }
}

impl server::Handler for Host {
    type Error = russh::Error;

    async fn auth_password(&mut self, user: &str, password: &str) -> Result<Auth, russh::Error> {
        Ok(if (user, password) == ("root", "hunter2") { Auth::Accept } else { Auth::reject() })
    }

    async fn auth_publickey(&mut self, _: &str, key: server::VerifiedPublicKey<'_>) -> Result<Auth, russh::Error> {
        Ok(if key.public_key.to_openssh().is_ok_and(|k| k.starts_with(&self.key)) { Auth::Accept } else { Auth::reject() })
    }

    async fn channel_open_session(&mut self, _: Channel<Msg>, reply: server::ChannelOpenHandle, _: &mut Session) -> Result<(), russh::Error> {
        reply.accept().await;
        Ok(())
    }

    async fn channel_open_direct_tcpip(&mut self, ch: Channel<Msg>, host: &str, port: u32, _: &str, _: u32, reply: server::ChannelOpenHandle, _: &mut Session) -> Result<(), russh::Error> {
        self.world.lock().unwrap().log.push("jump".into());
        let mut to = tokio::net::TcpStream::connect((host, port as u16)).await?;
        reply.accept().await;
        tokio::spawn(async move { tokio::io::copy_bidirectional(&mut ch.into_stream(), &mut to).await });
        Ok(())
    }

    async fn pty_request(&mut self, ch: ChannelId, _: &str, _: u32, _: u32, _: u32, _: u32, _: &[(Pty, u32)], s: &mut Session) -> Result<(), russh::Error> {
        s.channel_success(ch)
    }

    async fn exec_request(&mut self, ch: ChannelId, cmd: &[u8], s: &mut Session) -> Result<(), russh::Error> {
        let cmd = String::from_utf8_lossy(cmd).trim().replacen("'scp'", "scp", 1);
        s.channel_success(ch)?;
        self.world.lock().unwrap().log.push(cmd.clone());
        if let Some(dir) = cmd.strip_prefix("scp -vt ").or(cmd.strip_prefix("scp -rvt ")) {
            self.sinks.lock().unwrap().insert(ch, Sink { dir: vec![dir.into()], buf: Vec::new(), file: None });
            return s.data(ch, vec![0u8]);
        }
        let mut code = 0;
        if !cmd.starts_with("chmod ") {
            // "Running" a script prints its echo lines.
            let body = self.world.lock().unwrap().files.get(&cmd).cloned().unwrap_or_default();
            for l in String::from_utf8_lossy(&body).lines() {
                if let Some(t) = l.strip_prefix("echo ") {
                    s.data(ch, format!("{t}\r\n").into_bytes())?;
                } else if let Some(n) = l.strip_prefix("exit ") {
                    code = n.parse().unwrap();
                }
            }
        }
        s.exit_status_request(ch, code)?;
        s.eof(ch)?;
        s.close(ch)
    }

    async fn data(&mut self, ch: ChannelId, data: &[u8], s: &mut Session) -> Result<(), russh::Error> {
        let Some(mut k) = self.sinks.lock().unwrap().remove(&ch) else { return Ok(()) };
        let out = self.receive(&mut k, data);
        self.sinks.lock().unwrap().insert(ch, k);
        if out.is_empty() { Ok(()) } else { s.data(ch, out) }
    }

    async fn channel_eof(&mut self, ch: ChannelId, s: &mut Session) -> Result<(), russh::Error> {
        if self.sinks.lock().unwrap().remove(&ch).is_some() {
            s.exit_status_request(ch, 0)?;
            s.close(ch)?;
        }
        Ok(())
    }
}

struct Server {
    world: Arc<Mutex<World>>,
    port: u16,
    client_key: String,
    host_key: String,
}

fn serve(port: u16) -> Server {
    let key = || PrivateKey::random(&mut russh::keys::key::safe_rng(), Algorithm::Ed25519).unwrap();
    let (host, user) = (key(), key());
    let public = |k: &PrivateKey| k.public_key().to_openssh().unwrap();
    let (host_key, allowed) = (public(&host), public(&user));
    let world = Arc::new(Mutex::new(World::default()));
    let (w, (tx, rx)) = (world.clone(), std::sync::mpsc::channel());
    std::thread::spawn(move || {
        let rt = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
        rt.block_on(async {
            let mut conf = server::Config::default();
            conf.keys = vec![host];
            conf.auth_rejection_time = Duration::ZERO;
            let conf = Arc::new(conf);
            let l = tokio::net::TcpListener::bind(("127.0.0.1", port)).await.unwrap();
            tx.send(l.local_addr().unwrap().port()).unwrap();
            loop {
                let (s, _) = l.accept().await.unwrap();
                let h = Host { world: w.clone(), key: allowed.clone(), sinks: Default::default() };
                let conf = conf.clone();
                tokio::spawn(async move {
                    if let Ok(s) = server::run_stream(conf, s, h).await {
                        let _ = s.await;
                    }
                });
            }
        });
    });
    Server { world, port: rx.recv().unwrap(), client_key: user.to_openssh(LineEnding::LF).unwrap().to_string(), host_key }
}

fn obj(e: &[(&str, &str)]) -> Value {
    Value::object(e.iter().map(|(k, v)| (Str::from(*k), Value::str(*v))).collect())
}

fn go(ty: &str, cfg: &Value, conn: &[(&str, &str)]) -> (Res<()>, Vec<String>) {
    let said = std::cell::RefCell::new(Vec::new());
    let mut c = vec![("host", "127.0.0.1"), ("timeout", "2s")];
    c.extend(conn);
    let r = run(ty, cfg, Some(&obj(&c)), &|l| said.borrow_mut().push(l.to_string()));
    (r, said.into_inner())
}

fn inline(l: &[&str]) -> Value {
    Value::object([(Str::from("inline"), Value::list(Type::Str, l.iter().map(Value::str).collect()))].into())
}

#[test]
fn runs_a_script_and_blanks_it() {
    let s = serve(0);
    let port = s.port.to_string();
    let (r, said) = go("remote-exec", &inline(&["echo one", "echo two"]), &[("port", &port), ("private_key", &s.client_key), ("host_key", &s.host_key), ("agent", "false")]);
    assert_eq!(r, Ok(()));
    assert_eq!(said[..2], ["Connecting to remote host via SSH...", "  Host: 127.0.0.1"]);
    assert_eq!(said[said.len() - 3..], ["Connected!", "one", "two"]);
    let w = s.world.lock().unwrap();
    let (path, body) = w.files.first_key_value().unwrap();
    assert!(path.starts_with("/tmp/terraform_") && path.ends_with(".sh") && body.is_empty(), "{path}");
    assert_eq!(w.log[..3], ["scp -vt /tmp".to_string(), format!("chmod 0777 {path}"), path.clone()]);
}

#[test]
fn a_failing_script_fails_the_provisioner() {
    let s = serve(0);
    let port = s.port.to_string();
    let (r, _) = go("remote-exec", &inline(&["exit 3"]), &[("port", &port), ("password", "hunter2")]);
    let e = r.unwrap_err();
    assert!(e.starts_with("error executing \"/tmp/terraform_") && e.ends_with("\": Process exited with status 3"), "{e}");
}

#[test]
fn refuses_wrong_credentials_and_hosts() {
    let s = serve(0);
    let port = s.port.to_string();
    let run = |c: &[(&str, &str)]| go("remote-exec", &inline(&["echo x"]), &[&[("port", &*port)], c].concat()).0.unwrap_err();
    let e = run(&[("password", "wrong")]);
    assert!(e.starts_with("timeout - last error: SSH authentication failed (root@127.0.0.1:") && e.contains("attempted methods [none password"), "{e}");
    let other = serve(0).host_key;
    let e = run(&[("password", "hunter2"), ("host_key", &other)]);
    assert!(e.contains("knownhosts: key mismatch"), "{e}");
    assert!(s.world.lock().unwrap().log.is_empty());
    assert_eq!(run(&[("private_key", "nonsense")]), "Failed to read ssh private key: no key found");
}

#[test]
fn copies_files_and_directories_through_a_bastion() {
    let (s, b) = (serve(0), serve(0));
    let (port, jump) = (s.port.to_string(), b.port.to_string());
    let conn = [("port", &*port), ("password", "hunter2"), ("bastion_host", "127.0.0.1"), ("bastion_port", &*jump)];
    let dir = std::env::temp_dir().join(format!("tf-remote-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("sub")).unwrap();
    // Larger than the channel's window, so that flow control matters.
    let big: Vec<u8> = (0..5_000_000u32).map(|i| (i % 251) as u8).collect();
    std::fs::write(dir.join("big"), &big).unwrap();
    std::fs::write(dir.join("sub/empty"), b"").unwrap();
    let src = dir.to_string_lossy().replace('\\', "/");
    assert_eq!(go("file", &obj(&[("source", &src), ("destination", "/whole")]), &conn).0, Ok(()));
    assert_eq!(go("file", &obj(&[("source", &format!("{src}/")), ("destination", "/inner dir")]), &conn).0, Ok(()));
    assert_eq!(go("file", &obj(&[("content", "héllo"), ("destination", "/etc/motd")]), &conn).0, Ok(()));
    let e = go("file", &obj(&[("content", "x"), ("destination", "/root/refused")]), &conn).0;
    assert_eq!(e, Err("Upload failed: scp: refused: Permission denied".into()));
    std::fs::remove_dir_all(&dir).unwrap();
    let name = dir.file_name().unwrap().to_string_lossy().into_owned();
    let w = s.world.lock().unwrap();
    assert!(w.files[&format!("/whole/{name}/big")] == big);
    assert!(w.files.contains_key(&format!("/whole/{name}/sub/empty")));
    assert!(w.files.contains_key("'/inner dir'/sub/empty") && w.files.contains_key("'/inner dir'/big"));
    assert_eq!(w.files["/etc/motd"], "héllo".as_bytes());
    assert_eq!(b.world.lock().unwrap().log, ["jump"; 4]);
}

/// Serves other programs for a while, to compare them by hand:
/// `SSH_PORT=2222 cargo test stand_in -- --ignored`
#[test]
#[ignore]
fn stand_in() {
    let s = serve(std::env::var("SSH_PORT").unwrap().parse().unwrap());
    std::thread::sleep(Duration::from_secs(std::env::var("SSH_SECONDS").ok().and_then(|s| s.parse().ok()).unwrap_or(40)));
    println!("{:#?}", s.world.lock().unwrap().log);
}
