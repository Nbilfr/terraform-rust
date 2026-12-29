//! The `http` backend: a plain REST endpoint.

use super::web::{b64, headers, Client, Headers, Options};
use super::{path_or_contents, Conf, LockInfo, Remote, Res};
use std::time::Duration;

pub struct Http {
    attempts: u32,
    client: Client,
    address: String,
    lock: Option<String>,
    unlock: Option<String>,
    head: Headers,
    methods: [String; 3],
}

impl Http {
    pub fn new(c: &Conf) -> Res<Http> {
        c.only(&["address", "update_method", "lock_address", "lock_method", "unlock_address", "unlock_method", "username", "password", "skip_cert_verification", "retry_max", "retry_wait_min", "retry_wait_max", "client_ca_certificate_pem", "client_certificate_pem", "client_private_key_pem"])?;
        let get = |k: &str| c.env(k, &[&format!("TF_HTTP_{}", k.to_uppercase())]);
        if c.on("skip_cert_verification", &["TF_HTTP_SKIP_CERT_VERIFICATION"])? {
            return Err("skip_cert_verification is not supported: state often holds secrets, so certificates are always checked. Set client_ca_certificate_pem to trust a private certificate authority.".into());
        }
        let address = get("address").ok_or("The http backend requires the \"address\" argument.")?;
        for (n, a) in [("address", Some(&address)), ("lock_address", get("lock_address").as_ref()), ("unlock_address", get("unlock_address").as_ref())] {
            if a.is_some_and(|a| !a.starts_with("http://") && !a.starts_with("https://")) {
                return Err(format!("{n} must be HTTP or HTTPS"));
            }
        }
        let mut head = Vec::new();
        if let Some(u) = get("username") {
            head.push(("Authorization".into(), format!("Basic {}", b64(format!("{u}:{}", get("password").unwrap_or_default())))));
        }
        let read = |k: &str| get(k).map(|v| path_or_contents(&v)).transpose();
        let identity = match (read("client_certificate_pem")?, read("client_private_key_pem")?) {
            (Some(c), Some(k)) => Some((c, k)),
            (None, None) => None,
            _ => return Err("client_certificate_pem and client_private_key_pem must be set together".into()),
        };
        let retries = get("retry_max").map(|r| r.parse().map_err(|_| "retry_max must be a whole number")).transpose()?.unwrap_or(2);
        let m = |k: &str, d: &str| get(k).unwrap_or(d.into());
        Ok(Http {
            attempts: retries + 1,
            client: Client::new(Options { ca: read("client_ca_certificate_pem")?, identity, retries: Some(retries), timeout: Some(Duration::from_secs(60)), ..Options::default() })?,
            lock: get("lock_address"),
            unlock: get("unlock_address"),
            head,
            methods: [m("update_method", "POST"), m("lock_method", "LOCK"), m("unlock_method", "UNLOCK")],
            address,
        })
    }

    /// Sends a request; `what` names it the way upstream's messages do.
    fn send(&self, what: &str, method: &str, url: &str, body: Option<&[u8]>) -> Res<super::web::Reply> {
        let mut h = self.head.clone();
        if let Some(b) = body {
            h.extend(headers(&[("Content-Type", "application/json"), ("Content-MD5", &b64(super::web::md5(b)))]));
        }
        let gave_up = format!("Failed to {what}: {method} {url} giving up after {} attempt(s)", self.attempts);
        match self.client.send(method, url, &h, body) {
            // A service that stays unavailable is given up on like one that is not there.
            Ok(r) if matches!(r.status, 429 | 500 | 502 | 503 | 504) => Err(gave_up),
            Ok(r) => Ok(r),
            Err(e) => {
                let op = method.get(..1).unwrap_or_default().to_string() + &method.get(1..).unwrap_or_default().to_ascii_lowercase();
                Err(format!("{gave_up}: {op} \"{url}\": {}", unreachable(url, &e)))
            }
        }
    }
}

/// Why a server could not be reached, put the way Go's network errors are.
fn unreachable(url: &str, e: &str) -> String {
    let (scheme, rest) = url.split_once("://").unwrap_or(("http", url));
    let authority = rest.split(['/', '?', '#']).next().unwrap_or_default();
    let server = authority.rsplit_once('@').map_or(authority, |p| p.1);
    let (host, port) = match server.rsplit_once(':') {
        Some((h, p)) if p.bytes().all(|b| b.is_ascii_digit()) => (h, p),
        _ => (server, if scheme == "https" { "443" } else { "80" }),
    };
    if let Some((_, why)) = e.split_once("Connect error: ") {
        let why = why.split(" (os error").next().unwrap_or(why).trim_end_matches('.');
        let call = if cfg!(windows) { "connectex" } else { "connect" };
        let why = if cfg!(windows) { format!("{why}.") } else { why.to_lowercase() };
        return format!("dial tcp {host}:{port}: {call}: {why}");
    }
    if e.contains("Dns Failed") {
        return format!("dial tcp: lookup {host}: no such host");
    }
    e.into()
}

fn unexpected(status: u16) -> String {
    match status {
        401 => "HTTP remote state endpoint requires auth".into(),
        403 => "HTTP remote state endpoint invalid auth".into(),
        n => format!("Unexpected HTTP response code {n}"),
    }
}

impl Remote for Http {
    fn get(&self, _: &str) -> Res<Option<Vec<u8>>> {
        let r = self.send("get state", "GET", &self.address, None)?;
        match r.status {
            200 if !r.body.is_empty() => Ok(Some(r.body)),
            200 | 204 | 404 => Ok(None),
            n => Err(unexpected(n)),
        }
    }

    fn put(&self, _: &str, data: &[u8], lock: Option<&str>) -> Res<()> {
        let sep = if self.address.contains('?') { '&' } else { '?' };
        let id = lock.and_then(|l| crate::json::Json::parse(l).ok()).and_then(|j| j.get("ID").and_then(crate::json::Json::as_str).map(String::from));
        let url = id.map_or(self.address.clone(), |id| format!("{}{sep}ID={id}", self.address));
        match self.send("upload state", &self.methods[0], &url, Some(data))?.status {
            200 | 201 | 204 => Ok(()),
            n => Err(format!("HTTP error: {n}")),
        }
    }

    fn lock(&self, _: &str, info: &LockInfo) -> Res<Option<String>> {
        let Some(url) = &self.lock else { return Ok(None) };
        let text = info.text("");
        let r = self.send("lock", &self.methods[1], url, Some(text.as_bytes()))?;
        match r.status {
            200 => Ok(Some(text)),
            409 | 423 => Err(super::locked("HTTP remote state already locked", Some(&r.text()), None)),
            n => Err(unexpected(n)),
        }
    }

    fn unlock(&self, _: &str, token: &str) -> Res<()> {
        let Some(url) = &self.unlock else { return Ok(()) };
        // A bare ID comes from "force-unlock".
        let body = if token.starts_with('{') { token.to_string() } else { super::obj(vec![("ID", crate::json::Json::str(token))]).compact() };
        match self.send("unlock", &self.methods[2], url, Some(body.as_bytes()))?.status {
            200 => Ok(()),
            n => Err(format!("Unexpected HTTP response code {n}")),
        }
    }
}
