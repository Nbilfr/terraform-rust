//! HTTP plumbing and the signing primitives the remote backends share.

use super::Res;
use base64::engine::general_purpose::{STANDARD, URL_SAFE_NO_PAD};
use base64::Engine;
use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::pki_types::{CertificateDer, ServerName, UnixTime};
use rustls::{DigitallySignedStruct, SignatureScheme};
use std::io::Read;
use std::sync::Arc;
use std::time::Duration;

/// States larger than this are refused rather than read into memory.
const LIMIT: u64 = 1 << 30;

#[derive(Default)]
pub struct Options {
    /// Extra certificate authorities, as PEM text.
    pub ca: Option<String>,
    /// Client certificate chain and key, as PEM text.
    pub identity: Option<(String, String)>,
    pub proxy: Option<String>,
    pub timeout: Option<Duration>,
    pub retries: Option<u32>,
    /// Accept any server certificate.
    pub insecure: bool,
}

/// Verifies that the server holds its certificate's key, but not whose it is.
#[derive(Debug)]
struct Trusting(rustls::crypto::CryptoProvider);

impl ServerCertVerifier for Trusting {
    fn verify_server_cert(&self, _: &CertificateDer<'_>, _: &[CertificateDer<'_>], _: &ServerName<'_>, _: &[u8], _: UnixTime) -> Result<ServerCertVerified, rustls::Error> {
        Ok(ServerCertVerified::assertion())
    }

    fn verify_tls12_signature(&self, m: &[u8], c: &CertificateDer<'_>, d: &DigitallySignedStruct) -> Result<HandshakeSignatureValid, rustls::Error> {
        rustls::crypto::verify_tls12_signature(m, c, d, &self.0.signature_verification_algorithms)
    }

    fn verify_tls13_signature(&self, m: &[u8], c: &CertificateDer<'_>, d: &DigitallySignedStruct) -> Result<HandshakeSignatureValid, rustls::Error> {
        rustls::crypto::verify_tls13_signature(m, c, d, &self.0.signature_verification_algorithms)
    }

    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        self.0.signature_verification_algorithms.supported_schemes()
    }
}

#[derive(Clone)]
pub struct Client {
    agent: ureq::Agent,
    retries: u32,
}

pub struct Reply {
    pub status: u16,
    pub body: Vec<u8>,
    headers: Vec<(String, String)>,
}

impl Reply {
    pub fn header(&self, name: &str) -> Option<&str> {
        self.headers.iter().find(|(n, _)| n.eq_ignore_ascii_case(name)).map(|(_, v)| &**v)
    }

    pub fn headers(&self) -> &[(String, String)] {
        &self.headers
    }

    pub fn text(&self) -> String {
        String::from_utf8_lossy(&self.body).into_owned()
    }

    pub fn json(&self) -> Res<crate::json::Json> {
        crate::json::Json::parse(&self.text())
    }

    pub fn ok(&self) -> bool {
        (200..300).contains(&self.status)
    }

    /// The reply itself, or an error quoting what the server said.
    pub fn check(self, what: &str) -> Res<Reply> {
        if self.ok() { Ok(self) } else { Err(self.explain(what)) }
    }

    pub fn explain(&self, what: &str) -> String {
        let t = self.text();
        let short: String = t.trim().chars().take(600).collect();
        format!("{what}: unexpected status {}{}", self.status, if short.is_empty() { String::new() } else { format!(": {short}") })
    }
}

pub type Headers = Vec<(String, String)>;

pub fn headers(h: &[(&str, &str)]) -> Headers {
    h.iter().map(|(k, v)| (k.to_string(), v.to_string())).collect()
}

impl Client {
    pub fn new(o: Options) -> Res<Client> {
        let mut b = ureq::AgentBuilder::new().timeout_connect(Duration::from_secs(15)).timeout(o.timeout.unwrap_or(Duration::from_secs(120))).redirects(5).try_proxy_from_env(true);
        if let Some(p) = &o.proxy {
            b = b.proxy(ureq::Proxy::new(p).map_err(|e| format!("invalid proxy {p}: {e}"))?);
        }
        if o.ca.is_some() || o.identity.is_some() || o.insecure {
            let mut roots = rustls::RootCertStore { roots: webpki_roots::TLS_SERVER_ROOTS.to_vec() };
            for c in o.ca.iter().flat_map(|t| pem(t, "CERTIFICATE")) {
                roots.add(c.into()).map_err(|e| format!("invalid CA certificate: {e}"))?;
            }
            let conf = rustls::ClientConfig::builder_with_provider(Arc::new(rustls::crypto::ring::default_provider())).with_safe_default_protocol_versions().map_err(|e| e.to_string())?.with_root_certificates(roots);
            let conf = match &o.identity {
                Some((cert, key)) => {
                    let chain = pem(cert, "CERTIFICATE").into_iter().map(Into::into).collect();
                    conf.with_client_auth_cert(chain, private_key(key)?).map_err(|e| format!("invalid client certificate: {e}"))?
                }
                None => conf.with_no_client_auth(),
            };
            let mut conf = conf;
            if o.insecure {
                conf.dangerous().set_certificate_verifier(Arc::new(Trusting(rustls::crypto::ring::default_provider())));
            }
            b = b.tls_config(Arc::new(conf));
        }
        Ok(Client { agent: b.build(), retries: o.retries.unwrap_or(4) })
    }

    pub fn plain() -> Client {
        Client { agent: ureq::AgentBuilder::new().timeout_connect(Duration::from_secs(15)).timeout(Duration::from_secs(120)).try_proxy_from_env(true).build(), retries: 4 }
    }

    /// For link-local services that either answer at once or do not exist.
    pub fn quick() -> Client {
        Client { agent: ureq::AgentBuilder::new().timeout_connect(Duration::from_secs(1)).timeout(Duration::from_secs(3)).build(), retries: 0 }
    }

    /// Sends one request, retrying while the service is merely unavailable.
    pub fn send(&self, method: &str, url: &str, h: &Headers, body: Option<&[u8]>) -> Res<Reply> {
        self.send_signed(method, url, body, &|| Ok(h.clone()))
    }

    /// Like `send`, with headers made anew for every attempt.
    pub fn send_signed(&self, method: &str, url: &str, body: Option<&[u8]>, sign: &dyn Fn() -> Res<Headers>) -> Res<Reply> {
        // A conditional write that did succeed must not be mistaken for a
        // conflict, so those are only repeated when never answered.
        let mut n = 0;
        loop {
            let r = self.once(method, url, &sign()?, body);
            let again = match &r {
                Ok(r) => matches!(r.status, 429 | 500 | 502 | 503 | 504),
                Err(_) => true,
            };
            if !again || n >= self.retries {
                return r;
            }
            std::thread::sleep(Duration::from_millis(250 << n.min(6)));
            n += 1;
        }
    }

    fn once(&self, method: &str, url: &str, h: &Headers, body: Option<&[u8]>) -> Res<Reply> {
        let mut r = self.agent.request(method, url);
        for (k, v) in h {
            r = r.set(k, v);
        }
        let resp = match body {
            Some(b) => r.send_bytes(b),
            None => r.call(),
        };
        let resp = match resp {
            Ok(r) | Err(ureq::Error::Status(_, r)) => r,
            Err(ureq::Error::Transport(e)) => return Err(e.to_string()),
        };
        let status = resp.status();
        let headers = resp.headers_names().into_iter().filter_map(|n| resp.header(&n).map(|v| (n.clone(), v.to_string()))).collect();
        let len: Option<u64> = resp.header("content-length").and_then(|v| v.parse().ok()).filter(|_| method != "HEAD");
        let mut out = Vec::new();
        resp.into_reader().take(LIMIT + 1).read_to_end(&mut out).map_err(|e| e.to_string())?;
        if out.len() as u64 > LIMIT {
            return Err("the response is too large".into());
        }
        if len.is_some_and(|l| (out.len() as u64) < l) {
            return Err("the response was cut short".into());
        }
        Ok(Reply { status, body: out, headers })
    }

    pub fn form(&self, url: &str, h: &Headers, fields: &[(&str, &str)]) -> Res<Reply> {
        let mut h = h.clone();
        h.push(("Content-Type".into(), "application/x-www-form-urlencoded".into()));
        self.send("POST", url, &h, Some(form(fields).as_bytes()))
    }
}

pub fn form(fields: &[(&str, &str)]) -> String {
    fields.iter().map(|(k, v)| format!("{}={}", escape(k, false), escape(v, false))).collect::<Vec<_>>().join("&")
}

/// Percent-encodes everything but unreserved characters.
pub fn escape(s: &str, keep_slash: bool) -> String {
    s.bytes().map(|b| match b {
        b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'_' | b'.' | b'~' => (b as char).to_string(),
        b'/' if keep_slash => "/".into(),
        b => format!("%{b:02X}"),
    }).collect()
}

pub fn unescape_url(s: &str) -> String {
    let b = s.as_bytes();
    let (mut out, mut i) = (Vec::new(), 0);
    while i < b.len() {
        match (b[i], s.get(i + 1..i + 3).and_then(|h| u8::from_str_radix(h, 16).ok())) {
            (b'%', Some(c)) => {
                out.push(c);
                i += 2;
            }
            (c, _) => out.push(c),
        }
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// `scheme://host[:port]` and the path of a URL.
pub fn split_url(u: &str) -> (&str, &str) {
    let from = u.find("://").map_or(0, |i| i + 3);
    let end = u[from..].find('/').map_or(u.len(), |i| from + i);
    (&u[..end], &u[end..])
}

pub fn host_of(u: &str) -> &str {
    let (base, _) = split_url(u);
    base.split_once("://").map_or(base, |b| b.1)
}

// ---- XML ----

/// Contents of every `<name>` element, in document order.
pub fn tags(xml: &str, name: &str) -> Vec<String> {
    let (open, close) = (format!("<{name}"), format!("</{name}>"));
    let (mut out, mut rest) = (Vec::new(), xml);
    while let Some(i) = rest.find(&open) {
        rest = &rest[i + open.len()..];
        if !rest.starts_with(['>', ' ', '/']) {
            continue;
        }
        let Some(g) = rest.find('>') else { break };
        if rest[..g].ends_with('/') {
            out.push(String::new());
            continue;
        }
        let Some(e) = rest.find(&close) else { break };
        if e <= g {
            continue;
        }
        out.push(unescape(&rest[g + 1..e]));
        rest = &rest[e + close.len()..];
    }
    out
}

pub fn tag(xml: &str, name: &str) -> Option<String> {
    tags(xml, name).into_iter().next()
}

fn unescape(s: &str) -> String {
    if s.contains('<') {
        // Still markup, to be searched further by the caller.
        return s.into();
    }
    s.replace("&lt;", "<").replace("&gt;", ">").replace("&quot;", "\"").replace("&#34;", "\"").replace("&apos;", "'").replace("&#39;", "'").replace("&amp;", "&")
}

// ---- Digests and signatures ----

pub fn b64(d: impl AsRef<[u8]>) -> String {
    STANDARD.encode(d)
}

pub fn unb64(s: &str) -> Res<Vec<u8>> {
    STANDARD.decode(s.trim()).map_err(|e| format!("invalid base64: {e}"))
}

pub fn hex(d: impl AsRef<[u8]>) -> String {
    d.as_ref().iter().map(|b| format!("{b:02x}")).collect()
}

pub fn sha256(d: &[u8]) -> Vec<u8> {
    ring::digest::digest(&ring::digest::SHA256, d).as_ref().to_vec()
}

pub fn sha1(d: &[u8]) -> Vec<u8> {
    ring::digest::digest(&ring::digest::SHA1_FOR_LEGACY_USE_ONLY, d).as_ref().to_vec()
}

/// HMAC over MD5, given its message in pieces.
pub fn hmac_md5(key: &[u8], msg: &[&[u8]]) -> [u8; 16] {
    use md5::{Digest, Md5};
    let mut k = [0u8; 64];
    if key.len() > k.len() { k[..16].copy_from_slice(&Md5::digest(key)) } else { k[..key.len()].copy_from_slice(key) }
    let mut inner = Md5::new_with_prefix(k.map(|b| b ^ 0x36));
    msg.iter().for_each(|m| inner.update(m));
    Md5::new_with_prefix(k.map(|b| b ^ 0x5c)).chain_update(inner.finalize()).finalize().into()
}

pub fn md5(d: &[u8]) -> Vec<u8> {
    use md5::Digest;
    md5::Md5::digest(d).to_vec()
}

pub fn hmac256(key: &[u8], msg: &[u8]) -> Vec<u8> {
    ring::hmac::sign(&ring::hmac::Key::new(ring::hmac::HMAC_SHA256, key), msg).as_ref().to_vec()
}

pub fn hmac1(key: &[u8], msg: &[u8]) -> Vec<u8> {
    ring::hmac::sign(&ring::hmac::Key::new(ring::hmac::HMAC_SHA1_FOR_LEGACY_USE_ONLY, key), msg).as_ref().to_vec()
}

/// Decoded sections of a PEM file whose label ends with `label`.
pub fn pem(text: &str, label: &str) -> Vec<Vec<u8>> {
    let (mut out, mut cur) = (Vec::new(), None::<String>);
    for l in text.lines().map(str::trim) {
        if let Some(n) = l.strip_prefix("-----BEGIN ").and_then(|l| l.strip_suffix("-----")) {
            cur = n.ends_with(label).then(String::new);
        } else if l.starts_with("-----END ") {
            out.extend(cur.take().and_then(|b| STANDARD.decode(b).ok()));
        } else if let Some(c) = &mut cur {
            // Header lines such as "Proc-Type" are not part of the data.
            if !l.contains(':') {
                c.push_str(l);
            }
        }
    }
    out
}

pub fn private_key(text: &str) -> Res<rustls::pki_types::PrivateKeyDer<'static>> {
    let der = pem(text, "PRIVATE KEY").into_iter().next().ok_or("no private key was found in the PEM data")?;
    rustls::pki_types::PrivateKeyDer::try_from(der).map_err(|e| format!("invalid private key: {e}"))
}

pub fn rsa_key(text: &str) -> Res<ring::signature::RsaKeyPair> {
    rsa_key_with(text, None)
}

/// Reads a private key in any of the PEM forms OpenSSL writes.
pub fn rsa_key_with(text: &str, pass: Option<&str>) -> Res<ring::signature::RsaKeyPair> {
    use rsa::pkcs1::DecodeRsaPrivateKey;
    use rsa::pkcs8::DecodePrivateKey;
    let bad = |e: &dyn std::fmt::Display| format!("invalid private key: {e}");
    let der = pem(text, "PRIVATE KEY").into_iter().next().ok_or("no private key was found in the PEM data")?;
    let need = || pass.filter(|p| !p.is_empty()).ok_or("the private key is encrypted, but no passphrase was given");
    let key = if text.contains("BEGIN ENCRYPTED PRIVATE KEY") {
        rsa::RsaPrivateKey::from_pkcs8_encrypted_der(&der, need()?).map_err(|e| bad(&e))?
    } else if let Some(info) = text.lines().find_map(|l| l.trim().strip_prefix("DEK-Info:")) {
        rsa::RsaPrivateKey::from_pkcs1_der(&legacy_decrypt(&der, info.trim(), need()?)?).map_err(|e| bad(&e))?
    } else if text.contains("BEGIN RSA PRIVATE KEY") {
        rsa::RsaPrivateKey::from_pkcs1_der(&der).map_err(|e| bad(&e))?
    } else {
        rsa::RsaPrivateKey::from_pkcs8_der(&der).map_err(|e| bad(&e))?
    };
    ring_key(&key)
}

pub fn ring_key(key: &rsa::RsaPrivateKey) -> Res<ring::signature::RsaKeyPair> {
    use rsa::pkcs1::EncodeRsaPrivateKey;
    let der = key.to_pkcs1_der().map_err(|e| e.to_string())?;
    ring::signature::RsaKeyPair::from_der(der.as_bytes()).map_err(|e| format!("invalid private key: {e}"))
}

/// OpenSSL's original way of encrypting PEM files.
fn legacy_decrypt(data: &[u8], info: &str, pass: &str) -> Res<Vec<u8>> {
    use cbc::cipher::{block_padding::Pkcs7, BlockDecryptMut, KeyIvInit};
    let (alg, iv) = info.split_once(',').ok_or("the private key has a malformed DEK-Info header")?;
    let iv = (0..iv.len() / 2).map(|i| iv.get(i * 2..i * 2 + 2).and_then(|b| u8::from_str_radix(b, 16).ok())).collect::<Option<Vec<u8>>>().filter(|v| v.len() == 16).ok_or("the private key has a malformed DEK-Info header")?;
    let mut key: Vec<u8> = Vec::new();
    while key.len() < 32 {
        let last = key.len().saturating_sub(16);
        let mut d = key[last..].to_vec();
        d.extend(pass.as_bytes());
        d.extend(&iv[..8]);
        key.extend(md5(&d));
    }
    let wrong = |_| "the private key cannot be decrypted; the passphrase may be wrong".to_string();
    let sized = |e: cbc::cipher::InvalidLength| e.to_string();
    match alg {
        "AES-128-CBC" => cbc::Decryptor::<aes::Aes128>::new_from_slices(&key[..16], &iv).map_err(sized)?.decrypt_padded_vec_mut::<Pkcs7>(data).map_err(wrong),
        "AES-192-CBC" => cbc::Decryptor::<aes::Aes192>::new_from_slices(&key[..24], &iv).map_err(sized)?.decrypt_padded_vec_mut::<Pkcs7>(data).map_err(wrong),
        "AES-256-CBC" => cbc::Decryptor::<aes::Aes256>::new_from_slices(&key[..32], &iv).map_err(sized)?.decrypt_padded_vec_mut::<Pkcs7>(data).map_err(wrong),
        a => Err(format!("private keys encrypted with {a} are not supported; convert it with \"openssl pkcs8 -topk8\"")),
    }
}

pub fn rs256(key: &ring::signature::RsaKeyPair, msg: &[u8]) -> Res<Vec<u8>> {
    let mut sig = vec![0; key.public().modulus_len()];
    key.sign(&ring::signature::RSA_PKCS1_SHA256, &ring::rand::SystemRandom::new(), msg, &mut sig).map_err(|_| "signing failed")?;
    Ok(sig)
}

/// A signed JSON web token.
pub fn jwt(key: &ring::signature::RsaKeyPair, header: &crate::json::Json, claims: &crate::json::Json) -> Res<String> {
    let body = format!("{}.{}", URL_SAFE_NO_PAD.encode(header.compact()), URL_SAFE_NO_PAD.encode(claims.compact()));
    Ok(format!("{body}.{}", URL_SAFE_NO_PAD.encode(rs256(key, body.as_bytes())?)))
}

/// `Tue, 01 Dec 2026 10:00:00 GMT`.
pub fn http_date(unix: i64) -> String {
    let t = crate::funcs::rfc3339(unix);
    let day = ["Thu", "Fri", "Sat", "Sun", "Mon", "Tue", "Wed"][unix.div_euclid(86400).rem_euclid(7) as usize];
    let mon = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"][t[5..7].parse::<usize>().map_or(0, |m| m - 1)];
    format!("{day}, {} {mon} {} {} GMT", &t[8..10], &t[..4], &t[11..19])
}

pub fn gzip(d: &[u8]) -> Res<Vec<u8>> {
    use std::io::Write;
    let mut z = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::default());
    z.write_all(d).and_then(|()| z.finish()).map_err(|e| e.to_string())
}

pub fn gunzip(d: &[u8]) -> Res<Vec<u8>> {
    let mut out = Vec::new();
    flate2::read::GzDecoder::new(d).take(LIMIT).read_to_end(&mut out).map_err(|e| format!("cannot decompress the state: {e}"))?;
    Ok(out)
}

/// Runs a credential helper and returns what it prints.
pub fn run(program: &str, args: &[&str], envs: &[(String, String)]) -> Res<String> {
    let o = std::process::Command::new(program).args(args).envs(envs.iter().map(|(k, v)| (k, v))).stdin(std::process::Stdio::null()).output().map_err(|e| format!("cannot run {program}: {e}"))?;
    if !o.status.success() {
        return Err(format!("{program} failed: {}", String::from_utf8_lossy(&o.stderr).trim()));
    }
    Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
}

/// Runs a command line through the system shell.
pub fn shell(line: &str) -> Res<String> {
    if cfg!(windows) { run("cmd", &["/C", line], &[]) } else { run("sh", &["-c", line], &[]) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_xml_elements() {
        let x = "<R><Contents><Key>a&amp;b</Key></Contents><Contents><Key>c</Key></Contents><KeyCount>2</KeyCount><Next/></R>";
        assert_eq!(tags(x, "Key"), ["a&b", "c"]);
        assert_eq!(tag(x, "KeyCount").as_deref(), Some("2"));
        assert_eq!(tag(x, "Next").as_deref(), Some(""));
        assert_eq!(tag(x, "Nope"), None);
    }

    #[test]
    fn dates_and_urls() {
        assert_eq!(http_date(784111777), "Sun, 06 Nov 1994 08:49:37 GMT");
        assert_eq!(split_url("https://a.b:1/c/d"), ("https://a.b:1", "/c/d"));
        assert_eq!(host_of("http://h:9/x"), "h:9");
        assert_eq!(escape("env:/a b", true), "env%3A/a%20b");
    }
}
