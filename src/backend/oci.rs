//! The `oci` backend for Oracle Cloud object storage.

use super::web::{self, b64, escape, headers, sha256, unb64, Client, Options, Reply};
use super::{env, home, obj, same_lock, Conf, LockInfo, Remote, Res};
use crate::json::Json;
use ring::signature::RsaKeyPair;
use rsa::pkcs8::EncodePublicKey;
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

/// The key requests are signed with, and the name the service knows it by.
#[derive(Clone)]
struct Signer {
    id: String,
    key: Arc<RsaKeyPair>,
    /// When the session behind it ends, in Unix seconds.
    ends: Option<i64>,
}

enum Source {
    Fixed(Signer),
    Instance { region: String, dir: Option<std::path::PathBuf> },
    Resource,
    Workload,
}

pub struct Oci {
    client: Client,
    source: Source,
    signer: Mutex<Option<Signer>>,
    base: String,
    key: String,
    prefix: String,
    kms: Option<String>,
    customer: Option<(String, String, String)>,
}

fn realm(region: &str) -> &'static str {
    match region {
        "us-langley-1" | "us-luke-1" | "us-gov-ashburn-1" | "us-gov-chicago-1" | "us-gov-phoenix-1" => "oraclegovcloud.com",
        "uk-gov-london-1" | "uk-gov-cardiff-1" => "oraclegovcloud.uk",
        "ap-chiyoda-1" | "ap-ibaraki-1" => "oraclecloud8.com",
        "me-dcc-muscat-1" => "oraclecloud9.com",
        "ap-dcc-canberra-1" => "oraclecloud10.com",
        "eu-dcc-milan-1" | "eu-dcc-milan-2" | "eu-dcc-dublin-1" | "eu-dcc-dublin-2" | "eu-dcc-rating-1" | "eu-dcc-rating-2" => "oraclecloud14.com",
        "ap-dcc-gazipur-1" => "oraclecloud15.com",
        "eu-madrid-2" | "eu-frankfurt-2" => "oraclecloud.eu",
        "eu-jovanovac-1" => "oraclecloud20.com",
        "me-dcc-doha-1" => "oraclecloud21.com",
        "us-somerset-1" | "us-thames-1" => "oraclecloud23.com",
        "eu-dcc-zurich-1" | "eu-crissier-1" => "oraclecloud24.com",
        "me-abudhabi-3" | "me-alain-1" => "oraclecloud26.com",
        "me-abudhabi-2" | "me-abudhabi-4" => "oraclecloud29.com",
        "ap-seoul-2" | "ap-suwon-1" => "oraclecloud35.com",
        _ => "oraclecloud.com",
    }
}

/// Signs a request in the style of the "HTTP signatures" draft.
fn sign(s: &Signer, method: &str, url: &str, body: Option<&[u8]>, now: i64) -> Res<web::Headers> {
    let (base, path) = web::split_url(url);
    let date = web::http_date(now);
    let mut parts = vec![("date", date.clone()), ("(request-target)", format!("{} {}", method.to_lowercase(), if path.is_empty() { "/" } else { path })), ("host", web::host_of(base).to_string())];
    if let Some(b) = body {
        parts.push(("content-length", b.len().to_string()));
        parts.push(("content-type", "application/json".into()));
        parts.push(("x-content-sha256", b64(sha256(b))));
    }
    let text = parts.iter().map(|(k, v)| format!("{k}: {v}")).collect::<Vec<_>>().join("\n");
    let names = parts.iter().map(|p| p.0).collect::<Vec<_>>().join(" ");
    let sig = b64(web::rs256(&s.key, text.as_bytes())?);
    let mut h = headers(&[("Date", &date), ("Authorization", &format!("Signature version=\"1\",headers=\"{names}\",keyId=\"{}\",algorithm=\"rsa-sha256\",signature=\"{sig}\"", s.id))]);
    if body.is_some() {
        h.extend(headers(&[("Content-Type", "application/json"), ("X-Content-Sha256", &parts[5].1)]));
    }
    Ok(h)
}

/// When a session token ends, read from its claims.
fn token_end(t: &str) -> Option<i64> {
    let p = t.split('.').nth(1)?;
    let p = p.replace('-', "+").replace('_', "/");
    let d = unb64(&format!("{p}{}", "=".repeat((4 - p.len() % 4) % 4))).ok()?;
    Json::parse(std::str::from_utf8(&d).ok()?).ok()?.get("exp")?.as_i64()
}

fn session(t: &str, key: RsaKeyPair) -> Signer {
    let t = t.trim().trim_start_matches("ST$");
    Signer { id: format!("ST${t}"), key: Arc::new(key), ends: token_end(t) }
}

/// A fresh key pair, whose public half the service ties to a session.
fn fresh_key() -> Res<(RsaKeyPair, String)> {
    let k = rsa::RsaPrivateKey::new(&mut rsa::rand_core::OsRng, 2048).map_err(|e| e.to_string())?;
    let public = k.to_public_key().to_public_key_pem(rsa::pkcs8::LineEnding::LF).map_err(|e| e.to_string())?;
    Ok((super::web::ring_key(&k)?, public))
}

fn value_or_file(name: &str) -> Res<String> {
    let v = env(name).ok_or_else(|| format!("can not create resource principal, environment variable: {name}, not present"))?;
    if std::path::Path::new(&v).is_absolute() { std::fs::read_to_string(&v).map_err(|e| format!("{v}: {e}")) } else { Ok(v) }
}

impl Oci {
    pub fn new(c: &Conf) -> Res<Oci> {
        c.only(&["bucket", "key", "namespace", "region", "tenancy_ocid", "user_ocid", "fingerprint", "private_key", "private_key_path", "private_key_password", "auth", "config_file_profile", "workspace_key_prefix", "kms_key_id", "sse_customer_key", "sse_customer_key_sha256", "sse_customer_algorithm"])?;
        let get = |k: &str| c.str(k).or_else(|| env(k)).or_else(|| env(&format!("OCI_{k}"))).or_else(|| env(&format!("OCI_{}", k.to_uppercase()))).or_else(|| env(&format!("TF_VAR_{k}")));
        let (bucket, namespace) = (c.need("bucket", &["OCI_bucket"])?, c.need("namespace", &["OCI_namespace"])?);
        let kms = get("kms_key_id");
        let customer = match (get("sse_customer_key"), get("sse_customer_key_sha256")) {
            (Some(k), Some(h)) => Some((k, h, get("sse_customer_algorithm").unwrap_or("AES256".into()))),
            (Some(_), None) => return Err("sse_customer_key and its SHA both required.".into()),
            _ => None,
        };
        if kms.is_some() && customer.is_some() {
            return Err("Only one of kms_key_id, sse_customer_key can be set.".into());
        }
        if get("private_key").is_some() && c.str("private_key_path").is_some() {
            return Err("Only one of private_key, private_key_path can be set.".into());
        }
        let auth = get("auth").unwrap_or("APIKey".into()).to_ascii_lowercase();
        // The CLI's configuration fills in what the backend block leaves out.
        let name = get("config_file_profile");
        let text = std::fs::read_to_string(home().join(".oci/config")).unwrap_or_default();
        let mut file = BTreeMap::<String, String>::new();
        let (mut section, mut seen) = (String::new(), false);
        for l in text.lines().map(str::trim).filter(|l| !l.starts_with('#')) {
            if let Some(n) = l.strip_prefix('[').and_then(|l| l.strip_suffix(']')) {
                section = n.into();
                seen |= Some(n) == name.as_deref();
            } else if let (Some((k, v)), true) = (l.split_once('='), section == name.as_deref().unwrap_or("DEFAULT")) {
                file.insert(k.trim().into(), v.trim().into());
            }
        }
        if let (Some(n), false) = (&name, seen) {
            return Err(format!("configuration file did not contain profile: {n}"));
        }
        let or = |k: &str, f: &str| get(k).or_else(|| file.get(f).cloned());
        let region = or("region", "region").or(env("OCI_RESOURCE_PRINCIPAL_REGION")).ok_or("can not get region from Terraform backend configuration")?;
        let pass = or("private_key_password", "pass_phrase");
        let key = || -> Res<RsaKeyPair> {
            let t = match (get("private_key"), or("private_key_path", "key_file")) {
                (Some(k), _) => k.replace("\\n", "\n"),
                (_, Some(p)) => std::fs::read_to_string(super::expand(&p)).map_err(|e| format!("can not read private key from: '{p}', Error: {e}"))?,
                _ => return Err("can not get private_key or private_key_path from Terraform configuration".into()),
            };
            web::rsa_key_with(&t, pass.as_deref())
        };
        let source = match &*auth {
            "apikey" => {
                let need = |k: &str, f: &str| or(k, f).ok_or_else(|| format!("can not get {k} from Terraform backend configuration"));
                Source::Fixed(Signer { id: format!("{}/{}/{}", need("tenancy_ocid", "tenancy")?, need("user_ocid", "user")?, need("fingerprint", "fingerprint")?), key: Arc::new(key()?), ends: None })
            }
            "securitytoken" => {
                let n = name.ok_or("The attribute \"config_file_profile\" is required by the backend for SecurityToken authentication.")?;
                let f = file.get("security_token_file").ok_or_else(|| format!("profile {n} has no security_token_file"))?;
                let t = std::fs::read_to_string(super::expand(f)).map_err(|e| format!("{f}: {e}"))?;
                let k = file.get("key_file").ok_or_else(|| format!("profile {n} has no key_file"))?;
                let k = std::fs::read_to_string(super::expand(k)).map_err(|e| format!("{k}: {e}"))?;
                let s = session(&t, web::rsa_key_with(&k, pass.as_deref())?);
                if s.ends.is_some_and(|e| e <= crate::funcs::now()) {
                    return Err(format!("the security token of profile {n} has expired; run \"oci session refresh --profile {n}\""));
                }
                Source::Fixed(s)
            }
            "instanceprincipal" => Source::Instance { region: region.clone(), dir: None },
            "instanceprincipalwithcerts" => Source::Instance { region: region.clone(), dir: Some(get("test_certificates_location").map_or(".".into(), Into::into)) },
            "resourceprincipal" => Source::Resource,
            "okeworkloadidentity" => Source::Workload,
            _ => return Err("auth must be one of 'APIKey' or 'InstancePrincipal' or 'InstancePrincipalWithCerts' or 'SecurityToken' or 'ResourcePrincipal' or 'OKEWorkloadIdentity'".into()),
        };
        let host = env("CLIENT_HOST_OVERRIDES").and_then(|o| o.split(';').find_map(|p| p.strip_prefix("oci_object_storage.ObjectStorageClient=").map(String::from)));
        let host = host.unwrap_or_else(|| format!("https://objectstorage.{region}.{}", realm(&region)));
        let host = if host.contains("://") { host } else { format!("https://{host}") };
        let ca = get("custom_cert_location").map(|p| std::fs::read_to_string(&p).map_err(|e| format!("{p}: {e}"))).transpose()?;
        Ok(Oci {
            client: Client::new(Options { ca, ..Options::default() })?,
            source,
            signer: Mutex::new(None),
            base: format!("{}/n/{}/b/{}", host.trim_end_matches('/'), escape(&namespace, false), escape(&bucket, false)),
            key: get("key").unwrap_or("terraform.tfstate".into()),
            prefix: get("workspace_key_prefix").unwrap_or("tf-state-env".into()),
            kms, customer,
        })
    }

    fn signer(&self) -> Res<Signer> {
        let mut held = crate::core::lock(&self.signer);
        if let Some(s) = held.as_ref().filter(|s| s.ends.is_none_or(|e| e > crate::funcs::now() + 120)) {
            return Ok(s.clone());
        }
        let s = match &self.source {
            Source::Fixed(s) => s.clone(),
            Source::Instance { region, dir } => self.federate(region, dir.as_deref())?,
            Source::Resource => {
                if env("OCI_RESOURCE_PRINCIPAL_VERSION").as_deref() != Some("2.2") {
                    return Err("resource principals need the environment of version 2.2: OCI_RESOURCE_PRINCIPAL_VERSION, _RPST, _PRIVATE_PEM and _REGION".into());
                }
                let pass = env("OCI_RESOURCE_PRINCIPAL_PRIVATE_PEM_PASSPHRASE").map(|_| value_or_file("OCI_RESOURCE_PRINCIPAL_PRIVATE_PEM_PASSPHRASE")).transpose()?;
                session(&value_or_file("OCI_RESOURCE_PRINCIPAL_RPST")?, web::rsa_key_with(&value_or_file("OCI_RESOURCE_PRINCIPAL_PRIVATE_PEM")?, pass.as_deref().map(str::trim))?)
            }
            Source::Workload => {
                let host = env("KUBERNETES_SERVICE_HOST").ok_or("OKE workload identity needs to run in a cluster: KUBERNETES_SERVICE_HOST is not set")?;
                let dir = "/var/run/secrets/kubernetes.io/serviceaccount";
                let ca = env("OCI_KUBERNETES_SERVICE_ACCOUNT_CERT_PATH").unwrap_or(format!("{dir}/ca.crt"));
                let read = |p: &str| std::fs::read_to_string(p).map_err(|e| format!("{p}: {e}"));
                let (key, public) = fresh_key()?;
                let h = headers(&[("Authorization", &format!("Bearer {}", read(&format!("{dir}/token"))?.trim())), ("Content-Type", "application/json")]);
                let r = Client::new(Options { ca: Some(read(&ca)?), ..Options::default() })?.send("POST", &format!("https://{host}:12250/resourcePrincipalSessionTokens"), &h, Some(obj(vec![("podKey", Json::str(public))]).compact().as_bytes()))?;
                let t = r.check("getting a workload identity token failed; the cluster must be an enhanced one")?.text();
                let j = String::from_utf8(unb64(t.trim().trim_matches('"'))?).map_err(|e| e.to_string()).and_then(|t| Json::parse(&t))?;
                session(j.get("token").and_then(Json::as_str).ok_or("no workload identity token was returned")?, key)
            }
        };
        *held = Some(s.clone());
        Ok(s)
    }

    /// Trades an instance's certificate for a session.
    fn federate(&self, region: &str, dir: Option<&std::path::Path>) -> Res<Signer> {
        let read = |url: &str, file: &str| -> Res<String> {
            match dir {
                Some(d) => std::fs::read_to_string(d.join(file)).map_err(|e| format!("can not read {}: {e}", d.join(file).display())),
                None => Ok(Client::quick().send("GET", &format!("http://169.254.169.254/opc/v2/identity/{url}"), &headers(&[("Authorization", "Bearer Oracle")]), None)?.check("reading the instance's identity failed")?.text()),
            }
        };
        let (cert, key, mid) = (read("cert.pem", "ip_cert.pem")?, read("key.pem", "ip_key.pem")?, read("intermediate.pem", "intermediate.pem")?);
        let der = web::pem(&cert, "CERTIFICATE").into_iter().next().ok_or("the instance has no certificate")?;
        // The tenancy is part of the certificate's subject.
        let mark = b"opc-tenant:";
        let at = der.windows(mark.len()).position(|w| w == mark).ok_or("the instance's certificate names no tenancy")? + mark.len();
        let tenancy: String = der[at..].iter().take_while(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_')).map(|b| *b as char).collect();
        let print = web::sha1(&der).iter().map(|b| format!("{b:02x}")).collect::<Vec<_>>().join(":");
        let pass = dir.and_then(|d| std::fs::read_to_string(d.join("leaf_passphrase")).ok());
        let leaf = Signer { id: format!("{tenancy}/fed-x509/{print}"), key: Arc::new(web::rsa_key_with(&key, pass.as_deref().map(str::trim))?), ends: None };
        let (fresh, public) = fresh_key()?;
        let bare = |t: &str| t.lines().filter(|l| !l.starts_with("-----")).map(str::trim).collect::<String>();
        let body = obj(vec![("certificate", Json::str(bare(&cert))), ("publicKey", Json::str(bare(&public))), ("intermediateCertificates", Json::Arr(vec![Json::str(bare(&mid))]))]).compact();
        let url = format!("https://auth.{region}.{}/v1/x509", realm(region));
        let r = self.client.send_signed("POST", &url, Some(body.as_bytes()), &|| sign(&leaf, "POST", &url, Some(body.as_bytes()), crate::funcs::now()))?;
        let j = r.check("getting an instance principal token failed")?.json()?;
        Ok(session(j.get("token").and_then(Json::as_str).ok_or("no instance principal token was returned")?, fresh))
    }

    fn call(&self, method: &str, rest: &str, more: &[(&str, &str)], body: Option<&[u8]>) -> Res<Reply> {
        let s = self.signer()?;
        let url = format!("{}/{rest}", self.base);
        self.client.send_signed(method, &url, body, &|| {
            let mut h = sign(&s, method, &url, body, crate::funcs::now())?;
            h.extend(headers(more));
            Ok(h)
        })
    }

    fn path(&self, ws: &str) -> String {
        if ws == "default" { self.key.clone() } else { super::cos::join(&[&self.prefix, ws, &self.key]) }
    }

    fn customer(&self) -> Vec<(&str, &str)> {
        self.customer.iter().flat_map(|(k, h, a)| [("opc-sse-customer-key", &**k), ("opc-sse-customer-key-sha256", &**h), ("opc-sse-customer-algorithm", &**a)]).collect()
    }

    fn holder(&self, file: &str) -> Res<Option<(String, String)>> {
        let r = self.call("GET", &format!("o/{}", escape(file, false)), &[], None)?;
        if r.status == 404 {
            return Ok(None);
        }
        let r = r.check("failed to get existing lock file")?;
        Ok(Some((r.text(), r.header("etag").unwrap_or("").into())))
    }
}

impl Remote for Oci {
    fn get(&self, ws: &str) -> Res<Option<Vec<u8>>> {
        let r = self.call("GET", &format!("o/{}", escape(&self.path(ws), false)), &self.customer(), None)?;
        match r.status {
            404 if r.text().contains("BucketNotFound") => Err(r.explain("reading the state")),
            404 => Ok(None),
            _ => Ok(Some(r.check("failed to access the state object")?.body).filter(|b| !b.is_empty())),
        }
    }

    fn put(&self, ws: &str, data: &[u8], _: Option<&str>) -> Res<()> {
        let sum = b64(web::md5(data));
        let mut h = vec![("Content-MD5", &*sum)];
        match &self.kms {
            Some(k) => h.push(("opc-sse-kms-key-id", k)),
            None => h.extend(self.customer()),
        }
        self.call("PUT", &format!("o/{}", escape(&self.path(ws), false)), &h, Some(data))?.check("failed to upload object").map(drop)
    }

    fn lock(&self, ws: &str, info: &LockInfo) -> Res<Option<String>> {
        let f = format!("{}.tflock", self.path(ws));
        let r = self.call("PUT", &format!("o/{}", escape(&f, false)), &[("If-None-Match", "*")], Some(info.text(&self.path(ws)).as_bytes()))?;
        if r.ok() {
            return Ok(Some(info.id.clone()));
        }
        let held = if matches!(r.status, 409 | 412) { self.holder(&f)? } else { return Err(r.explain("creating the lock file failed")) };
        // A retried request can run into the lock its first attempt made.
        if held.as_ref().is_some_and(|(h, _)| same_lock(h, &info.id).is_ok()) {
            return Ok(Some(info.id.clone()));
        }
        Err(super::locked("the lock file already exists", held.as_ref().map(|h| &*h.0), None))
    }

    fn unlock(&self, ws: &str, id: &str) -> Res<()> {
        let f = format!("{}.tflock", self.path(ws));
        let (held, etag) = self.holder(&f)?.ok_or("the state is not locked")?;
        same_lock(&held, id)?;
        self.call("DELETE", &format!("o/{}", escape(&f, false)), &[("If-Match", &etag)], None)?.check("deleting the lock file failed").map(drop)
    }

    fn list(&self) -> Res<Option<Vec<String>>> {
        let prefix = format!("{}/", self.prefix);
        let (mut out, mut start) = (Vec::new(), String::new());
        loop {
            let j = self.call("GET", &format!("o?limit=1000&prefix={}{start}", escape(&prefix, false)), &[], None)?.check("listing workspaces failed")?.json()?;
            for o in j.get("objects").map_or(&[][..], Json::as_arr) {
                let ws = o.get("name").and_then(Json::as_str).and_then(|n| n.strip_prefix(&*prefix)?.strip_suffix(&*self.key)?.strip_suffix('/'));
                out.extend(ws.filter(|w| !w.contains('/')).map(String::from));
            }
            match j.get("nextStartWith").and_then(Json::as_str) {
                Some(n) => start = format!("&start={}", escape(n, false)),
                None => return Ok(Some(out)),
            }
        }
    }

    fn delete(&self, ws: &str) -> Res<()> {
        let p = self.path(ws);
        let (mut all, mut page) = (Vec::new(), String::new());
        loop {
            let r = self.call("GET", &format!("objectversions?prefix={}{page}", escape(&p, false)), &[], None)?.check("listing versions of the state failed")?;
            all.extend(r.json()?.get("items").map_or(Vec::new(), |i| i.as_arr().iter().filter(|o| o.get("name").and_then(Json::as_str) == Some(&*p)).filter_map(|o| o.get("versionId")?.as_str().map(String::from)).collect()));
            match r.header("opc-next-page") {
                Some(n) => page = format!("&page={}", escape(n, false)),
                None => break,
            }
        }
        for v in all {
            self.call("DELETE", &format!("o/{}?versionId={}", escape(&p, false), escape(&v, false)), &[], None)?.check("deleting the state failed")?;
        }
        Ok(())
    }
}
