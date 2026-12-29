//! The `kubernetes` backend: states in secrets, locks in leases.

use super::web::{self, b64, escape, unb64, Client, Headers, Options, Reply};
use super::{env, expand, locked, obj, Conf, LockInfo, Remote, Res};
use crate::json::Json;
use std::collections::BTreeMap;

const CHUNK: usize = 1048576;
const LOCK_NOTE: &str = "app.terraform.io/lock-info";
const IN_CLUSTER: &str = "/var/run/secrets/kubernetes.io/serviceaccount";

pub struct Kubernetes {
    client: Client,
    host: String,
    head: Headers,
    namespace: String,
    suffix: String,
    labels: BTreeMap<String, String>,
}

/// How to reach a cluster and who to be there.
#[derive(Default)]
struct Access {
    host: Option<String>,
    ca: Option<String>,
    cert: Option<String>,
    key: Option<String>,
    token: Option<String>,
    basic: Option<(String, String)>,
    proxy: Option<String>,
    insecure: bool,
}

const SETTINGS: &[&str] = &[
    "secret_suffix", "labels", "namespace", "in_cluster_config", "load_config_file", "host", "username", "password", "insecure", "client_certificate", "client_key", "cluster_ca_certificate",
    "config_paths", "config_path", "config_context", "config_context_auth_info", "config_context_cluster", "token", "proxy_url", "exec",
];

fn in_cluster() -> Res<Access> {
    let (h, p) = env("KUBERNETES_SERVICE_HOST").zip(env("KUBERNETES_SERVICE_PORT")).ok_or("unable to load in-cluster configuration, KUBERNETES_SERVICE_HOST and KUBERNETES_SERVICE_PORT must be defined")?;
    let read = |n: &str| std::fs::read_to_string(format!("{IN_CLUSTER}/{n}")).map_err(|e| format!("{IN_CLUSTER}/{n}: {e}"));
    let h = if h.contains(':') { format!("[{h}]") } else { h };
    Ok(Access { host: Some(format!("https://{h}:{p}")), token: Some(read("token")?.trim().into()), ca: read("ca.crt").ok(), ..Access::default() })
}

/// Asks a credential plugin, such as `aws eks get-token`.
fn run_plugin(command: &str, args: &[String], envs: &[(String, String)], version: &str, out: &mut Access) -> Res<()> {
    let info = obj(vec![("apiVersion", Json::str(version)), ("kind", Json::str("ExecCredential")), ("spec", obj(vec![("interactive", Json::Bool(false))]))]).compact();
    let mut envs = envs.to_vec();
    envs.push(("KUBERNETES_EXEC_INFO".into(), info));
    let t = web::run(command, &args.iter().map(|a| &**a).collect::<Vec<_>>(), &envs)?;
    let j = Json::parse(&t).map_err(|e| format!("the output of {command} is not an ExecCredential: {e}"))?;
    let g = |k: &str| j.get("status").and_then(|s| s.get(k)).and_then(Json::as_str).map(String::from);
    (out.token, out.cert, out.key) = (g("token").or(out.token.take()), g("clientCertificateData"), g("clientKeyData"));
    Ok(())
}

/// Reads kubeconfig files; the first to define something wins.
fn kubeconfig(paths: &[String], c: &Conf) -> Res<Option<Access>> {
    let mut files = Vec::new();
    for p in paths {
        let p = expand(p);
        let t = match std::fs::read_to_string(&p) {
            Ok(t) => t,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => return Err(format!("{}: {e}", p.display())),
        };
        files.push((crate::textfn::yaml_decode(&t).map_err(|e| format!("Failed to initialize kubernetes configuration: {}: {e:?}", p.display()))?.to_plain_json(), p));
    }
    if files.is_empty() {
        return Ok(None);
    }
    let find = |list: &str, inner: &str, name: &str| {
        files.iter().find_map(|(j, p)| j.get(list)?.as_arr().iter().find(|e| e.get("name").and_then(Json::as_str) == Some(name))?.get(inner).map(|v| (v.clone(), p.clone())))
    };
    let current = c.env("config_context", &["KUBE_CTX"]).or_else(|| files.iter().find_map(|(j, _)| j.get("current-context")?.as_str().filter(|s| !s.is_empty()).map(String::from)));
    let ctx = match &current {
        Some(n) => Some(find("contexts", "context", n).ok_or_else(|| format!("Failed to initialize kubernetes configuration: context {n:?} does not exist"))?.0),
        None => None,
    };
    let part = |k: &str, over: Option<String>| over.or_else(|| ctx.as_ref()?.get(k)?.as_str().map(String::from));
    let mut a = Access::default();
    // Values are either inline or in a file named relative to the config.
    let data = |j: &Json, dir: &std::path::Path, inline: &str, file: &str| -> Res<Option<String>> {
        if let Some(d) = j.get(inline).and_then(Json::as_str).filter(|d| !d.is_empty()) {
            return String::from_utf8(unb64(d)?).map(Some).map_err(|_| format!("{inline} is not PEM text"));
        }
        let Some(f) = j.get(file).and_then(Json::as_str).filter(|f| !f.is_empty()) else { return Ok(None) };
        let f = dir.parent().unwrap_or(dir).join(f);
        std::fs::read_to_string(&f).map(Some).map_err(|e| format!("{}: {e}", f.display()))
    };
    if let Some(n) = part("cluster", c.env("config_context_cluster", &["KUBE_CTX_CLUSTER"])) {
        let (j, dir) = find("clusters", "cluster", &n).ok_or_else(|| format!("cluster {n:?} does not exist in the kubeconfig"))?;
        a.host = j.get("server").and_then(Json::as_str).map(String::from);
        a.ca = data(&j, &dir, "certificate-authority-data", "certificate-authority")?;
        a.proxy = j.get("proxy-url").and_then(Json::as_str).map(String::from);
        a.insecure = j.get("insecure-skip-tls-verify").and_then(Json::as_bool).unwrap_or(false);
    }
    if let Some(n) = part("user", c.env("config_context_auth_info", &["KUBE_CTX_AUTH_INFO"])) {
        let (j, dir) = find("users", "user", &n).ok_or_else(|| format!("user {n:?} does not exist in the kubeconfig"))?;
        let g = |k: &str| j.get(k).and_then(Json::as_str).filter(|s| !s.is_empty()).map(String::from);
        a.cert = data(&j, &dir, "client-certificate-data", "client-certificate")?;
        a.key = data(&j, &dir, "client-key-data", "client-key")?;
        a.token = g("tokenFile").map(|f| std::fs::read_to_string(&f).map(|t| t.trim().to_string()).map_err(|e| format!("{f}: {e}"))).transpose()?.or(g("token"));
        a.basic = g("username").zip(g("password"));
        if let (Some(x), false) = (j.get("exec"), c.has("exec")) {
            let args: Vec<String> = x.get("args").map_or(Vec::new(), |l| l.as_arr().iter().filter_map(|s| s.as_str().map(String::from)).collect());
            let envs: Vec<(String, String)> = x.get("env").map_or(Vec::new(), |l| l.as_arr().iter().filter_map(|e| Some((e.get("name")?.as_str()?.to_string(), e.get("value")?.as_str()?.to_string()))).collect());
            run_plugin(x.get("command").and_then(Json::as_str).ok_or("exec has no command")?, &args, &envs, x.get("apiVersion").and_then(Json::as_str).unwrap_or("client.authentication.k8s.io/v1"), &mut a)?;
        }
    }
    Ok(Some(a))
}

impl Kubernetes {
    pub fn new(c: &Conf) -> Res<Kubernetes> {
        c.only(SETTINGS)?;
        let suffix = c.need("secret_suffix", &[])?;
        if suffix.rsplit('-').next().is_some_and(|l| suffix.contains('-') && l.parse::<u64>().is_ok()) {
            return Err(format!("secret_suffix must not end with '-<number>', got {suffix:?}"));
        }
        let mut a = if c.on("in_cluster_config", &["KUBE_IN_CLUSTER_CONFIG"])? {
            in_cluster()?
        } else {
            let mut paths = c.env("config_path", &["KUBE_CONFIG_PATH"]).map_or_else(|| c.list("config_paths"), |p| vec![p]);
            if paths.is_empty() {
                paths = env("KUBE_CONFIG_PATHS").map_or(Vec::new(), |v| std::env::split_paths(&v).map(|p| p.to_string_lossy().into_owned()).collect());
            }
            let load = c.flag("load_config_file", &["KUBE_LOAD_CONFIG_FILE"])?.unwrap_or(true);
            match if load { kubeconfig(&paths, c)? } else { None } {
                Some(a) => a,
                None if paths.is_empty() && env("KUBERNETES_SERVICE_HOST").is_some() => in_cluster()?,
                None => Access::default(),
            }
        };
        if let Some(x) = c.sub("exec") {
            run_plugin(&x.need("command", &[])?, &x.list("args"), &x.map("env").into_iter().collect::<Vec<_>>(), &x.need("api_version", &[])?, &mut a)?;
        }
        a.host = c.env("host", &["KUBE_HOST"]).or(a.host);
        a.ca = c.env("cluster_ca_certificate", &["KUBE_CLUSTER_CA_CERT_DATA"]).or(a.ca);
        a.cert = c.env("client_certificate", &["KUBE_CLIENT_CERT_DATA"]).or(a.cert);
        a.key = c.env("client_key", &["KUBE_CLIENT_KEY_DATA"]).or(a.key);
        a.token = c.env("token", &["KUBE_TOKEN"]).or(a.token);
        a.basic = c.env("username", &["KUBE_USER"]).zip(c.env("password", &["KUBE_PASSWORD"])).or(a.basic);
        a.proxy = c.env("proxy_url", &["KUBE_PROXY_URL"]).or(a.proxy);
        if c.on("insecure", &["KUBE_INSECURE"])? || a.insecure {
            return Err("Skipping TLS verification is not supported: state often holds secrets, so certificates are always checked. Set cluster_ca_certificate to trust the cluster's certificate authority.".into());
        }
        let host = a.host.ok_or("no Kubernetes cluster is configured: set config_path or KUBE_CONFIG_PATH, or host")?;
        let host = if host.contains("://") { host } else { format!("https://{host}") };
        let mut head = Vec::new();
        if let Some(t) = a.token {
            head.push(("Authorization".into(), format!("Bearer {t}")));
        } else if let Some((u, p)) = a.basic {
            head.push(("Authorization".into(), format!("Basic {}", b64(format!("{u}:{p}")))));
        }
        Ok(Kubernetes {
            client: Client::new(Options { ca: a.ca, identity: a.cert.zip(a.key), proxy: a.proxy, ..Options::default() })?,
            host: host.trim_end_matches('/').into(),
            head,
            namespace: c.env("namespace", &["KUBE_NAMESPACE"]).unwrap_or("default".into()),
            suffix,
            labels: c.map("labels"),
        })
    }

    fn secret(&self, ws: &str, part: usize) -> Res<String> {
        let n = format!("tfstate-{ws}-{}{}", self.suffix, if part > 0 { format!("-part-{part}") } else { String::new() });
        let label = |l: &str| !l.is_empty() && !l.starts_with('-') && !l.ends_with('-') && l.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-');
        if n.len() > 253 || !n.split('.').all(label) {
            return Err(format!("the secret name {n} is invalid: it must consist of lower case alphanumeric characters, '-' or '.', and must start and end with an alphanumeric character.\nThe workspace name and key must adhere to Kubernetes naming conventions."));
        }
        Ok(n)
    }

    fn call(&self, method: &str, kind: &str, rest: &str, body: Option<&Json>) -> Res<Reply> {
        let api = if kind == "leases" { "apis/coordination.k8s.io/v1" } else { "api/v1" };
        let mut h = self.head.clone();
        h.push(("Content-Type".into(), "application/json".into()));
        self.client.send(method, &format!("{}/{api}/namespaces/{}/{kind}{rest}", self.host, escape(&self.namespace, false)), &h, body.map(Json::compact).as_ref().map(|b| b.as_bytes())).map_err(|e| format!("Kubernetes: {e}"))
    }

    fn read(&self, kind: &str, name: &str) -> Res<Option<Json>> {
        let r = self.call("GET", kind, &format!("/{name}"), None)?;
        if r.status == 404 { Ok(None) } else { r.check(&format!("reading {name}"))?.json().map(Some) }
    }

    fn labels(&self, ws: &str) -> BTreeMap<String, String> {
        let mut l: BTreeMap<String, String> = [("tfstate", "true"), ("tfstateSecretSuffix", &*self.suffix), ("tfstateWorkspace", ws), ("app.kubernetes.io/managed-by", "terraform")].into_iter().map(|(k, v)| (k.into(), v.into())).collect();
        l.extend(self.labels.clone());
        l
    }

    fn select(&self, labels: &str) -> Res<Vec<Json>> {
        let (mut out, mut next) = (Vec::new(), String::new());
        loop {
            let r = self.call("GET", "secrets", &format!("?limit=250&labelSelector={}{next}", escape(labels, false)), None)?.check("listing secrets")?.json()?;
            out.extend(r.get("items").map_or(&[][..], Json::as_arr).iter().cloned());
            match r.get("metadata").and_then(|m| m.get("continue")).and_then(Json::as_str).filter(|c| !c.is_empty()) {
                Some(c) => next = format!("&continue={}", escape(c, false)),
                None => return Ok(out),
            }
        }
    }

    /// The secrets holding a state, in order.
    fn parts(&self, ws: &str) -> Res<Vec<(usize, Json)>> {
        let sel = self.labels(ws).iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(",");
        let base = self.secret(ws, 0)?;
        let mut v: Vec<(usize, Json)> = self.select(&sel)?.into_iter().filter_map(|s| {
            let rest = s.get("metadata")?.get("name")?.as_str()?.strip_prefix(&*base)?.to_string();
            let i = if rest.is_empty() { 0 } else { rest.strip_prefix("-part-")?.parse().ok()? };
            Some((i, s))
        }).collect();
        v.sort_by_key(|p| p.0);
        Ok(v)
    }

    fn remove(&self, kind: &str, name: &str) -> Res<()> {
        let Some(j) = self.read(kind, name)? else { return Ok(()) };
        if j.get("metadata").and_then(|m| m.get("labels")).and_then(|l| l.get("tfstate")).and_then(Json::as_str) != Some("true") {
            return Err(format!("{name} does not have the \"tfstate\" label, so it was not deleted"));
        }
        let r = self.call("DELETE", kind, &format!("/{name}?propagationPolicy=Background"), None)?;
        if r.status == 404 { Ok(()) } else { r.check(&format!("deleting {name}")).map(drop) }
    }

    fn meta(&self, ws: &str, name: &str, note: (&str, &str)) -> Json {
        let l = Json::Obj(self.labels(ws).into_iter().map(|(k, v)| (k, Json::Str(v))).collect());
        obj(vec![("name", Json::str(name)), ("namespace", Json::str(&*self.namespace)), ("labels", l), ("annotations", obj(vec![(note.0, Json::str(note.1))]))])
    }

    /// Changes who holds a lease. Its version guards against a race.
    fn hold(&self, lease: &Json, name: &str, holder: Option<(&str, &str)>) -> Res<Reply> {
        let mut l = lease.clone();
        set(&mut l, &["spec", "holderIdentity"], holder.map(|h| Json::str(h.0)));
        set(&mut l, &["metadata", "annotations", LOCK_NOTE], holder.map(|h| Json::str(h.1)));
        self.call("PUT", "leases", &format!("/{name}"), Some(&l))
    }
}

/// Sets or removes a nested field, creating the objects on the way.
fn set(j: &mut Json, path: &[&str], v: Option<Json>) {
    if !matches!(j, Json::Obj(_)) {
        *j = Json::Obj(Vec::new());
    }
    let (Json::Obj(o), Some((k, rest))) = (j, path.split_first()) else { return };
    if rest.is_empty() {
        o.retain(|(n, _)| n != k);
        o.extend(v.map(|v| (k.to_string(), v)));
        return;
    }
    let i = o.iter().position(|(n, _)| n == k).unwrap_or_else(|| {
        o.push((k.to_string(), Json::Null));
        o.len() - 1
    });
    set(&mut o[i].1, rest, v);
}

fn holder(lease: &Json) -> (Option<&str>, Option<&str>) {
    let id = lease.get("spec").and_then(|s| s.get("holderIdentity")).and_then(Json::as_str).filter(|s| !s.is_empty());
    (id, lease.get("metadata").and_then(|m| m.get("annotations")).and_then(|a| a.get(LOCK_NOTE)).and_then(Json::as_str))
}

impl Remote for Kubernetes {
    fn get(&self, ws: &str) -> Res<Option<Vec<u8>>> {
        let mut raw = Vec::new();
        for (want, (i, s)) in self.parts(ws)?.iter().enumerate() {
            if *i != want {
                return Err(format!("part {want} of the state is missing from the cluster"));
            }
            let Some(d) = s.get("data").and_then(|d| d.get("tfstate")).and_then(Json::as_str) else { return Ok(None) };
            raw.extend(unb64(d)?);
        }
        if raw.is_empty() { Ok(None) } else { web::gunzip(&raw).map(Some) }
    }

    fn put(&self, ws: &str, data: &[u8], _: Option<&str>) -> Res<()> {
        let body = web::gzip(data)?;
        let old = self.parts(ws)?;
        let chunks: Vec<&[u8]> = body.chunks(CHUNK).collect();
        for (i, part) in chunks.iter().enumerate() {
            let name = self.secret(ws, i)?;
            let data = Json::str(b64(part));
            let r = match old.iter().find(|o| o.0 == i) {
                Some((_, s)) => {
                    let mut s = s.clone();
                    set(&mut s, &["data", "tfstate"], Some(data));
                    self.call("PUT", "secrets", &format!("/{name}"), Some(&s))?
                }
                None => {
                    let s = obj(vec![("apiVersion", Json::str("v1")), ("kind", Json::str("Secret")), ("metadata", self.meta(ws, &name, ("encoding", "gzip"))), ("data", obj(vec![("tfstate", data)]))]);
                    self.call("POST", "secrets", "", Some(&s))?
                }
            };
            r.check(&format!("writing secret {name}"))?;
        }
        old.iter().filter(|(i, _)| *i >= chunks.len()).try_for_each(|(i, _)| self.remove("secrets", &self.secret(ws, *i)?))
    }

    fn lock(&self, ws: &str, info: &LockInfo) -> Res<Option<String>> {
        let name = format!("lock-{}", self.secret(ws, 0)?);
        let text = info.text("");
        let taken = |l: &Json| locked("the state is already locked by another terraform client", holder(l).1, None);
        let r = match self.read("leases", &name)? {
            None => {
                let l = obj(vec![("apiVersion", Json::str("coordination.k8s.io/v1")), ("kind", Json::str("Lease")), ("metadata", self.meta(ws, &name, (LOCK_NOTE, &text))), ("spec", obj(vec![("holderIdentity", Json::str(&*info.id))]))]);
                self.call("POST", "leases", "", Some(&l))?
            }
            Some(l) if holder(&l).0.is_some() => return Err(taken(&l)),
            Some(l) => self.hold(&l, &name, Some((&info.id, &text)))?,
        };
        if r.status == 409 {
            // Someone was faster, unless it was an earlier try of ours.
            let l = self.read("leases", &name)?.unwrap_or(Json::Null);
            return if holder(&l).0 == Some(&info.id) { Ok(Some(info.id.clone())) } else { Err(taken(&l)) };
        }
        r.check("creating the lock lease")?;
        Ok(Some(info.id.clone()))
    }

    fn unlock(&self, ws: &str, id: &str) -> Res<()> {
        let name = format!("lock-{}", self.secret(ws, 0)?);
        let l = self.read("leases", &name)?.ok_or("state is already unlocked")?;
        match holder(&l) {
            (None, _) => Err("state is already unlocked".into()),
            (Some(h), info) if h != id => Err(locked(format!("lock id {id:?} does not match existing lock"), info, None)),
            _ => self.hold(&l, &name, None)?.check("releasing the lock lease").map(drop),
        }
    }

    fn list(&self) -> Res<Option<Vec<String>>> {
        let label = |s: &Json, k: &str| s.get("metadata").and_then(|m| m.get("labels")).and_then(|l| l.get(k)).and_then(Json::as_str).map(String::from);
        Ok(Some(self.select("tfstate=true")?.iter().filter(|s| label(s, "tfstateSecretSuffix").as_ref() == Some(&self.suffix)).filter_map(|s| label(s, "tfstateWorkspace")).collect()))
    }

    fn delete(&self, ws: &str) -> Res<()> {
        for (i, _) in self.parts(ws)?.iter().rev() {
            self.remove("secrets", &self.secret(ws, *i)?)?;
        }
        self.remove("leases", &format!("lock-{}", self.secret(ws, 0)?))
    }
}
