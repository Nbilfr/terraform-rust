//! The `pg` backend: a PostgreSQL table, locked with advisory locks.

use super::{expand, Conf, LockInfo, Remote, Res};
use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::client::WebPkiServerVerifier;
use rustls::pki_types::{CertificateDer, ServerName, UnixTime};
use std::sync::{Arc, Mutex};
use std::time::Duration;
use tokio_postgres::config::SslMode;
use tokio_postgres::types::ToSql;
use tokio_postgres::Row;

pub struct Postgres {
    /// One connection for everything: advisory locks belong to it.
    db: Mutex<Db>,
    table: String,
}

struct Db {
    rt: tokio::runtime::Runtime,
    client: tokio_postgres::Client,
    /// Row lock held, by the ID handed out for it.
    held: Option<(String, i64)>,
}

/// Follows libpq: only `verify-ca` and `verify-full` check certificates, and
/// only the latter also checks the name.
#[derive(Debug)]
struct Verify {
    inner: Option<Arc<WebPkiServerVerifier>>,
    name: bool,
    algs: rustls::crypto::WebPkiSupportedAlgorithms,
}

impl ServerCertVerifier for Verify {
    fn verify_server_cert(&self, cert: &CertificateDer, chain: &[CertificateDer], name: &ServerName, ocsp: &[u8], now: UnixTime) -> Result<ServerCertVerified, rustls::Error> {
        use rustls::{CertificateError, Error};
        let Some(v) = &self.inner else { return Ok(ServerCertVerified::assertion()) };
        match v.verify_server_cert(cert, chain, name, ocsp, now) {
            Err(Error::InvalidCertificate(CertificateError::NotValidForName | CertificateError::NotValidForNameContext { .. })) if !self.name => Ok(ServerCertVerified::assertion()),
            r => r,
        }
    }

    fn verify_tls12_signature(&self, msg: &[u8], cert: &CertificateDer, dss: &rustls::DigitallySignedStruct) -> Result<HandshakeSignatureValid, rustls::Error> {
        rustls::crypto::verify_tls12_signature(msg, cert, dss, &self.algs)
    }

    fn verify_tls13_signature(&self, msg: &[u8], cert: &CertificateDer, dss: &rustls::DigitallySignedStruct) -> Result<HandshakeSignatureValid, rustls::Error> {
        rustls::crypto::verify_tls13_signature(msg, cert, dss, &self.algs)
    }

    fn supported_verify_schemes(&self) -> Vec<rustls::SignatureScheme> {
        self.algs.supported_schemes()
    }
}

/// Takes the TLS settings, which the driver does not know, out of a
/// connection string of either form.
fn tls_settings(s: &str) -> (String, Vec<(String, String)>) {
    let ours = |k: &str| matches!(k, "sslmode" | "sslrootcert" | "sslcert" | "sslkey" | "sslinline" | "fallback_application_name");
    let mut found = Vec::new();
    if s.starts_with("postgres://") || s.starts_with("postgresql://") {
        let (base, q) = s.split_once('?').unwrap_or((s, ""));
        let mut keep = Vec::new();
        for p in q.split('&').filter(|p| !p.is_empty()) {
            let (k, v) = p.split_once('=').unwrap_or((p, ""));
            if ours(k) {
                found.push((k.to_string(), super::web::unescape_url(v)));
            } else {
                keep.push(p);
            }
        }
        return (if keep.is_empty() { base.into() } else { format!("{base}?{}", keep.join("&")) }, found);
    }
    let (mut out, mut rest) = (String::new(), s.trim());
    while let Some((k, v)) = rest.split_once('=') {
        let (k, v) = (k.trim(), v.trim_start());
        let mut val = String::new();
        let mut it = v.char_indices().peekable();
        let quoted = v.starts_with('\'');
        if quoted {
            it.next();
        }
        let mut end = v.len();
        while let Some((i, c)) = it.next() {
            match c {
                '\\' => val.extend(it.next().map(|c| c.1)),
                '\'' if quoted => {
                    end = i + 1;
                    break;
                }
                c if c.is_whitespace() && !quoted => {
                    end = i;
                    break;
                }
                c => val.push(c),
            }
        }
        if ours(k) {
            found.push((k.into(), val));
        } else {
            out.push_str(&format!("{k}='{}' ", val.replace('\\', "\\\\").replace('\'', "\\'")));
        }
        rest = v[end..].trim_start();
    }
    (out.trim_end().into(), found)
}

fn explain(e: tokio_postgres::Error) -> String {
    match e.as_db_error() {
        Some(d) => format!("pq: {}", d.message()),
        None => std::iter::successors(Some(&e as &dyn std::error::Error), |e| e.source()).map(ToString::to_string).collect::<Vec<_>>().join(": "),
    }
}

fn quote(s: &str) -> String {
    format!("\"{}\"", s.replace('"', "\"\""))
}

impl Postgres {
    pub fn new(c: &Conf) -> Res<Postgres> {
        c.only(&["conn_str", "schema_name", "skip_schema_creation", "skip_table_creation", "skip_index_creation"])?;
        let conn = c.env("conn_str", &["PG_CONN_STR"]).unwrap_or_default();
        let schema = c.env("schema_name", &["PG_SCHEMA_NAME"]).unwrap_or("terraform_remote_state".into());
        let mut db = connect(&conn)?;
        let table = format!("{}.states", quote(&schema));
        if !c.on("skip_schema_creation", &["PG_SKIP_SCHEMA_CREATION"])? {
            // Creating it even if it exists would need a privilege.
            let there = db.query("SELECT 1 FROM information_schema.schemata WHERE schema_name = $1", &[&schema])?;
            if there.is_empty() {
                db.exec(&format!("CREATE SCHEMA IF NOT EXISTS {}", quote(&schema)))?;
            }
        }
        if !c.on("skip_table_creation", &["PG_SKIP_TABLE_CREATION"])? && db.query("SELECT 1 WHERE to_regclass($1) IS NOT NULL", &[&table])?.is_empty() {
            db.exec("CREATE SEQUENCE IF NOT EXISTS public.global_states_id_seq AS bigint")?;
            db.exec(&format!("CREATE TABLE IF NOT EXISTS {table} (id bigint NOT NULL DEFAULT nextval('public.global_states_id_seq') PRIMARY KEY, name text UNIQUE, data text)"))?;
        }
        if !c.on("skip_index_creation", &["PG_SKIP_INDEX_CREATION"])? && db.query("SELECT 1 WHERE to_regclass($1) IS NOT NULL", &[&format!("{}.states_by_name", quote(&schema))])?.is_empty() {
            db.exec(&format!("CREATE UNIQUE INDEX IF NOT EXISTS states_by_name ON {table} (name)"))?;
        }
        Ok(Postgres { db: Mutex::new(db), table })
    }
}

fn connect(conn: &str) -> Res<Db> {
    let env = |k: &str| super::env(k);
    let (rest, tls) = tls_settings(conn);
    let get = |k: &str, var: &str| tls.iter().rev().find(|(n, _)| n == k).map(|(_, v)| v.clone()).or(env(var)).filter(|v| !v.is_empty());
    let mut c: tokio_postgres::Config = rest.parse().map_err(|e| format!("invalid conn_str: {}", explain(e)))?;
    // The usual variables fill in what the string leaves out.
    if c.get_hosts().is_empty() {
        c.host(env("PGHOST").unwrap_or("localhost".into()));
    }
    if c.get_ports().is_empty() {
        c.port(env("PGPORT").and_then(|p| p.parse().ok()).unwrap_or(5432));
    }
    if c.get_user().is_none() {
        c.user(env("PGUSER").or(env("USER")).or(env("USERNAME")).unwrap_or("postgres".into()));
    }
    if let (None, Some(p)) = (c.get_password(), env("PGPASSWORD")) {
        c.password(p);
    }
    if let (None, Some(d)) = (c.get_dbname(), env("PGDATABASE")) {
        c.dbname(d);
    }
    if c.get_application_name().is_none() {
        c.application_name(env("PGAPPNAME").unwrap_or("terraform".into()));
    }
    if c.get_connect_timeout().is_none() {
        c.connect_timeout(Duration::from_secs(15));
    }
    let mode = get("sslmode", "PGSSLMODE").unwrap_or("require".into());
    let read = |p: String| std::fs::read_to_string(expand(&p)).map_err(|e| format!("cannot read {p}: {e}"));
    let ca = get("sslrootcert", "PGSSLROOTCERT").filter(|p| p != "system").map(read).transpose()?;
    c.ssl_mode(match &*mode {
        "disable" => SslMode::Disable,
        "allow" | "prefer" => SslMode::Prefer,
        "require" | "verify-ca" | "verify-full" => SslMode::Require,
        m => return Err(format!("unsupported sslmode {m:?}; only \"require\" (default), \"verify-full\", \"verify-ca\", \"prefer\" and \"disable\" are supported")),
    });
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let inner = if mode.starts_with("verify") || ca.is_some() {
        let mut roots = rustls::RootCertStore::empty();
        match &ca {
            Some(t) => super::web::pem(t, "CERTIFICATE").into_iter().try_for_each(|c| roots.add(c.into()).map_err(|e| format!("invalid sslrootcert: {e}")))?,
            None => roots.extend(webpki_roots::TLS_SERVER_ROOTS.iter().cloned()),
        }
        Some(WebPkiServerVerifier::builder_with_provider(Arc::new(roots), provider.clone()).build().map_err(|e| e.to_string())?)
    } else {
        None
    };
    let algs = provider.signature_verification_algorithms;
    let conf = rustls::ClientConfig::builder_with_provider(provider).with_safe_default_protocol_versions().map_err(|e| e.to_string())?.dangerous().with_custom_certificate_verifier(Arc::new(Verify { inner, name: mode == "verify-full", algs }));
    let conf = match (get("sslcert", "PGSSLCERT"), get("sslkey", "PGSSLKEY")) {
        (Some(cert), Some(key)) => {
            let chain = super::web::pem(&read(cert)?, "CERTIFICATE").into_iter().map(Into::into).collect();
            conf.with_client_auth_cert(chain, super::web::private_key(&read(key)?)?).map_err(|e| format!("invalid client certificate: {e}"))?
        }
        _ => conf.with_no_client_auth(),
    };
    let rt = tokio::runtime::Builder::new_multi_thread().worker_threads(1).enable_all().build().map_err(|e| e.to_string())?;
    let (client, io) = rt.block_on(c.connect(tokio_postgres_rustls::MakeRustlsConnect::new(conf))).map_err(|e| format!("cannot connect to PostgreSQL: {}", explain(e)))?;
    rt.spawn(io);
    Ok(Db { rt, client, held: None })
}

impl Db {
    fn query(&mut self, sql: &str, args: &[&(dyn ToSql + Sync)]) -> Res<Vec<Row>> {
        self.rt.block_on(self.client.query(sql, args)).map_err(explain)
    }

    fn exec(&mut self, sql: &str) -> Res<()> {
        self.rt.block_on(self.client.batch_execute(sql)).map_err(explain)
    }

    fn advisory(&mut self, f: &str, id: i64) -> Res<bool> {
        Ok(self.query(&format!("SELECT {f}($1)"), &[&id])?.first().is_some_and(|r| r.get(0)))
    }
}

impl Remote for Postgres {
    fn get(&self, ws: &str) -> Res<Option<Vec<u8>>> {
        let r = crate::core::lock(&self.db).query(&format!("SELECT data FROM {} WHERE name = $1", self.table), &[&ws])?;
        Ok(r.first().and_then(|r| r.get::<_, Option<String>>(0)).map(String::into_bytes))
    }

    fn put(&self, ws: &str, data: &[u8], _: Option<&str>) -> Res<()> {
        let text = std::str::from_utf8(data).map_err(|e| e.to_string())?;
        crate::core::lock(&self.db).query(&format!("INSERT INTO {} (name, data) VALUES ($1, $2) ON CONFLICT (name) DO UPDATE SET data = $2", self.table), &[&ws, &text]).map(drop)
    }

    fn lock(&self, ws: &str, info: &LockInfo) -> Res<Option<String>> {
        let mut db = crate::core::lock(&self.db);
        // Creating a row is guarded by one lock shared by all workspaces, as
        // there is no row ID to lock yet.
        if !db.advisory("pg_try_advisory_lock", -1)? {
            return Err(format!("Cannot lock workspace; already locked for workspace creation: {ws}"));
        }
        let got = db.query(&format!("SELECT id FROM {} WHERE name = $1", self.table), &[&ws]).and_then(|r| match r.first().map(|r| r.get::<_, i64>(0)) {
            None => Ok(-1),
            Some(id) if db.advisory("pg_try_advisory_lock", id)? => Ok(id),
            Some(_) => Err(format!("Workspace is already locked: {ws}\n\nPostgreSQL does not record who holds an advisory lock; see the pg_locks view. The lock is released when its holder disconnects.")),
        });
        if !matches!(got, Ok(-1)) {
            db.advisory("pg_advisory_unlock", -1)?;
        }
        db.held = Some((info.id.clone(), got?));
        Ok(Some(info.id.clone()))
    }

    fn unlock(&self, _: &str, id: &str) -> Res<()> {
        let mut db = crate::core::lock(&self.db);
        match db.held.take() {
            Some((h, row)) if h == id => db.advisory("pg_advisory_unlock", row).map(drop),
            _ => Err("a PostgreSQL lock can only be released by the connection that holds it. End the process holding it, or its session with pg_terminate_backend.".into()),
        }
    }

    fn list(&self) -> Res<Option<Vec<String>>> {
        let r = crate::core::lock(&self.db).query(&format!("SELECT name FROM {} WHERE name <> 'default' ORDER BY name", self.table), &[])?;
        Ok(Some(r.iter().map(|r| r.get(0)).collect()))
    }

    fn delete(&self, ws: &str) -> Res<()> {
        crate::core::lock(&self.db).query(&format!("DELETE FROM {} WHERE name = $1", self.table), &[&ws]).map(drop)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn separates_tls_settings() {
        let (s, t) = tls_settings("postgres://u:p@h/db?sslmode=disable&application_name=x");
        assert_eq!((&*s, &*t[0].1), ("postgres://u:p@h/db?application_name=x", "disable"));
        let (s, t) = tls_settings("host=h password = 'a \\'b' sslmode=verify-full user=u");
        assert_eq!((&*s, &*t[0].1), ("host='h' password='a \\'b' user='u'", "verify-full"));
    }
}
