//! `terraform login` and `terraform logout`.

use crate::cliconf::{self, CliConfig};
use crate::diag::{Diag, Diags};
use crate::funcs::uuid4;
use crate::json::Json;
use crate::registry::absolute;
use crate::session::{Args, Session};
use crate::value::go_quote;
use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use base64::Engine;
use sha2::{Digest, Sha256};
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::time::{Duration, Instant};

const RULE: &str = "\n---------------------------------------------------------------------------------\n";

const DONE: &str = "<html>\n<head><title>Terraform Login</title></head>\n<body style=\"font-family: monospace; color: #fff; background-color: #000\">\n<p>The login server has returned an authentication code to Terraform.</p>\n<p>Now close this page and return to the terminal where <tt>terraform login</tt>\nis running to see the result of the login process.</p>\n</body>\n</html>\n";

/// Whether something is a host name, with or without a port.
pub fn check_host(h: &str) -> Result<(), &'static str> {
    let (name, port) = h.split_once(':').map_or((h, None), |(n, p)| (n, Some(p)));
    let clean = !name.is_empty() && name.split('.').all(|l| !l.is_empty() && l.chars().all(|c| c.is_alphanumeric() || c == '-'));
    if clean && port.is_none_or(|p| p.parse::<u16>().is_ok()) {
        return Ok(());
    }
    Err(if port.is_some_and(|p| p.parse::<u16>().is_err()) && matches!(&*name.to_lowercase(), "http" | "https") {
        "need just a hostname and optional port number, not a full URL"
    } else if name.split('.').any(str::is_empty) {
        "hostname contains empty label (two consecutive periods)"
    } else if port.is_some_and(|p| !p.bytes().all(|b| b.is_ascii_digit())) {
        "port portion contains non-digit characters"
    } else if port.is_some_and(|p| p.parse::<u16>().is_err()) {
        "port number is greater than 65535"
    } else {
        "it must be a host name, optionally followed by a port number"
    })
}

fn host_arg(a: &Args, cmd: &str) -> Result<String, Diags> {
    match &a.pos[..] {
        [] => Ok("app.terraform.io".into()),
        [h] => {
            check_host(h).map_err(|why| Diag::error("Invalid hostname", format!("The given hostname {} is not valid: {why}.", go_quote(h))))?;
            Ok(h.to_lowercase())
        }
        _ => Err(Diag::error(format!("The {cmd} command expects at most one argument: the host to log {}.", if cmd == "login" { "in to" } else { "out of" }), "").into()),
    }
}

fn where_stored(c: &CliConfig, verb: &str) -> String {
    match (c.helper_name(), cliconf::credentials_file()) {
        (Some(h), _) => format!("Terraform will store the token in the configured {} credentials helper\nfor use by {verb}.\n", go_quote(h)),
        (None, f) => format!("Terraform will store the token in plain text in the following file\nfor use by {verb}:\n    {}\n", f.unwrap_or_default().display()),
    }
}

fn agent() -> ureq::Agent {
    let mut b = ureq::AgentBuilder::new().https_only(true).timeout_connect(Duration::from_secs(10)).timeout(Duration::from_secs(60)).user_agent(&crate::registry::user_agent());
    let proxy = ["HTTPS_PROXY", "https_proxy"].iter().find_map(|k| std::env::var(k).ok().filter(|v| !v.is_empty()));
    if let Some(p) = proxy.and_then(|p| ureq::Proxy::new(p).ok()) {
        b = b.proxy(p);
    }
    b.build()
}

fn body(r: ureq::Response) -> Result<Json, String> {
    let mut t = String::new();
    r.into_reader().take(4 << 20).read_to_string(&mut t).map_err(|e| e.to_string())?;
    Json::parse(&t)
}

pub fn login(s: &Session, a: &Args) -> Result<i32, Diags> {
    if !s.input {
        return Err(Diag::error("Login is an interactive command", "The \"terraform login\" command uses interactive prompts to obtain and record credentials, so it can't be run with input disabled.\n\nTo configure credentials in a non-interactive context, write existing credentials directly to a CLI configuration file.").into());
    }
    let host = host_arg(a, "login")?;
    let conf = cliconf::get();
    if conf.is_manual(&host) {
        return Err(Diag::error(format!("Credentials for {host} are manually configured"), "The \"terraform login\" command cannot log in because credentials for this host are already configured in a CLI configuration file.\n\nTo log in, first revoke the existing credentials and remove that block from the CLI configuration.").into());
    }
    let http = agent();
    let base = format!("https://{host}");
    let found = http.get(&format!("{base}/.well-known/terraform.json")).call().map_err(|e| e.to_string()).and_then(body);
    let found = found.map_err(|e| Diag::error(format!("Service discovery failed for {host}"), format!("Failed to request discovery document: {e}.")))?;
    let service = |id: &str| found.get(id).and_then(Json::as_str).map(|u| absolute(u, &base));
    let token = match (found.get("login.v1"), service("tfe.v2")) {
        (Some(c), _) => by_code(s, conf, &http, &host, &base, c)?,
        (None, Some(api)) => by_page(s, conf, &http, &host, &api)?,
        (None, None) => return Err(Diag::error("Host does not support Terraform tokens API", format!("The given hostname {} does not support creating Terraform authorization tokens.", go_quote(&host))).into()),
    };
    let Some(token) = token else { return Err(Diag::error("Login cancelled", "").into()) };
    conf.store(&host, Some(&token)).map_err(|e| Diag::error("Failed to save API token", format!("The given host returned an API token, but Terraform failed to save it: {e}.")))?;
    println!("{RULE}");
    let say = |t: &str| println!("{}\n", crate::render::color(t, s.color));
    if host == "app.terraform.io" {
        let motd = service("motd.v1").and_then(|u| http.get(&u).set("Authorization", &format!("Bearer {token}")).call().ok()).and_then(|r| body(r).ok());
        match motd.as_ref().and_then(|m| m.get("msg")).and_then(Json::as_str).filter(|m| !m.is_empty()) {
            Some(m) => println!("{}", crate::render::color(m, s.color)),
            None => say("[green][bold]Success![reset] [bold]Logged in to HCP Terraform[reset]"),
        }
    } else if found.get("login.v1").is_none() {
        say(&format!("[green][bold]Success![reset] [bold]Logged in to Terraform Enterprise ({host})[reset]"));
    } else {
        say(&format!("[green][bold]Success![reset] [bold]Terraform has obtained and saved an API token.[reset]\n\nThe new API token will be used for any future Terraform command that must make\nauthenticated requests to {host}."));
    }
    Ok(0)
}

fn consent(s: &Session, conf: &CliConfig, host: &str, how: &str, browser: bool) -> bool {
    println!("Terraform will request an API token for {host} using {how}.\n");
    if browser {
        println!("This will work only if you are able to use a web browser on this computer to\ncomplete a login process. If not, you must obtain an API token by another\nmeans and configure it in the CLI configuration manually.\n");
    }
    println!("{}", where_stored(conf, "subsequent commands"));
    s.ask("Do you want to proceed?", "Only 'yes' will be accepted to confirm.").is_some_and(|a| a.eq_ignore_ascii_case("yes"))
}

/// Opens a page in the user's browser; returns whether that seemed to work.
fn browse(url: &str) -> bool {
    let (cmd, args): (&str, Vec<&str>) = if cfg!(windows) {
        // Unlike "cmd /c start", this never interprets the URL as a command.
        ("rundll32", vec!["url.dll,FileProtocolHandler", url])
    } else if cfg!(target_os = "macos") {
        ("open", vec![url])
    } else {
        ("xdg-open", vec![url])
    };
    let null = std::process::Stdio::null;
    std::process::Command::new(cmd).args(args).stdin(null()).stdout(null()).stderr(null()).spawn().is_ok()
}

fn open_page(host: &str, what: &str, url: &str) {
    if browse(url) {
        println!("Terraform must now open a web browser to the {what} page for {host}.\n\nIf a browser does not open this automatically, open the following URL to proceed:\n    {url}\n");
    } else {
        println!("Open the following URL to access the {what} page for {host}:\n    {url}\n");
    }
}

/// The user makes a token on a web page and pastes it here.
fn by_page(s: &Session, conf: &CliConfig, http: &ureq::Agent, host: &str, api: &str) -> Result<Option<String>, Diags> {
    if !consent(s, conf, host, "your browser", false) {
        return Ok(None);
    }
    let site = api.split_once("://").map_or("", |(_, r)| r.split('/').next().unwrap_or(""));
    println!("{RULE}");
    open_page(host, "tokens", &format!("https://{site}/app/settings/tokens?source=terraform-login"));
    println!("{RULE}\nGenerate a token using your browser, and copy-paste it into this prompt.\n\n{}", where_stored(conf, "subsequent commands"));
    print!("{}\n  {}", crate::render::color(&format!("[bold]Token for {host}:[reset]"), s.color), crate::render::color("[bold]Enter a value:[reset] ", s.color));
    let _ = std::io::stdout().flush();
    let token = crate::term::secret().map(|t| t.trim().to_string()).filter(|t| !t.is_empty());
    println!("\n");
    let Some(token) = token else { return Ok(None) };
    let url = format!("{}/account/details", api.trim_end_matches('/'));
    let user = match http.get(&url).set("Authorization", &format!("Bearer {token}")).call() {
        Ok(r) => body(r).map_err(|e| Diag::error("Failed to retrieve user account details", e))?,
        Err(ureq::Error::Status(401, _)) => return Err(Diag::error("Token is invalid", "The host did not accept this token.").into()),
        Err(e) => return Err(Diag::error("Failed to retrieve user account details", e.to_string()).into()),
    };
    let name = user.get("data").and_then(|d| d.get("attributes")).and_then(|a| a.get("username")).and_then(Json::as_str).unwrap_or("unknown");
    println!("{}\n", crate::render::color(&format!("Retrieved token for user [bold]{name}[reset]"), s.color));
    Ok(Some(token))
}

fn encode(s: &str) -> String {
    s.bytes().map(|b| if b.is_ascii_alphanumeric() || b"-_.~".contains(&b) { (b as char).to_string() } else { format!("%{b:02X}") }).collect()
}

fn form(items: &[(&str, &str)]) -> String {
    items.iter().map(|(k, v)| format!("{k}={}", encode(v))).collect::<Vec<_>>().join("&")
}

/// The OAuth authorization code flow with a proof key.
fn by_code(s: &Session, conf: &CliConfig, http: &ureq::Agent, host: &str, base: &str, c: &Json) -> Result<Option<String>, Diags> {
    let text = |k: &str| c.get(k).and_then(Json::as_str);
    let bad = |d: &str| Diags::from(Diag::error("Host does not support Terraform login", format!("The given hostname {} cannot support \"terraform login\": {d}.", go_quote(host))));
    let client = text("client").ok_or_else(|| bad("the login service has no client ID"))?;
    let grants: Vec<&str> = c.get("grant_types").map_or(vec!["authz_code"], |g| g.as_arr().iter().filter_map(Json::as_str).collect());
    if !grants.contains(&"authz_code") {
        return Err(Diag::error("Host does not support Terraform login", format!("The given hostname {} does not allow any OAuth grant types that are supported by this version of Terraform.", go_quote(host))).into());
    }
    let link = |k: &str| text(k).map(|u| absolute(u, base)).filter(|u| u.starts_with("https://")).ok_or_else(|| bad(&format!("the login service has no valid {k} URL")));
    let (authz, token_url) = (link("authz")?, link("token")?);
    let port = |i: usize| c.get("ports").map(Json::as_arr).and_then(|p| p.get(i)).and_then(Json::as_i64).and_then(|p| u16::try_from(p).ok());
    let (lo, hi) = (port(0).unwrap_or(1024), port(1).unwrap_or(65535));
    if lo < 1024 || hi < lo {
        return Err(bad("the login service gives an invalid port range"));
    }
    if !consent(s, conf, host, "OAuth", true) {
        return Ok(None);
    }
    let random = || uuid4().map_err(|e| Diags::from(Diag::error("Can't generate login request state", e)));
    let (state, key) = (random()?, format!("{}.{}", random()?, random()?));
    let challenge = URL_SAFE_NO_PAD.encode(Sha256::digest(key.as_bytes()));
    let span = (hi - lo) as u32 + 1;
    let seed = u32::from_str_radix(&state[..8], 16).unwrap_or(0);
    let server = (0..span.min(200)).find_map(|i| {
        let p = lo + (seed.wrapping_add(i.wrapping_mul(7919)) % span) as u16;
        TcpListener::bind(("127.0.0.1", p)).ok().map(|l| (l, p))
    });
    let (listener, port) = server.ok_or_else(|| Diag::error("Can't start temporary login server", format!("The login process uses OAuth, which requires starting a temporary HTTP server on localhost. However, no TCP port numbers between {lo} and {hi} are available to create such a server.")))?;
    let redirect = format!("http://localhost:{port}/login");
    let scopes = c.get("scopes").map(|s| s.as_arr().iter().filter_map(Json::as_str).collect::<Vec<_>>().join(" ")).unwrap_or_default();
    let mut q = vec![("client_id", client), ("code_challenge", &challenge), ("code_challenge_method", "S256"), ("redirect_uri", &redirect), ("response_type", "code"), ("state", &state)];
    if !scopes.is_empty() {
        q.push(("scope", &scopes));
    }
    println!("{RULE}");
    open_page(host, "login", &format!("{authz}{}{}", if authz.contains('?') { '&' } else { '?' }, form(&q)));
    println!("Terraform will now wait for the host to signal that login was successful.\n");
    let code = wait_code(&listener, &state).map_err(|e| Diag::error("Failed to obtain auth token", e))?;
    let r = http.post(&token_url).set("Content-Type", "application/x-www-form-urlencoded").set("Accept", "application/json")
        .send_string(&form(&[("grant_type", "authorization_code"), ("code", &code), ("redirect_uri", &redirect), ("client_id", client), ("code_verifier", &key)]));
    let j = r.map_err(|e| e.to_string()).and_then(body).map_err(|e| Diag::error("Failed to obtain auth token", format!("The remote server did not assign an auth token: {e}.")))?;
    let t = j.get("access_token").and_then(Json::as_str).ok_or_else(|| Diag::error("Failed to obtain auth token", "The remote server did not assign an auth token."))?;
    Ok(Some(t.into()))
}

/// Serves the one callback request that carries the authorization code.
fn wait_code(l: &TcpListener, state: &str) -> Result<String, String> {
    l.set_nonblocking(true).map_err(|e| e.to_string())?;
    let end = Instant::now() + Duration::from_secs(600);
    while Instant::now() < end {
        if crate::core::STOP.load(std::sync::atomic::Ordering::Relaxed) {
            return Err("interrupted".into());
        }
        match l.accept() {
            Ok((c, _)) => {
                if let Some(code) = callback(c, state) {
                    return Ok(code);
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => std::thread::sleep(Duration::from_millis(100)),
            Err(e) => return Err(e.to_string()),
        }
    }
    Err("no response from the login page within ten minutes".into())
}

fn callback(mut c: TcpStream, state: &str) -> Option<String> {
    c.set_nonblocking(false).ok()?;
    c.set_read_timeout(Some(Duration::from_secs(5))).ok()?;
    let mut buf = Vec::new();
    let mut part = [0; 2048];
    while !buf.windows(4).any(|w| w == b"\r\n\r\n") && buf.len() < 16384 {
        match c.read(&mut part) {
            Ok(n @ 1..) => buf.extend_from_slice(&part[..n]),
            _ => break,
        }
    }
    let code = code_of(&String::from_utf8_lossy(&buf), state);
    let (status, page) = if code.is_some() { ("200 OK", DONE) } else { ("400 Bad Request", "") };
    let _ = write!(c, "HTTP/1.1 {status}\r\nContent-Type: text/html\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{page}", page.len());
    code
}

fn code_of(request: &str, state: &str) -> Option<String> {
    let target = request.lines().next()?.strip_prefix("GET ")?.split(' ').next()?;
    let (path, query) = target.split_once('?')?;
    let get = |k: &str| query.split('&').find_map(|p| p.split_once('=').filter(|(n, _)| *n == k)).map(|(_, v)| crate::backend::web::unescape_url(&v.replace('+', " ")));
    (path == "/login" && get("state")? == state).then(|| get("code")).flatten().filter(|c| !c.is_empty())
}

pub fn logout(s: &Session, a: &Args) -> Result<i32, Diags> {
    let host = host_arg(a, "logout")?;
    let conf = cliconf::get();
    if conf.is_manual(&host) {
        return Err(Diag::error(format!("Credentials for {host} are manually configured"), "The \"terraform logout\" command cannot log out because credentials for this host are manually configured in a CLI configuration file.\n\nTo log out, revoke the existing credentials and remove that block from the CLI configuration.").into());
    }
    if !conf.has_saved(&host) {
        println!("No credentials for {host} are stored.\n");
        return Ok(0);
    }
    match conf.helper_name() {
        Some(h) => println!("Removing the stored credentials for {host} from the configured\n{} credentials helper.\n", go_quote(h)),
        None => println!("Removing the stored credentials for {host} from the following file:\n    {}\n", cliconf::credentials_file().unwrap_or_default().display()),
    }
    conf.store(&host, None).map_err(|e| Diag::error("Failed to remove API token", format!("Unable to remove stored API token: {e}")))?;
    println!("{}\n", crate::render::color(&format!("[green][bold]Success![reset] [bold]Terraform has removed the stored API token for {host}.[reset]"), s.color));
    Ok(0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn callbacks_must_carry_the_right_state() {
        let r = |q: &str| code_of(&format!("GET /login?{q} HTTP/1.1\r\n\r\n"), "s1");
        assert_eq!(r("state=s1&code=a%2Fb").as_deref(), Some("a/b"));
        assert_eq!(r("state=other&code=x"), None);
        assert_eq!(r("state=s1"), None);
        assert_eq!(code_of("POST /login?state=s1&code=x HTTP/1.1", "s1"), None);
        assert_eq!(form(&[("a", "b c&d")]), "a=b%20c%26d");
    }
}
