//! Windows Remote Management: commands and files over SOAP.

use super::{ip_format, ntlm, Args, Failure, Lines, Res, Say};
use crate::backend::web::{Client, Headers, Options, Reply};
use crate::core::STOP;
use base64::engine::general_purpose::STANDARD;
use base64::Engine;
use std::io::Read;
use std::path::Path;
use std::sync::atomic::Ordering;
use std::time::Duration;

const SHELL: &str = "http://schemas.microsoft.com/wbem/wsman/1/windows/shell";
/// Servers limit how many commands one shell may run.
const PER_SHELL: usize = 15;

pub struct Winrm {
    host: String,
    port: u16,
    user: String,
    password: String,
    https: bool,
    insecure: bool,
    ntlm: bool,
    ca: String,
    pub script_path: String,
    pub timeout: Duration,
    client: Option<Client>,
}

/// An ISO 8601 duration in whole seconds.
fn iso(d: Duration) -> String {
    let s = d.as_secs();
    let mut out = String::from("PT");
    for (n, u) in [(s / 3600, 'H'), (s / 60 % 60, 'M'), (s % 60, 'S')] {
        if n > 0 {
            out += &format!("{n}{u}");
        }
    }
    if out == "PT" { "PT0S".into() } else { out }
}

impl Winrm {
    pub fn new(a: &Args) -> Res<Winrm> {
        let or = |s: String, d: &str| if s.is_empty() { d.to_string() } else { s };
        let script_path = a.text("script_path");
        if script_path.replace('\\', "/").starts_with("C:/Windows/Temp") {
            return Err("Using the C:\\Windows\\Temp folder is not supported. Please use a different 'script_path'.".into());
        }
        let https = a.flag("https").unwrap_or(false);
        let port = match a.port("port")? {
            0 if https => 5986,
            0 => 5985,
            p => p,
        };
        Ok(Winrm {
            host: ip_format(&a.text("host")), port, user: or(a.text("user"), "Administrator"), password: a.text("password"), https,
            insecure: a.flag("insecure").unwrap_or(false), ntlm: a.flag("use_ntlm").unwrap_or(false), ca: a.text("cacert"),
            script_path: or(script_path, "C:/Temp/terraform_%RAND%.cmd"), timeout: a.timeout(), client: None,
        })
    }

    fn url(&self) -> String {
        format!("{}://{}:{}/wsman", if self.https { "https" } else { "http" }, self.host, self.port)
    }

    pub(super) fn connect(&mut self, say: Option<Say>) -> Result<(), Failure> {
        // An operation may legitimately stay silent for its whole timeout.
        let o = Options { ca: Some(self.ca.clone()).filter(|c| !c.is_empty()), timeout: Some(self.timeout + Duration::from_secs(30)), retries: Some(0), insecure: self.insecure, ..Options::default() };
        self.client = Some(Client::new(o).map_err(Failure::Fatal)?);
        if let Some(say) = say {
            let t = format!(
                "Connecting to remote host via WinRM...\n  Host: {}\n  Port: {}\n  User: {}\n  Password: {}\n  HTTPS: {}\n  Insecure: {}\n  NTLM: {}\n  CACert: {}\n",
                self.host, self.port, self.user, !self.password.is_empty(), self.https, self.insecure, self.ntlm, !self.ca.is_empty()
            );
            Lines::default().feed(t.as_bytes(), say);
        }
        self.shell().map(drop).map_err(Failure::Retry)?;
        if let Some(say) = say {
            say("Connected!");
        }
        Ok(())
    }

    // ---- requests ----

    fn send(&self, body: &str) -> Res<String> {
        let c = self.client.as_ref().ok_or("winrm client is not connected")?;
        let url = self.url();
        let post = |auth: String, body: &str| -> Res<Reply> {
            let h: Headers = vec![("Content-Type".into(), "application/soap+xml;charset=UTF-8".into()), ("Authorization".into(), auth)];
            c.send("POST", &url, &h, Some(body.as_bytes())).map_err(|e| {
                // An answer that never came is just the end of the stream to Go.
                let e = if e.contains("Unexpected EOF") { "EOF".into() } else { e.strip_prefix(&format!("{url}: ")).map_or(e.clone(), String::from) };
                format!("unknown error Post {url:?}: {e}")
            })
        };
        let r = if self.ntlm { self.negotiated(&post, body)? } else { post(format!("Basic {}", STANDARD.encode(format!("{}:{}", self.user, self.password))), body)? };
        if !r.header("content-type").is_some_and(|t| t.contains("application/soap+xml")) {
            return Err(format!("http response error: {} - invalid content type", r.status));
        }
        if r.status != 200 {
            return Err(format!("http error {}: {}", r.status, r.text()));
        }
        Ok(r.text())
    }

    /// NTLM binds the login to one connection, which the client reuses.
    fn negotiated(&self, post: &dyn Fn(String, &str) -> Res<Reply>, body: &str) -> Res<Reply> {
        for scheme in ["Negotiate", "NTLM"] {
            let r = post(format!("{scheme} {}", STANDARD.encode(ntlm::negotiate())), "")?;
            if r.status != 401 {
                return Ok(r);
            }
            let challenge = r.headers().iter().filter(|(k, _)| k.eq_ignore_ascii_case("www-authenticate")).find_map(|(_, v)| v.strip_prefix(scheme)?.trim().split(',').next().filter(|t| !t.is_empty()));
            let Some(c) = challenge.and_then(|c| STANDARD.decode(c).ok()) else { continue };
            return post(format!("{scheme} {}", STANDARD.encode(ntlm::authenticate(&c, &self.user, &self.password)?)), body);
        }
        Err("the server does not offer NTLM authentication".into())
    }

    fn message(&self, action: &str, shell: Option<&str>, options: &[(&str, &str)], body: &str) -> String {
        let id = crate::funcs::uuid4().unwrap_or_default();
        let selector = shell.map_or(String::new(), |s| format!("<w:SelectorSet><w:Selector Name=\"ShellId\">{}</w:Selector></w:SelectorSet>", escape(s)));
        let mut set: String = options.iter().map(|(k, v)| format!("<w:Option Name=\"{k}\">{v}</w:Option>")).collect();
        if !set.is_empty() {
            set = format!("<w:OptionSet>{set}</w:OptionSet>");
        }
        format!(
            "<?xml version=\"1.0\" encoding=\"utf-8\"?><env:Envelope xmlns:env=\"http://www.w3.org/2003/05/soap-envelope\" xmlns:a=\"http://schemas.xmlsoap.org/ws/2004/08/addressing\" xmlns:rsp=\"{SHELL}\" xmlns:w=\"http://schemas.dmtf.org/wbem/wsman/1/wsman.xsd\" xmlns:p=\"http://schemas.microsoft.com/wbem/wsman/1/wsman.xsd\"><env:Header><a:To>{}</a:To><a:ReplyTo><a:Address mustUnderstand=\"true\">http://schemas.xmlsoap.org/ws/2004/08/addressing/role/anonymous</a:Address></a:ReplyTo><w:MaxEnvelopeSize mustUnderstand=\"true\">153600</w:MaxEnvelopeSize><w:OperationTimeout>{}</w:OperationTimeout><a:MessageID>uuid:{}</a:MessageID><w:Locale mustUnderstand=\"false\" xml:lang=\"en-US\"/><p:DataLocale mustUnderstand=\"false\" xml:lang=\"en-US\"/><a:Action mustUnderstand=\"true\">{action}</a:Action>{selector}<w:ResourceURI mustUnderstand=\"true\">{SHELL}/cmd</w:ResourceURI>{set}</env:Header><env:Body>{body}</env:Body></env:Envelope>",
            escape(&self.url()), iso(self.timeout), id
        )
    }

    fn shell(&self) -> Res<Shell<'_>> {
        let m = self.message(
            "http://schemas.xmlsoap.org/ws/2004/09/transfer/Create", None, &[("WINRS_NOPROFILE", "FALSE"), ("WINRS_CODEPAGE", "65001")],
            "<rsp:Shell><rsp:InputStreams>stdin</rsp:InputStreams><rsp:OutputStreams>stdout stderr</rsp:OutputStreams></rsp:Shell>",
        );
        let r = self.send(&m)?;
        let id = elements(&r, "Selector").into_iter().find(|e| e.attr("Name").as_deref() == Some("ShellId")).map(|e| e.text);
        Ok(Shell { on: self, id: id.or_else(|| elements(&r, "ShellId").into_iter().next().map(|e| e.text)).ok_or("the server did not name the new shell")? })
    }

    // ---- operations ----

    pub fn run(&mut self, cmd: &str, say: Say) -> Res<()> {
        let fail = |e: String| format!("error executing {}: {e}", crate::value::go_quote(cmd));
        let n = self.shell().and_then(|s| s.run(cmd, say)).map_err(fail)?;
        if n == 0 { Ok(()) } else { Err(format!("{} exit status: {n}", crate::value::go_quote(cmd))) }
    }

    fn powershell(&self, script: &str, what: &str) -> Res<()> {
        let wide: Vec<u8> = script.encode_utf16().flat_map(u16::to_le_bytes).collect();
        let cmd = format!("powershell.exe -EncodedCommand {}", STANDARD.encode(wide));
        match self.shell()?.run(&cmd, &|_| {})? {
            0 => Ok(()),
            n => Err(format!("{what} operation returned code={n}")),
        }
    }

    /// Sends a file as base64 lines, then decodes it in place.
    pub fn upload(&mut self, dst: &str, src: &mut dyn Read) -> Res<()> {
        let name = format!("winrmcp-{}.tmp", crate::funcs::uuid4()?);
        let (tmp, remote) = (format!("%TEMP%\\{name}"), format!("$env:TEMP\\{name}"));
        // Commands are limited to 8192 characters.
        let mut chunk = vec![0u8; (8000 - tmp.len()) / 4 * 3];
        let send = |src: &mut dyn Read, chunk: &mut [u8]| -> Res<()> {
            loop {
                let shell = self.shell().map_err(|e| format!("Couldn't create shell: {e}"))?;
                for _ in 0..PER_SHELL {
                    let mut n = 0;
                    while n < chunk.len() {
                        match src.read(&mut chunk[n..]).map_err(|e| e.to_string())? {
                            0 => break,
                            k => n += k,
                        }
                    }
                    if n == 0 {
                        return Ok(());
                    }
                    let code = shell.run(&format!("echo {} >> \"{tmp}\"", STANDARD.encode(&chunk[..n])), &|_| {})?;
                    if code != 0 {
                        return Err(format!("upload operation returned code={code}"));
                    }
                }
            }
        };
        send(src, &mut chunk).map_err(|e| format!("Error uploading file to {remote}: {e}"))?;
        let r = self.powershell(&RESTORE.replace("@FROM@", &remote).replace("@TO@", dst), "restore").map_err(|e| format!("Error restoring file from {remote} to {dst}: {e}"));
        let clean = self.powershell(&CLEANUP.replace("@FROM@", &remote), "cleanup").map_err(|e| format!("Error removing temporary file {remote}: {e}"));
        r.and(clean)
    }

    pub fn upload_dir(&mut self, dst: &str, src: &Path) -> Res<()> {
        let mut todo = vec![(src.to_path_buf(), dst.trim_end_matches(['/', '\\']).to_string())];
        while let Some((dir, to)) = todo.pop() {
            let io = |e: std::io::Error| format!("cannot read {}: {e}", dir.display());
            let mut all: Vec<_> = std::fs::read_dir(&dir).and_then(|d| d.collect::<Result<_, _>>()).map_err(io)?;
            all.sort_by_key(|e| e.file_name());
            for e in all {
                let (p, to) = (e.path(), format!("{to}\\{}", e.file_name().to_string_lossy()));
                if std::fs::metadata(&p).map_err(io)?.is_dir() {
                    todo.push((p, to));
                } else {
                    self.upload(&to, &mut std::fs::File::open(&p).map_err(io)?)?;
                }
            }
        }
        Ok(())
    }
}

const RESTORE: &str = r#"
$tmp_file_path = [System.IO.Path]::GetFullPath("@FROM@")
$dest_file_path = [System.IO.Path]::GetFullPath("@TO@".Trim("'"))
if (Test-Path $dest_file_path) {
	if (Test-Path -Path $dest_file_path -PathType container) {
		Exit 1
	} else {
		rm $dest_file_path
	}
}
else {
	$dest_dir = ([System.IO.Path]::GetDirectoryName($dest_file_path))
	New-Item -ItemType directory -Force -ErrorAction SilentlyContinue -Path $dest_dir | Out-Null
}

$writer = [System.IO.File]::OpenWrite($dest_file_path)
try {
	if (Test-Path $tmp_file_path) {
		$reader = [System.IO.File]::OpenText($tmp_file_path)
		try {
			for(;;) {
				$base64_line = $reader.ReadLine()
				if ($base64_line -eq $null) { break }
				$bytes = [System.Convert]::FromBase64String($base64_line)
				$writer.write($bytes, 0, $bytes.Length)
			}
		}
		finally {
			$reader.Close()
		}
	}
}
finally {
	$writer.Close()
}
"#;

const CLEANUP: &str = r#"
$tmp_file_path = [System.IO.Path]::GetFullPath("@FROM@")
if (Test-Path $tmp_file_path) {
	Remove-Item $tmp_file_path -ErrorAction SilentlyContinue
}
"#;

/// A remote shell, closed when dropped.
struct Shell<'a> {
    on: &'a Winrm,
    id: String,
}

impl Shell<'_> {
    fn call(&self, action: &str, options: &[(&str, &str)], body: &str) -> Res<String> {
        self.on.send(&self.on.message(&format!("{SHELL}/{action}"), Some(&self.id), options, body))
    }

    fn run(&self, cmd: &str, say: Say) -> Res<i32> {
        // The marker that ends a CDATA section must not occur inside it.
        let cmd = cmd.replace("]]>", "]]]]><![CDATA[>");
        let r = self.call("Command", &[("WINRS_CONSOLEMODE_STDIN", "TRUE"), ("WINRS_SKIP_CMD_SHELL", "FALSE")], &format!("<rsp:CommandLine><rsp:Command><![CDATA[{cmd}]]></rsp:Command></rsp:CommandLine>"))?;
        let id = elements(&r, "CommandId").into_iter().next().map(|e| e.text).ok_or("the server did not name the new command")?;
        let done = self.follow(&id, say);
        let _ = self.call("Signal", &[], &format!("<rsp:Signal CommandId=\"{}\"><rsp:Code>{SHELL}/signal/terminate</rsp:Code></rsp:Signal>", escape(&id)));
        done
    }

    fn follow(&self, id: &str, say: Say) -> Res<i32> {
        let (mut out, mut err) = (Lines::default(), Lines::default());
        let body = format!("<rsp:Receive><rsp:DesiredStream CommandId=\"{}\">stdout stderr</rsp:DesiredStream></rsp:Receive>", escape(id));
        loop {
            if STOP.load(Ordering::Relaxed) {
                return Err(super::INTERRUPTED.into());
            }
            let r = match self.call("Receive", &[], &body) {
                // Nothing was printed for a while; the command still runs.
                Err(e) if e.contains("OperationTimeout") => continue,
                r => r?,
            };
            for e in elements(&r, "Stream") {
                let b = STANDARD.decode(e.text.split_whitespace().collect::<String>()).map_err(|e| format!("malformed output: {e}"))?;
                if e.attr("Name").as_deref() == Some("stderr") { err.feed(&b, say) } else { out.feed(&b, say) }
            }
            if elements(&r, "CommandState").iter().any(|e| e.attr("State").is_some_and(|s| s.ends_with("/CommandState/Done"))) {
                out.finish(say);
                err.finish(say);
                return Ok(elements(&r, "ExitCode").first().and_then(|e| e.text.trim().parse().ok()).unwrap_or(0));
            }
        }
    }
}

impl Drop for Shell<'_> {
    fn drop(&mut self) {
        let m = self.on.message("http://schemas.xmlsoap.org/ws/2004/09/transfer/Delete", Some(&self.id), &[], "");
        let _ = self.on.send(&m);
    }
}

// ---- just enough XML ----

fn escape(s: &str) -> String {
    s.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;").replace('"', "&quot;")
}

fn unescape(s: &str) -> String {
    s.replace("&lt;", "<").replace("&gt;", ">").replace("&quot;", "\"").replace("&apos;", "'").replace("&amp;", "&")
}

struct Element<'a> {
    tag: &'a str,
    text: String,
}

impl Element<'_> {
    fn attr(&self, name: &str) -> Option<String> {
        self.tag.match_indices(name).find_map(|(i, _)| {
            let rest = self.tag[i + name.len()..].trim_start().strip_prefix('=')?.trim_start();
            let q = rest.chars().next().filter(|c| matches!(c, '"' | '\''))?;
            let own = self.tag[..i].ends_with(|c: char| c.is_whitespace());
            own.then(|| rest[1..].split(q).next().map(unescape))?
        })
    }
}

/// Every element with this local name, along with its direct text.
fn elements<'a>(xml: &'a str, name: &str) -> Vec<Element<'a>> {
    let mut out = Vec::new();
    let mut rest = xml;
    while let Some(i) = rest.find('<') {
        rest = &rest[i + 1..];
        let Some(end) = rest.find('>') else { break };
        let (tag, after) = (&rest[..end], &rest[end + 1..]);
        rest = after;
        let full = tag.split(|c: char| c.is_whitespace() || c == '/').next().unwrap_or("");
        if full.rsplit(':').next() != Some(name) {
            continue;
        }
        let text = if tag.ends_with('/') { "" } else { after.split('<').next().unwrap_or("") };
        out.push(Element { tag, text: unescape(text) });
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn durations_are_iso() {
        assert_eq!(iso(Duration::from_secs(300)), "PT5M");
        assert_eq!(iso(Duration::from_secs(3661)), "PT1H1M1S");
    }

    #[test]
    fn reads_the_parts_of_an_answer() {
        let x = "<s:Envelope><rsp:Stream Name=\"stdout\" CommandId=\"1\">aGk=</rsp:Stream><rsp:Stream Name='stderr' End=\"true\"/><rsp:CommandState State=\"x/CommandState/Done\"><rsp:ExitCode>3</rsp:ExitCode></rsp:CommandState></s:Envelope>";
        let s = elements(x, "Stream");
        assert_eq!((s.len(), &*s[0].text, s[1].attr("Name").as_deref()), (2, "aGk=", Some("stderr")));
        assert_eq!(elements(x, "ExitCode")[0].text, "3");
        assert_eq!(elements(x, "CommandState")[0].attr("State").as_deref(), Some("x/CommandState/Done"));
    }
}
