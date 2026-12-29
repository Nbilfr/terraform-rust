//! Commands that describe modules, providers and functions.

use crate::cliconf::{Method, Via};
use crate::config::Config;
use crate::diag::{Diag, Diags};
use crate::json::Json;
use crate::provider::Provider;
use crate::registry::{self, Http, Lock, Package, ProviderAddr};
use crate::session::{Args, Session};
use crate::state::State;
use crate::ui::obj;
use crate::value::go_quote;
use crate::version::{Constraint, Version};
use crate::wire::{field, Field, Fields};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

// ---- modules ----

pub fn modules(s: &Session, a: &Args) -> Result<i32, Diags> {
    if !a.pos.is_empty() {
        return Err(crate::session::usage(Diag::error("Too many command line arguments", "Expected no positional arguments")));
    }
    let json = a.on("json", false);
    let listing = |modules: Vec<Json>, problems: &[Diag]| {
        let problems = problems.iter().map(crate::jsonout::diag).collect();
        obj(vec![("format_version", Json::str("1.1")), ("modules", Json::Arr(modules)), ("diagnostics", Json::Arr(problems))]).pretty(2)
    };
    let cfg = match s.config() {
        Ok(c) => c,
        Err(d) if json => {
            eprintln!("{}", listing(Vec::new(), &d));
            return Ok(1);
        }
        Err(d) => return Err(d),
    };
    let manifest = crate::modules::Manifest::read(&s.data);
    // Depth-first, each entry with its nesting level.
    fn walk(cfg: &Config, m: usize, depth: usize, out: &mut Vec<(usize, usize, String)>) {
        for (n, c) in &cfg.modules[m].calls {
            out.push((depth, m, n.to_string()));
            walk(cfg, c.child, depth + 1, out);
        }
    }
    let mut all = Vec::new();
    walk(&cfg, 0, 0, &mut all);
    let mut rows = Vec::new();
    for (depth, m, n) in &all {
        let c = &cfg.modules[*m].calls[&**n];
        let version = if c.version.is_some() { manifest.version(&cfg.modules[c.child].path) } else { None };
        rows.push((*depth, n.clone(), c.source.clone(), version, c.version.clone()));
    }
    if json {
        let list = rows.iter().map(|(_, n, src, v, _)| obj(vec![("key", Json::str(n)), ("source", Json::str(src)), ("version", Json::str(v.clone().unwrap_or_default()))])).collect();
        println!("{}", listing(list, &cfg.warnings));
        return Ok(0);
    }
    s.show(cfg.warnings.clone());
    if rows.is_empty() {
        println!("No modules found in configuration.");
        return Ok(0);
    }
    println!("\nModules declared by configuration:\n.");
    let mut open: Vec<bool> = Vec::new();
    for (i, (depth, n, src, v, want)) in rows.iter().enumerate() {
        let last = !rows[i + 1..].iter().take_while(|r| r.0 >= *depth).any(|r| r.0 == *depth);
        open.truncate(*depth);
        let pad: String = open.iter().map(|o| if *o { "│   " } else { "    " }).collect();
        let mut text = format!("{}[{src}]", go_quote(n));
        if let Some(v) = v {
            text += &format!(" {v}");
            if let Some(w) = want.as_ref().filter(|w| *w != v) {
                text += &format!(" ({w})");
            }
        }
        println!("{pad}{}── {text}", if last { "└" } else { "├" });
        open.push(!last);
    }
    println!();
    Ok(0)
}

// ---- metadata ----

pub fn metadata(s: &Session, a: &Args) -> Result<i32, Diags> {
    if a.pos.first().map(|p| &**p) != Some("functions") {
        eprintln!("Usage: terraform [global options] metadata <subcommand> [options] [args]\n\n  This command has subcommands for metadata related purposes.\n\nSubcommands:\n    functions    Show signatures and descriptions for the available functions");
        return Ok(1);
    }
    if !a.on("json", false) {
        s.show(vec![Diag::error("The -json flag is required", "The `terraform metadata functions` command requires the `-json` flag.")]);
        eprintln!();
        eprintln!("{}\n", crate::cli::help("metadata", Some("functions")).trim_matches('\n'));
        return Ok(1);
    }
    println!("{}", crate::diag::FUNCTIONS);
    Ok(0)
}

// ---- providers schema ----

/// Turns schema messages into the documented JSON one item at a time: a big
/// provider's schema would be costly to hold decoded all at once.
struct Export;

impl Export {
    fn kind(m: &[u8], n: u32) -> (&'static str, Json) {
        ("description_kind", Json::str(if field(m, n).is_some_and(|f| f.int() == 1) { "markdown" } else { "plain" }))
    }

    fn text(o: &mut Vec<(&'static str, Json)>, name: &'static str, m: &[u8], n: u32) {
        if let Some(t) = field(m, n).map(|f| f.str()).filter(|t| !t.is_empty()) {
            o.push((name, Json::str(t)));
        }
    }

    fn flags(o: &mut Vec<(&'static str, Json)>, m: &[u8], list: &[(&'static str, u32)]) {
        o.extend(list.iter().filter(|(_, n)| field(m, *n).is_some_and(|f| f.int() != 0)).map(|(k, _)| (*k, Json::Bool(true))));
    }

    fn ty(m: &[u8], n: u32) -> Option<Json> {
        field(m, n).filter(|f| !f.bytes().is_empty()).and_then(|f| Json::parse(f.str()).ok())
    }

    fn nesting(m: &[u8]) -> Json {
        Json::str(match field(m, 3).map_or(0, |f| f.int()) {
            1 => "single",
            2 => "list",
            3 => "set",
            4 => "map",
            5 => "group",
            _ => "invalid",
        })
    }

    fn named(m: &[u8], n: u32, f: impl Fn(&[u8]) -> Json) -> Json {
        let all: BTreeMap<String, Json> = Fields(m).filter(|(i, _)| *i == n).map(|(_, x)| (field(x.bytes(), 1).map_or(String::new(), |f| f.str().into()), f(x.bytes()))).collect();
        Json::Obj(all.into_iter().collect())
    }

    fn attr(m: &[u8]) -> Json {
        let mut o = Vec::new();
        if let Some(Field::Bytes(n)) = field(m, 10) {
            o.push(("nested_type", obj(vec![("attributes", Export::named(n, 1, Export::attr)), ("nesting_mode", Export::nesting(n))])));
        } else if let Some(t) = Export::ty(m, 2) {
            o.push(("type", t));
        }
        Export::text(&mut o, "description", m, 3);
        o.push(Export::kind(m, 8));
        Export::flags(&mut o, m, &[("deprecated", 9)]);
        // Protocol version 5 has the message where version 6 has a flag.
        let (message, flag) = if matches!(field(m, 11), Some(Field::Bytes(_))) || matches!(field(m, 10), Some(Field::Int(_))) { (11, 10) } else { (12, 11) };
        Export::text(&mut o, "deprecation_message", m, message);
        Export::flags(&mut o, m, &[("required", 4), ("optional", 5), ("computed", 6), ("sensitive", 7), ("write_only", flag)]);
        obj(o)
    }

    fn block(m: &[u8]) -> Json {
        let mut o = Vec::new();
        if field(m, 2).is_some() {
            o.push(("attributes", Export::named(m, 2, Export::attr)));
        }
        if field(m, 3).is_some() {
            o.push(("block_types", Export::named(m, 3, |b| {
                let mut o = vec![("nesting_mode", Export::nesting(b)), ("block", Export::block(field(b, 2).map_or(&[], |f| f.bytes())))];
                for (k, n) in [("min_items", 4), ("max_items", 5)] {
                    if let Some(i) = field(b, n).map(|f| f.int()).filter(|i| *i != 0) {
                        o.push((k, Json::int(i)));
                    }
                }
                obj(o)
            })));
        }
        Export::text(&mut o, "description", m, 4);
        o.push(Export::kind(m, 5));
        Export::flags(&mut o, m, &[("deprecated", 6)]);
        Export::text(&mut o, "deprecation_message", m, 7);
        obj(o)
    }

    fn schema(m: &[u8]) -> Json {
        obj(vec![("version", Json::int(field(m, 1).map_or(0, |f| f.int()))), ("block", Export::block(field(m, 2).map_or(&[], |f| f.bytes())))])
    }

    fn param(m: &[u8]) -> Json {
        let mut o = Vec::new();
        Export::text(&mut o, "name", m, 1);
        Export::text(&mut o, "description", m, 5);
        Export::flags(&mut o, m, &[("is_nullable", 3)]);
        o.extend(Export::ty(m, 2).map(|t| ("type", t)));
        obj(o)
    }

    fn function(m: &[u8]) -> Json {
        let mut o = Vec::new();
        Export::text(&mut o, "description", m, 5);
        Export::text(&mut o, "summary", m, 4);
        Export::text(&mut o, "deprecation_message", m, 7);
        o.extend(field(m, 3).and_then(|r| Export::ty(r.bytes(), 1)).map(|t| ("return_type", t)));
        let params: Vec<Json> = Fields(m).filter(|(n, _)| *n == 1).map(|(_, p)| Export::param(p.bytes())).collect();
        if !params.is_empty() {
            o.push(("parameters", Json::Arr(params)));
        }
        o.extend(field(m, 2).map(|p| ("variadic_parameter", Export::param(p.bytes()))));
        obj(o)
    }

    fn identity(m: &[u8]) -> Json {
        let attrs = Export::named(m, 2, |a| {
            let mut o: Vec<(&'static str, Json)> = Export::ty(a, 2).map(|t| ("type", t)).into_iter().collect();
            Export::text(&mut o, "description", a, 5);
            Export::flags(&mut o, a, &[("required_for_import", 3), ("optional_for_import", 4)]);
            obj(o)
        });
        obj(vec![("version", Json::int(field(m, 1).map_or(0, |f| f.int()))), ("attributes", attrs)])
    }

    /// A map field, whose entries hold a key and a value.
    fn map(m: &[u8], n: u32, f: impl Fn(&[u8]) -> Json) -> Option<Json> {
        field(m, n)?;
        Some(Export::named(m, n, |e| f(field(e, 2).map_or(&[], |x| x.bytes()))))
    }

    fn provider(m: &[u8], identities: Option<&[u8]>) -> Json {
        let mut o = Vec::new();
        o.extend(field(m, 1).map(|p| ("provider", Export::schema(p.bytes()))));
        for (k, n) in [("resource_schemas", 2), ("data_source_schemas", 3), ("ephemeral_resource_schemas", 8), ("list_resource_schemas", 9)] {
            o.extend(Export::map(m, n, Export::schema).map(|j| (k, j)));
        }
        o.extend(Export::map(m, 7, Export::function).map(|j| ("functions", j)));
        o.extend(identities.and_then(|i| Export::map(i, 1, Export::identity)).map(|j| ("resource_identity_schemas", j)));
        let action = |a: &[u8]| {
            let s = field(a, 1).map_or(&[][..], |f| f.bytes());
            obj(vec![("block", Export::block(field(s, 2).map_or(&[], |f| f.bytes())))])
        };
        o.extend(Export::map(m, 11, action).map(|j| ("action_schemas", j)));
        o.extend(Export::map(m, 10, Export::schema).map(|j| ("state_store_schemas", j)));
        obj(o)
    }
}

pub fn provider_schemas(s: &Session) -> Result<i32, Diags> {
    let cfg = s.config()?;
    let plugins = s.plugins(&cfg, &State::default())?;
    use std::io::Write;
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    let io = |e: std::io::Error| Diags::from(Diag::error("Failed to write provider schemas", e.to_string()));
    write!(out, "{{\"format_version\":\"1.0\"").map_err(io)?;
    let mut first = true;
    for a in cfg.requirements().keys() {
        let j = if a.is_builtin() {
            include_str!("data/builtin.json").to_string()
        } else {
            let fail = |m: String| Diag::error("Failed to load plugin schemas", format!("Error while loading schemas for plugin components: Failed to obtain provider schema: Could not load the schema for provider {a}: {m}."));
            let exe = plugins.get(a).ok_or_else(|| fail("the provider is not installed".into()))?;
            let (raw, ids) = Provider::export(a, exe).map_err(fail)?;
            Export::provider(&raw, ids.as_deref()).compact()
        };
        write!(out, "{}{}:{j}", if first { ",\"provider_schemas\":{" } else { "," }, Json::str(a.to_string()).compact()).map_err(io)?;
        first = false;
    }
    writeln!(out, "{}}}", if first { "" } else { "}" }).map_err(io)?;
    Ok(0)
}

// ---- providers lock and mirror ----

fn platforms(a: &Args) -> Result<Vec<(String, String)>, Diags> {
    let given: Vec<(String, String)> = a.all("platform").map(|p| match p.split_once('_') {
        Some((os, arch)) if [os, arch].iter().all(|x| !x.is_empty() && x.chars().all(|c| c.is_ascii_alphanumeric())) => Ok((os.to_string(), arch.to_string())),
        _ => Err(Diag::error("Invalid target platform", format!("The string {} given in the -platform option is not a valid target platform: must be two words separated by an underscore.", go_quote(p)))),
    }).collect::<Result<_, _>>()?;
    let (os, arch) = registry::platform();
    Ok(if given.is_empty() { vec![(os.into(), arch.into())] } else { given })
}

/// The `h1:` hash a package will have once unpacked.
fn package_hash(p: &Package) -> Result<String, String> {
    match p {
        Package::Zip(z) => registry::hash_zip(z),
        Package::Dir(d) => registry::hash_dir(d).map_err(|e| e.to_string()),
    }
}

fn choose(http: &Http, a: &ProviderAddr, c: &Constraint, lock: Option<&Lock>) -> Result<Version, Diag> {
    if let Some(l) = lock.filter(|l| c.allows(&l.version)) {
        return Ok(l.version.clone());
    }
    let fail = |e: String| Diag::error("Provider not available", format!("Failed to select a version of {}: {e}.", a.display()));
    let all = registry::versions(http, a).map_err(|e| fail(e.text(a)))?;
    registry::newest(&all, c).ok_or_else(|| fail(format!("no available releases match the given constraints {c}")))
}

pub fn lock(s: &Session, a: &Args) -> Result<i32, Diags> {
    let targets = platforms(a)?;
    let mut http = Http::new();
    match (a.get("fs-mirror"), a.get("net-mirror")) {
        (Some(_), Some(_)) => return Err(Diag::error("Invalid installation method options", "The -fs-mirror and -net-mirror command line options are mutually-exclusive.").into()),
        (Some(d), None) => http.methods = vec![Method::all(Via::Files(d.into()))],
        (None, Some(u)) if u.starts_with("https://") => http.methods = vec![Method::all(Via::Network(format!("{}/", u.trim_end_matches('/'))))],
        (None, Some(_)) => return Err(Diag::error("Invalid network mirror URL", "The -net-mirror option requires a valid https: URL as the mirror base URL.").into()),
        // Local mirrors may lack upstream checksums, so ask the origin.
        (None, None) => http.methods = vec![Method::all(Via::Direct)],
    }
    let cfg = s.config()?;
    let mut reqs = cfg.requirements();
    reqs.retain(|p, _| !p.is_builtin());
    if a.pos.len() > 1 {
        // Every one that is wrong is told, not only the first.
        let (mut want, mut bad) = (BTreeSet::new(), crate::diag::Diags::new());
        for p in &a.pos[1..] {
            match registry::typed(p) {
                Ok(p) if reqs.contains_key(&p) => {
                    want.insert(p);
                }
                Ok(p) => bad.push(Diag::error("Invalid provider argument", format!("The provider {p} is not required by the current configuration."))),
                Err(e) => {
                    let (summary, detail) = e.split_once(": ").unwrap_or(("Invalid provider argument", &e));
                    bad.push(Diag::error(summary, detail));
                }
            }
        }
        if !bad.is_empty() {
            return Err(bad);
        }
        reqs.retain(|p, _| want.contains(p));
    }
    let old = registry::read_locks(Path::new("."))?;
    let mut new = old.clone();
    let mut got: Vec<(ProviderAddr, String, Version, BTreeSet<String>, String)> = Vec::new();
    for (os, arch) in &targets {
        for (p, c) in &reqs {
            let v = choose(&http, p, c, old.get(p))?;
            println!("- Fetching {} {v} for {os}_{arch}...", p.display());
            let fail = |e: String| Diag::error("Could not retrieve providers for locking", format!("Terraform failed to fetch the requested providers for {os}_{arch} in order to calculate their checksums: {e}."));
            let (pkg, i) = registry::package(&http, p, &v, (os, arch)).map_err(fail)?;
            let h1 = package_hash(&pkg).map_err(fail)?;
            let auth = match i.auth.split_once(", key ID ") {
                Some((by, id)) => format!("{by}, key ID {}", crate::render::color(&format!("[reset][bold]{id}[reset]"), s.color)),
                None => i.auth.clone(),
            };
            println!("- Retrieved {} {v} for {os}_{arch} ({auth})", p.display());
            let mut hashes = i.hashes;
            hashes.insert(h1.clone());
            got.push((p.clone(), format!("{os}_{arch}"), v, hashes, h1));
        }
    }
    got.sort_by(|a, b| a.0.cmp(&b.0));
    for (p, plat, v, hashes, h1) in got {
        let before = old.get(&p).filter(|l| l.version == v);
        println!("- Obtained {} checksums for {plat}; {}", p.display(), match before {
            None => "This was a new provider and the checksums for this platform are now tracked in the lock file",
            Some(l) if !l.hashes.contains(&h1) || !hashes.is_subset(&l.hashes) => "Additional checksums for this platform are now tracked in the lock file",
            Some(_) => "All checksums for this platform were already tracked in the lock file",
        });
        let l = new.entry(p.clone()).or_insert_with(|| Lock { version: v.clone(), constraints: String::new(), hashes: BTreeSet::new() });
        if l.version != v {
            *l = Lock { version: v, constraints: String::new(), hashes: BTreeSet::new() };
        }
        l.constraints = reqs[&p].to_string();
        l.hashes.extend(hashes);
    }
    let say = |t: &str| println!("{}", crate::render::color(t, s.color));
    if new == old {
        say("\n[bold][green]Success![reset] [bold]Terraform has validated the lock file and found no need for changes.[reset]");
        return Ok(0);
    }
    registry::write_atomic(Path::new(registry::LOCK_FILE), registry::format_locks(&new).as_bytes()).map_err(|e| Diag::error("Failed to write dependency lock file", e.to_string()))?;
    say("\n[bold][green]Success![reset] [bold]Terraform has updated the lock file.[reset]");
    println!("\nReview the changes in .terraform.lock.hcl and then commit to your\nversion control system to retain the new checksums.\n");
    Ok(0)
}

pub fn mirror(s: &Session, a: &Args) -> Result<i32, Diags> {
    let [_, dir] = &a.pos[..] else {
        return Err(Diag::error("No output directory specified", "The providers mirror command requires an output directory as a command-line argument.").into());
    };
    let targets = platforms(a)?;
    let mut http = Http::new();
    http.methods = vec![Method::all(Via::Direct)];
    let cfg = s.config()?;
    let locks = registry::read_locks(Path::new("."))?;
    for (p, c) in cfg.requirements() {
        if p.is_builtin() {
            println!("- Skipping {} because it is built in to Terraform CLI", p.display());
            continue;
        }
        println!("- Mirroring {}...", p.display());
        let v = choose(&http, &p, &c, locks.get(&p).filter(|_| a.on("lock-file", true)))?;
        println!("  - Selected v{v} {}", if locks.get(&p).is_some_and(|l| l.version == v) { "to match dependency lock file".into() } else if c.to_string().is_empty() { "with no constraints".to_string() } else { format!("to meet constraints {c}") });
        let base = Path::new(dir).join(p.host.replace(':', "_")).join(&p.namespace).join(&p.name);
        let io = |e: String| Diag::error("Cannot update provider mirror", format!("Failed to place {p} package into mirror directory: {e}."));
        std::fs::create_dir_all(&base).map_err(|e| io(e.to_string()))?;
        for (os, arch) in &targets {
            println!("  - Downloading package for {os}_{arch}...");
            let fail = |e: String| Diag::error("Provider release not available", format!("Failed to download {p} v{v} for {os}_{arch}: {e}."));
            let (pkg, i) = registry::package(&http, &p, &v, (os, arch)).map_err(fail)?;
            println!("  - Package authenticated: {}", i.auth);
            let Package::Zip(z) = pkg else { return Err(fail("the package is not an archive".into()).into()) };
            registry::write_atomic(&base.join(registry::packed_name(&p, &v, (os, arch))), &z).map_err(|e| io(e.to_string()))?;
        }
        index(&base, &p).map_err(|e| Diag::error("Failed to update indexes", format!("Failed to write an updated JSON index for {p}: {e}.")))?;
    }
    Ok(0)
}

/// Writes the files that let a mirror directory be served over HTTPS.
fn index(base: &Path, p: &ProviderAddr) -> Result<(), String> {
    let prefix = format!("terraform-provider-{}_", p.name);
    let mut all: BTreeMap<String, Vec<(String, Json)>> = BTreeMap::new();
    let mut names: Vec<String> = std::fs::read_dir(base).map_err(|e| e.to_string())?.flatten().map(|e| e.file_name().to_string_lossy().into_owned()).collect();
    names.sort();
    for n in names {
        let Some(r) = n.strip_prefix(&prefix).and_then(|r| r.strip_suffix(".zip")) else { continue };
        let mut parts = r.rsplitn(3, '_');
        let (Some(arch), Some(os), Some(v)) = (parts.next(), parts.next(), parts.next()) else { continue };
        let data = std::fs::read(base.join(&n)).map_err(|e| e.to_string())?;
        let e = obj(vec![("hashes", Json::Arr(vec![Json::str(registry::hash_zip(&data)?)])), ("url", Json::str(&n))]);
        all.entry(v.to_string()).or_default().push((format!("{os}_{arch}"), e));
    }
    let write = |name: String, j: Json| registry::write_atomic(&base.join(name), j.pretty(2).as_bytes()).map_err(|e| e.to_string());
    write("index.json".into(), obj(vec![("versions", Json::Obj(all.keys().map(|v| (v.clone(), Json::Obj(Vec::new()))).collect()))]))?;
    all.into_iter().try_for_each(|(v, a)| write(format!("{v}.json"), obj(vec![("archives", Json::Obj(a))])))
}
