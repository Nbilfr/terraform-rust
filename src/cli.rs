//! The command line: finding the command and running the main workflow.

use crate::apply::{self, Counts, Persist};
use crate::config::{self, Config};
use crate::core::{lock, Change, Core, Opts, STOP};
use crate::diag::{has_errors, Diag, Diags};
use crate::json::Json;
use crate::modules::Installer;
use crate::plan::{self, OutputChange};
use crate::planfile;
use crate::registry::{self, Http, Lock, Locks, ProviderAddr, LOCK_FILE};
use crate::session::{duration, state_providers, usage as misuse, Origin, Access, Args, Locking, Session, HINT, OLDER};
use crate::state::{Addr, State, Target};
use crate::value::{go_quote, Str, Value};
use crate::version::{Constraint, Version};
use crate::view::{output_values, rule, View};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};

const COMMANDS: &[(&str, &str)] = &[
    ("init", "Prepare your working directory for other commands"),
    ("validate", "Check whether the configuration is valid"),
    ("plan", "Show changes required by the current configuration"),
    ("apply", "Create or update infrastructure"),
    ("destroy", "Destroy previously-created infrastructure"),
    ("console", "Try Terraform expressions at an interactive command prompt"),
    ("fmt", "Reformat your configuration in the standard style"),
    ("force-unlock", "Release a stuck lock on the current workspace"),
    ("get", "Install or upgrade remote Terraform modules"),
    ("graph", "Generate a Graphviz graph of the steps in an operation"),
    ("import", "Associate existing infrastructure with a Terraform resource"),
    ("login", "Obtain and save credentials for a remote host"),
    ("logout", "Remove locally-stored credentials for a remote host"),
    ("metadata", "Metadata related commands"),
    ("modules", "Show all declared modules in a working directory"),
    ("output", "Show output values from your root module"),
    ("providers", "Show the providers required for this configuration"),
    ("query", "Search and list remote infrastructure with Terraform"),
    ("refresh", "Update the state to match remote systems"),
    ("show", "Show the current state or a saved plan"),
    ("stacks", "Manage HCP Terraform stack operations"),
    ("state", "Advanced state management"),
    ("taint", "Mark a resource instance as not fully functional"),
    ("test", "Execute integration tests for Terraform modules"),
    ("untaint", "Remove the 'tainted' state from a resource instance"),
    ("version", "Show the current Terraform version"),
    ("workspace", "Workspace management"),
];

/// Commands that write problems the older way.
const OLD_STYLE: &[&str] = &["import", "metadata"];

/// Reports flags that could not be read. Upstream goes on to check the
/// arguments that were left, so their complaints follow.
fn misparsed(cmd: &str, args: &[String], e: String) {
    let name = e.rsplit_once(": -").map_or("", |x| x.1);
    let at = args.iter().position(|a| a.starts_with('-') && a.trim_start_matches('-').split('=').next() == Some(name)).unwrap_or(args.len());
    let (before, rest) = (&args[..at], &args[(at + 1).min(args.len())..]);
    let asked = |f: &str| before.iter().any(|a| a.trim_start_matches('-') == f && a.starts_with('-'));
    let sub = args.iter().find(|a| !a.starts_with('-')).map_or("", |a| &**a);
    let (json, plain, left) = (asked("json"), args.iter().any(|a| a == "-no-color" || a == "--no-color"), rest.len());

    let name_wanted = ("Expected a single argument: NAME.", String::new());
    let needed = |d: &str| ("Required argument missing", d.to_string());
    let chdir = |d: &str| ("Too many command line arguments", d.to_string());
    let more = match (cmd, sub) {
        ("providers", "mirror") => (left == 0).then(|| ("No output directory specified", "The providers mirror command requires an output directory as a command-line argument.".to_string())),
        ("providers", "schema") => (!json).then(|| ("The -json flag is required", "The `terraform providers schema` command requires the `-json` flag.".to_string())),
        ("providers", "") => (left > 0).then(|| chdir("Did you mean to use -chdir?")),
        ("get", _) => (left > 0).then(|| chdir("Expected no positional arguments. Did you mean to use -chdir?")),
        ("import", _) => (left != 2).then(|| ("Wrong number of arguments", "The import command expects two arguments: ADDR and ID.".to_string())),
        ("metadata", _) => (!json).then(|| ("The -json flag is required", "The `terraform metadata functions` command requires the `-json` flag.\n".to_string())),
        ("taint" | "untaint", _) => (left != 1).then(|| needed(&format!("The {cmd} command expects exactly one argument: the address of the resource to {cmd}."))),
        ("force-unlock", _) => (left != 1).then(|| ("Invalid number of arguments", "Expected a single argument: LOCK_ID".to_string())),
        ("workspace" | "env", "new") => (left != 1).then_some(name_wanted),
        ("workspace" | "env", "select" | "delete") => (left == 0).then_some(name_wanted),
        ("state", "rm") => (left < 1).then(|| needed("At least one address is required.")),
        ("state", "mv") => (left != 2).then(|| needed("Exactly two arguments expected: the source and destination addresses.")),
        ("state", "show") => (left != 1).then(|| needed("Exactly one argument expected: the address of a resource instance to show.")),
        ("state", "push") => (left != 1).then(|| needed("Exactly one argument expected: the path to a Terraform state file.")),
        ("state", "replace-provider") => (left != 2).then(|| needed("Exactly two arguments expected: the from and to provider addresses.")),
        ("state", "identities") => (!json).then(|| ("Missing required -json flag", "The `terraform state identities` command requires the `-json` flag.".to_string())),
        _ => None,
    };
    let mut d = vec![Diag::error("Failed to parse command-line flags", e)];
    d.extend(more.map(|(summary, detail)| Diag::error(summary, detail)));

    let problems = || Json::Arr(d.iter().map(crate::jsonout::diag).collect());
    let object = |f: Vec<(&str, Json)>| Json::Obj(f.into_iter().map(|(k, v)| (k.to_string(), v)).collect()).pretty(2);
    if json {
        match (cmd, sub) {
            ("validate", _) => return println!("{}", object(vec![("format_version", Json::str("1.0")), ("valid", Json::Bool(false)), ("error_count", Json::int(d.len() as i64)), ("warning_count", Json::int(0)), ("diagnostics", problems())])),
            ("workspace", "list") => return println!("{}", object(vec![("format_version", Json::str("1.0")), ("workspaces", Json::Arr(Vec::new())), ("diagnostics", problems())])),
            ("state", "identities") => return eprintln!("{}", object(vec![("format_version", Json::str("1.0")), ("identities", Json::Obj(Vec::new())), ("diagnostics", problems())])),
            ("version", _) => return println!("{}", object(vec![("format_version", Json::str("1.1")), ("terraform_version", Json::str("")), ("platform", Json::str("")), ("provider_selections", Json::Obj(Vec::new())), ("terraform_outdated", Json::Bool(false)), ("diagnostics", problems())])),
            ("init" | "plan" | "apply" | "destroy" | "refresh" | "query", _) => {
                crate::ui::start();
                return d.iter().for_each(crate::ui::diag);
            }
            _ => {}
        }
    }
    // These two read their arguments again, which turns colour back on.
    let color = !plain || cmd == "modules" || (cmd == "state" && sub == "mv");
    let width = crate::term::columns().unwrap_or(78);
    for d in &d {
        let t = crate::diag::render(d, color, width);
        match OLD_STYLE.contains(&cmd) {
            true if color => eprintln!("\x1b[31m{t}\x1b[0m\x1b[0m"),
            true => eprintln!("{t}"),
            false => eprint!("{t}"),
        }
    }
    if hints(cmd, args) {
        let cmd = match (cmd, sub) {
            ("state", _) => "state show",
            ("test", "cleanup") => "test cleanup",
            _ => cmd,
        };
        eprintln!("\nFor more help on using this command, run:\n  terraform {cmd} -help");
    }
    let usage = match (cmd, sub) {
        ("import", _) => Some(help("import", None)),
        ("metadata", _) if !json => Some(help("metadata", Some("functions"))),
        ("workspace", "new") => Some(help("workspace", Some("new"))),
        _ => None,
    };
    if let Some(u) = usage {
        match cmd {
            "metadata" => eprintln!("{}\n", u.trim_matches('\n')),
            _ => eprintln!("{}", u.trim_end_matches('\n')),
        }
    }
}

/// Whether a command points at its own help after a misuse.
fn hints(cmd: &str, args: &[String]) -> bool {
    match cmd {
        "validate" | "plan" | "apply" | "destroy" | "refresh" | "output" | "show" | "modules" | "test" | "query" => true,
        "state" => args.iter().find(|a| !a.starts_with('-')).is_some_and(|a| a == "show"),
        _ => false,
    }
}

const VARS: &str = "var= var-file=";
const STATE: &str = "state= state-out= backup= lock lock-timeout=";
const PLAN: &str = "destroy refresh refresh-only target= exclude= replace= invoke= parallelism= input compact-warnings json minimal-refresh concise allow-destroy=";

fn usage() -> String {
    let list = |c: &[(&str, &str)]| c.iter().map(|(n, d)| format!("  {n:<12}  {d}\n")).collect::<String>();
    format!("Usage: terraform [global options] <subcommand> [args]\n\nThe available commands for execution are listed below.\nThe primary workflow commands are given first, followed by\nless common or more advanced commands.\n\nMain commands:\n{}\nAll other commands:\n{}\nGlobal options (use these before the subcommand, if any):\n  -chdir=DIR    Switch to a different working directory before executing the\n                given subcommand.\n  -help         Show this help output or the help for a specified subcommand.\n  -version      An alias for the \"version\" subcommand.\n", list(&COMMANDS[..5]), list(&COMMANDS[5..]))
}

/// Help for a command, or for one of its subcommands if there is such a one.
pub fn help(cmd: &str, sub: Option<&str>) -> String {
    // `env` is the old name of `workspace`.
    if cmd == "env" && sub.is_none_or(|s| !matches!(s, "list" | "select" | "new" | "delete")) {
        // The old name has no `show`.
        return help("workspace", None).lines().filter(|l| !l.trim_start().starts_with("show ")).map(|l| format!("{l}\n")).collect();
    }
    let cmd = if cmd == "env" { "workspace" } else { cmd };
    let all = include_str!("data/help.txt");
    let find = |name: &str| all.split('\u{1}').find_map(|s| s.split_once('\n').filter(|(n, _)| *n == name)).map(|(_, t)| t);
    let text = sub.and_then(|s| find(&format!("{cmd} {s}"))).or_else(|| find(cmd));
    match text {
        Some(t) => t.replace('\u{2}', &crate::cliconf::credentials_file().unwrap_or_default().to_string_lossy()),
        None => usage(),
    }
}

pub fn main() -> i32 {
    crate::term::init();
    let start = std::env::current_dir().unwrap_or_default();
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let env_args = |k: &str| std::env::var(k).ok().map(|v| split_words(&v)).unwrap_or_default();
    // With no command to follow, extra arguments stand on their own.
    if args.iter().all(|a| a.starts_with('-')) {
        args.extend(env_args("TF_CLI_ARGS"));
    }
    let mut merged = !args.iter().any(|a| !a.starts_with('-'));
    while let Some(a) = args.first().filter(|a| a.starts_with('-')).cloned() {
        args.remove(0);
        match a.trim_start_matches('-') {
            "help" | "h" => {
                match args.first() {
                    Some(c) => print!("{}", help(c, args.get(1).map(|a| &**a))),
                    None => println!("{}", usage().trim_end()),
                }
                return 0;
            }
            "version" | "v" => args.insert(0, "version".into()),
            x => match x.strip_prefix("chdir=") {
                Some(d) => {
                    if let Err(e) = std::env::set_current_dir(d) {
                        eprintln!("Error handling -chdir option: {e}");
                        return 1;
                    }
                }
                None => {
                    eprintln!("Unknown global option {a}.\n\n{}", usage());
                    return 1;
                }
            },
        }
        if args.first().is_some_and(|a| a == "version") {
            break;
        }
    }
    let Some(cmd) = (!args.is_empty()).then(|| args.remove(0)) else {
        println!("{}", usage().trim_end());
        return 127;
    };
    // Extra arguments go right after the command, or its subcommand, and those
    // for this command in particular ahead of those for every command.
    let nested: &[&str] = match cmd.as_str() {
        "state" => &["identities", "list", "migrate", "mv", "pull", "push", "replace-provider", "rm", "show"],
        "workspace" | "env" => &["delete", "list", "new", "select", "show"],
        "providers" => &["lock", "mirror", "schema"],
        "metadata" => &["functions"],
        "test" => &["cleanup"],
        _ => &[],
    };
    let sub = args.first().filter(|a| nested.contains(&a.as_str())).cloned();
    let at = usize::from(sub.is_some());
    let full = sub.map_or_else(|| cmd.clone(), |s| format!("{cmd} {s}"));
    if !std::mem::replace(&mut merged, true) {
        args.splice(at..at, env_args("TF_CLI_ARGS"));
    }
    args.splice(at..at, env_args(&format!("TF_CLI_ARGS_{}", full.replace(['-', ' '], "_"))));
    if args.iter().any(|a| matches!(&**a, "-help" | "--help" | "-h")) {
        // Only the plugin knows its commands.
        if cmd == "stacks" {
            crate::with_big_stack(|| crate::cliconf::load(&start));
            let all: Vec<String> = std::env::args().skip(1).filter(|a| a != "stacks" && a != "-no-color").collect();
            let mut s = Session::new(&Default::default());
            s.color &= !args.iter().any(|a| a == "-no-color");
            println!("{}", crate::pluginshared::stacks_help(&s, &all));
            return 0;
        }
        print!("{}", help(&cmd, args.iter().find(|a| !a.starts_with('-')).map(|a| &**a)));
        return 0;
    }
    let (files, sources) = crate::with_big_stack(|| crate::cliconf::load(&start));
    // Told, and then carried on with: the defaults are still reasonable.
    for (what, who, list) in [("CLI", "Terraform", files), ("provider_installation", "Terraform's provider installer", sources)] {
        if list.is_empty() {
            continue;
        }
        eprintln!("There are some problems with the {what} configuration:");
        // Nothing but a summary leaves one empty line, not two.
        list.iter().for_each(|d| eprintln!("{}", crate::diag::framed(d, 78).replace("│\n│\n╵", "│\n╵")));
        if has_errors(&list) {
            eprintln!("As a result of the above problems, {who} may not behave as intended.\n\n");
        }
    }
    crate::log::event(crate::log::Level::Info, || format!("Terraform version: {} dev", config::VERSION));
    crate::log::event(crate::log::Level::Info, || {
        // Values of variables are often secrets.
        let mut hide = false;
        let shown = args.iter().map(|a| {
            let next = matches!(a.trim_start_matches('-'), "var" | "backend-config");
            let name = a.trim_start_matches('-').split('=').next().filter(|n| matches!(*n, "var" | "backend-config") && a.starts_with('-') && !next);
            let out = match name {
                _ if std::mem::replace(&mut hide, next) => "(hidden)".to_string(),
                Some(n) => format!("-{n}=(hidden)"),
                None => a.clone(),
            };
            go_quote(&out)
        }).collect::<Vec<_>>();
        format!("CLI command: {cmd} [{}]", shown.join(" "))
    });
    let code = crate::with_big_stack(|| run(&cmd, &args));
    if code != 0 {
        crate::log::crashes().iter().for_each(|c| eprintln!("{c}"));
    }
    crate::log::event(crate::log::Level::Debug, || format!("exiting with status {code}"));
    code
}

/// Splits like a shell would, for options given through the environment.
fn split_words(s: &str) -> Vec<String> {
    let (mut out, mut cur, mut quote) = (Vec::new(), None::<String>, None);
    let mut it = s.chars();
    while let Some(c) = it.next() {
        match (quote, c) {
            (Some(q), c) if c == q => quote = None,
            (None, '\'' | '"') => {
                quote = Some(c);
                cur.get_or_insert_default();
            }
            (Some('"') | None, '\\') if !cfg!(windows) => cur.get_or_insert_default().extend(it.next()),
            (None, c) if c.is_whitespace() => out.extend(cur.take()),
            _ => cur.get_or_insert_default().push(c),
        }
    }
    out.extend(cur);
    out
}

fn run(cmd: &str, args: &[String]) -> i32 {
    if cmd == "rpcapi" {
        return crate::rpcapi::run(args);
    }
    let spec = |s: &str| format!("{s} {VARS} {STATE} {PLAN}");
    // The words of a subcommand come before its options. A command that only
    // has subcommands explains itself when given none it knows.
    let first = args.first().map_or("", |a| a.as_str());
    let words = usize::from(match cmd {
        "state" => matches!(first, "identities" | "list" | "mv" | "pull" | "push" | "replace-provider" | "rm" | "show") || cfg!(feature = "experiments") && first == "migrate",
        "workspace" | "env" => matches!(first, "delete" | "list" | "new" | "select" | "show"),
        "providers" => matches!(first, "lock" | "mirror" | "schema"),
        "metadata" => first == "functions",
        "test" => first == "cleanup",
        _ => false,
    });
    let kept: Vec<String>;
    let args = if words == 0 && matches!(cmd, "state" | "workspace" | "env" | "metadata") {
        kept = args.iter().filter(|a| *a == "-no-color").cloned().collect();
        &kept[..]
    } else {
        args
    };
    let parse = |args: &[String], spec: &str| Args::parse_after(words, args, spec);
    let parsed = match cmd {
        "init" => parse(args, "backend backend-config= get upgrade lockfile= migrate-state reconfigure force-copy input lock lock-timeout= compact-warnings from-module= test-directory= json var= var-file= plugin-dir= policies= ignore-remote-version enable-pluggable-state-storage-experiment state-provider-lock-file="),
        "test" => parse(args, "filter= json junit-xml= parallelism= run-parallelism= test-directory= verbose var= var-file= cloud-run= repair compact-warnings allow-deferral"),
        "query" => parse(args, "json generate-config-out= policies= var= var-file="),
        "validate" => parse(args, "query json no-tests test-directory= var= var-file= compact-warnings"),
        "plan" => parse(args, &spec("out= detailed-exitcode generate-config-out= policies= allow-deferral")),
        "apply" | "destroy" => parse(args, &spec("auto-approve force policies= allow-deferral")),
        "refresh" => parse(args, &spec("auto-approve force allow-deferral")),
        "fmt" => parse(args, "list write diff check recursive"),
        "output" => parse(args, "json raw state="),
        "show" => parse(args, "json var= var-file="),
        "graph" => parse(args, "type= plan= draw-cycles format= module-depth= verbose var= var-file= compact-warnings"),
        "get" => parse(args, "update test-directory= var= var-file= compact-warnings"),
        "version" => parse(args, "json compact-warnings"),
        "console" => parse(args, "state= plan var= var-file= input compact-warnings scope= target="),
        "providers" => parse(args, match args.iter().find(|x| !x.starts_with('-')).map(|x| &**x) {
            Some("lock") => "compact-warnings platform= fs-mirror= net-mirror= enable-plugin-cache test-directory= var= var-file=",
            Some("mirror") => "compact-warnings platform= lock-file var= var-file=",
            Some("schema") => "compact-warnings json var= var-file=",
            _ => "compact-warnings test-directory= var= var-file=",
        }),
        "login" | "logout" => parse(args, "compact-warnings input"),
        "metadata" => parse(args, "json"),
        "modules" => parse(args, "json var= var-file="),
        // Each subcommand knows its own flags.
        "state" => parse(args, match args.iter().find(|x| !x.starts_with('-')).map(|x| &**x) {
            Some("list") => "compact-warnings state= id=",
            Some("identities") => "compact-warnings state= id= json",
            Some("show") => "compact-warnings state= json",
            Some("mv") => "compact-warnings dry-run backup= backup-out= lock lock-timeout= state= state-out= ignore-remote-version var= var-file=",
            Some("rm") => "compact-warnings dry-run backup= lock lock-timeout= state= ignore-remote-version var= var-file=",
            Some("push") => "compact-warnings force lock lock-timeout= ignore-remote-version var= var-file=",
            Some("pull") => "compact-warnings var= var-file=",
            Some("replace-provider") => "compact-warnings auto-approve backup= lock lock-timeout= state= ignore-remote-version var= var-file=",
            Some("migrate") if cfg!(feature = "experiments") => "source-provider-lock-file= destination-provider-lock-file= upgrade input force-copy json",
            _ => "",
        }),
        "taint" | "untaint" => parse(args, "allow-missing state= state-out= backup= lock lock-timeout= ignore-remote-version var= var-file= compact-warnings"),
        "import" => parse(args, "config= allow-missing-config ignore-remote-version input parallelism= state= state-out= backup= lock lock-timeout= var= var-file="),
        "force-unlock" => parse(args, "force"),
        "workspace" | "env" => parse(args, match args.iter().find(|x| !x.starts_with('-')).map(|x| &**x) {
            Some("list") => "compact-warnings json",
            Some("new") => "compact-warnings lock lock-timeout= state=",
            Some("select") => "compact-warnings or-create",
            Some("delete") => "compact-warnings force lock lock-timeout=",
            _ => "compact-warnings",
        }),
        // Everything after the command name belongs to the plugin.
        // Only experimental builds offer this, as upstream.
        "cloud" if cfg!(feature = "experiments") => {
            let rest: Vec<String> = args.iter().filter(|a| *a != "-no-color").cloned().collect();
            let mut s = Session::new(&Default::default());
            s.color = rest.len() == args.len() && s.color;
            return crate::pluginshared::run(&s, &rest);
        }
        "stacks" => {
            let rest: Vec<String> = args.iter().filter(|a| *a != "-no-color").cloned().collect();
            let mut s = Session::new(&Default::default());
            s.color = rest.len() == args.len() && s.color;
            return crate::pluginshared::stacks(&s, &rest, &mut std::io::stdout(), &mut std::io::stderr());
        }
        "push" => {
            let d = Diag::error("Command \"terraform push\" is no longer supported", "This command was used to push configuration to Terraform Enterprise legacy (v1), which has now reached end-of-life. To push configuration to Terraform Enterprise v2, use its REST API. Contact Terraform Enterprise support for more information.");
            eprintln!("{}", crate::diag::framed(&d, crate::term::columns().unwrap_or(78)));
            return 1;
        }
        _ => {
            let near = COMMANDS.iter().map(|(n, _)| *n);
            eprintln!("Terraform has no command named {}.{}\n\nTo see all of Terraform's top-level commands, run:\n  terraform -help\n", go_quote(cmd), crate::decode::suggest(cmd, near));
            return 1;
        }
    };
    let a = match parsed {
        Ok(a) => a,
        Err(e) => {
            misparsed(cmd, args, e);
            return 1;
        }
    };
    if cmd == "init" && !cfg!(feature = "experiments") {
        let storage = a.on("enable-pluggable-state-storage-experiment", false);
        let lock_file = a.get("state-provider-lock-file").is_some();
        let mut d = Vec::new();
        if storage {
            d.push(Diag::error("Cannot use -enable-pluggable-state-storage-experiment flag without experiments enabled", "Terraform cannot use the -enable-pluggable-state-storage-experiment flag (or TF_ENABLE_PLUGGABLE_STATE_STORAGE environment variable) unless experiments are enabled."));
        }
        if lock_file {
            d.push(Diag::error("Cannot use -state-provider-lock-file flag without experiments enabled", "Terraform cannot use the -state-provider-lock-file flag unless experiments are enabled."));
            if !storage {
                d.push(Diag::error("Cannot use -state-provider-lock-file flag unless the pluggable state storage experiment is enabled", "Terraform cannot use the -state-provider-lock-file flag unless the pluggable state storage experiment is enabled. Add the -enable-pluggable-state-storage-experiment flag to your command."));
            }
        }
        if !d.is_empty() {
            eprint!("{}", d.iter().map(|d| crate::diag::render(d, !a.on("no-color", false), crate::term::columns().unwrap_or(78))).collect::<String>());
            return 1;
        }
    }
    let mut s = Session::new(&a);
    // `state mv` reads the arguments a second time, which turns colour back on.
    s.color |= cmd == "state" && a.pos.first().is_some_and(|p| p == "mv");
    // The `state` subcommands report problems the way newer commands do.
    let newer = cmd == "state" && !a.pos.is_empty();
    OLDER.store(OLD_STYLE.contains(&cmd) && !newer, Ordering::Relaxed);
    if matches!(cmd, "init" | "plan" | "apply" | "destroy" | "refresh" | "test" | "query") && a.on("json", false)
        || cfg!(feature = "experiments") && cmd == "state" && a.pos.first().is_some_and(|p| p == "migrate") && a.on("json", false)
    {
        s.input = false;
        crate::ui::start();
    }
    if matches!(cmd, "validate" | "plan" | "apply" | "destroy" | "refresh" | "query") && !(cmd == "validate" && a.on("json", false)) {
        s.show(crate::cliconf::get().override_warning().into_iter().collect());
    }
    // Deferred changes are an experiment, which this build does not carry.
    if matches!(cmd, "plan" | "apply" | "destroy" | "refresh" | "test") && a.on("allow-deferral", false) {
        s.show(vec![Diag::error("Failed to parse command-line flags", "The -allow-deferral flag is only valid in experimental builds of Terraform.")]);
        return 1;
    }
    if matches!(cmd, "plan" | "apply" | "destroy" | "refresh") && a.get("state").is_some_and(|p| !p.is_empty()) {
        s.show(vec![Diag::warning("Deprecated flag: -state", "Use the \"path\" attribute within the \"local\" backend to specify a file for state storage")]);
    }
    if matches!(cmd, "init" | "plan" | "apply" | "destroy") {
        if let Err(d) = crate::session::policy_paths(&a, false) {
            s.show(d);
            eprintln!("\nFor more help on using this command, run:\n  terraform {cmd} -help");
            return 1;
        }
    }
    if matches!(cmd, "plan" | "apply" | "destroy") {
        let paths: Vec<&str> = a.all("policies").collect();
        if !paths.is_empty() {
            crate::policy::start(&paths, entitlement(&s), s.color, s.width, &s.data);
            // The plan `apply` makes for itself is not judged.
            crate::policy::hold(matches!(cmd, "apply" | "destroy") && a.pos.is_empty());
        }
    }
    let r = match cmd {
        "init" => init(&s, &a),
        "get" => get(&s, &a),
        "test" => crate::testing::run(&s, &a),
        "query" => crate::query::run(&s, &a),
        "validate" => crate::commands::validate(&s, &a),
        "plan" => plan_cmd(&s, &a),
        "apply" => {
            let destroy = a.on("destroy", false);
            let mut a = a;
            a.flags.push(("apply-command".into(), "true".into()));
            apply_cmd(&s, &a, destroy)
        }
        "destroy" => apply_cmd(&s, &a, true),
        "refresh" => refresh(&s, &a),
        "version" => version(&s, &a),
        c => crate::commands::run(c, &s, &a),
    };
    crate::policy::stop();
    r.unwrap_or_else(|d| {
        s.show(d);
        if HINT.load(Ordering::Relaxed) && hints(cmd, args) && !crate::ui::json() {
            let cmd = if cmd == "state" { "state show" } else { cmd };
            eprintln!("\nFor more help on using this command, run:\n  terraform {cmd} -help");
        }
        1
    })
}

pub(crate) fn say(s: &Session, t: &str) {
    println!("{}", crate::render::color(t, s.color));
}

/// One step of `init`, identified by a code in machine-readable output.
pub fn step(s: &Session, t: &str, code: &str) {
    if crate::ui::json() {
        crate::ui::init(crate::render::color(t, false).trim(), code);
    } else {
        say(s, t);
    }
}

/// A plain progress line of `init`.
fn line(t: &str) {
    if crate::ui::json() { crate::ui::log(t) } else { println!("{t}") }
}

/// A message worded one way for people and another for machines.
fn tell(human: &str, machine: &str) {
    if crate::ui::json() { crate::ui::log(machine) } else { println!("{human}") }
}

fn version(s: &Session, a: &Args) -> Result<i32, Diags> {
    let (os, arch) = registry::platform();
    let locks = registry::read_locks(Path::new(".")).unwrap_or_default();
    if a.on("json", false) {
        let sel = locks.iter().map(|(p, l)| (p.to_string(), Json::str(l.version.to_string()))).collect();
        let j = Json::Obj(vec![
            ("format_version".into(), Json::str("1.1")),
            ("terraform_version".into(), Json::str(config::VERSION_FULL)), ("platform".into(), Json::str(format!("{os}_{arch}"))),
            ("provider_selections".into(), Json::Obj(sel)), ("terraform_outdated".into(), Json::Bool(false)),
            ("diagnostics".into(), Json::Arr(Vec::new())),
        ]);
        println!("{}", j.pretty(2));
        return Ok(0);
    }
    let mut out = format!("Terraform v{}\non {os}_{arch}\n", config::VERSION_FULL);
    for (p, l) in &locks {
        out.push_str(&format!("+ provider {p} v{}\n", l.version));
    }
    say(s, &out);
    Ok(0)
}

// ---- init ----

/// Installs modules, including those that only tests use. The second result
/// holds the latter.
fn load_installing(s: &Session, a: &Args, http: &Http, upgrade: bool) -> Result<(Config, Config), Diags> {
    let out = |l: &str| line(l);
    let mut i = Installer::new(&s.data, http, upgrade, &out);
    let dir = crate::testing::directory(a)?;
    let r = config::load(Path::new("."), &mut i, &|m| s.constants(m)).and_then(|cfg| {
        let (files, _) = crate::suite::load(&dir)?;
        let more = crate::testing::alternates(&files, &mut i, &s.raw_vars()?)?;
        Ok((cfg, Config { modules: more.into_values().flat_map(|c| c.modules).collect(), warnings: Vec::new() }))
    });
    // What is broken was not installed, so it must not be recorded either.
    if r.is_ok() {
        i.save().map_err(|e| Diag::error("Failed to update module manifest", e))?;
    }
    r
}

fn get(s: &Session, a: &Args) -> Result<i32, Diags> {
    if !a.pos.is_empty() {
        return Err(Diag::error("Too many command line arguments", "Expected no positional arguments. Did you mean to use -chdir?").into());
    }
    let (c, _) = load_installing(s, a, &Http::new(), a.on("update", false))?;
    s.show(c.warnings);
    Ok(0)
}

/// The only directories to look for providers in, if any were given.
fn forced_dirs(s: &Session, a: &Args) -> Result<Option<Vec<PathBuf>>, Diags> {
    let dirs: Vec<&str> = a.all("plugin-dir").collect();
    if dirs.is_empty() {
        return Ok(None);
    }
    let saving = |e: std::io::Error| Diag::error(format!("Error saving -plugin-dir to workspace directory: {e}"), "");
    let file = s.data.join("plugin_path");
    if dirs == [""] {
        match std::fs::remove_file(&file) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(saving(e).into()),
            _ => {}
        }
    } else {
        std::fs::create_dir_all(&s.data).map_err(saving)?;
        let list: Vec<String> = dirs.iter().map(|d| format!("  {}", go_quote(d))).collect();
        std::fs::write(&file, format!("[\n{}\n]", list.join(",\n"))).map_err(saving)?;
    }
    Ok(Some(dirs.into_iter().map(PathBuf::from).collect()))
}

/// What HCP Terraform needs to know to let its policies be used, which only a
/// configuration that keeps its state there can tell.
pub fn entitlement(s: &Session) -> Option<crate::policy::Entitlement> {
    let (kind, conf) = s.saved_backend()?;
    if !matches!(&*kind, "cloud" | "remote") {
        return None;
    }
    let get = |k: &str| conf.get(k).and_then(|v| v.as_str()).map(String::from);
    let host = get("hostname").or_else(|| std::env::var("TF_CLOUD_HOSTNAME").ok()).unwrap_or_else(|| "app.terraform.io".into());
    let token = get("token").or_else(|| crate::cliconf::get().token(&host)).unwrap_or_default();
    let org = get("organization").or_else(|| std::env::var("TF_CLOUD_ORGANIZATION").ok()).unwrap_or_default();
    Some(crate::policy::Entitlement { host, token, org })
}

fn init(s: &Session, a: &Args) -> Result<i32, Diags> {
    let mut bad = Diags::new();
    if a.on("migrate-state", false) && a.on("json", false) {
        bad.push(Diag::error("The -migrate-state and -json options are mutually-exclusive", "Terraform cannot ask for interactive approval when -json is set. To use the -migrate-state option, disable the -json option."));
    }
    if a.on("migrate-state", false) && a.on("reconfigure", false) {
        bad.push(Diag::error("Invalid init options", "The -migrate-state and -reconfigure options are mutually-exclusive."));
    }
    if a.on("upgrade", false) && a.get("lockfile") == Some("readonly") {
        bad.push(Diag::error("The -upgrade flag conflicts with -lockfile=readonly.", ""));
    }
    if !a.pos.is_empty() {
        bad.push(Diag::error("No positional arguments are expected", "The init command does not expect any positional arguments. Did you mean to use -chdir?"));
    }
    if !bad.is_empty() {
        return Err(bad);
    }
    // Mistakes in variable files that load by themselves stop everything.
    crate::session::raw_files(Path::new(""))?;
    let mut http = Http::new();
    if let Some(dirs) = forced_dirs(s, a)? {
        http.methods = dirs.into_iter().map(|d| crate::cliconf::Method::all(crate::cliconf::Via::Files(d))).collect();
    }
    if let Some(source) = a.get("from-module").filter(|m| !m.is_empty()) {
        if config::has_config(Path::new(".")) {
            return Err(Diag::error("The working directory already contains files. The -from-module option requires\nan empty directory into which a copy of the referenced module will be placed.\n\nTo initialize the configuration already in this working directory, omit the\n-from-module option.", "").into());
        }
        step(s, &format!("[reset][bold]Copying configuration[reset] from {}...", go_quote(source)), "copying_configuration_message");
        let notes = crate::modules::copy_root(&s.data, &http, source, &|l| line(l), &|m| s.constants(m))?;
        s.show(notes);
        if !crate::ui::json() {
            println!();
        }
    }
    if !config::has_config(Path::new(".")) {
        step(s, "[reset][bold]Terraform initialized in an empty directory![reset]\n\nThe directory has no Terraform configuration files. You may begin working\nwith Terraform immediately by creating Terraform configuration files.", "output_init_empty_message");
        return Ok(0);
    }
    let upgrade = a.on("upgrade", false);
    let space = || if !crate::ui::json() { println!() };
    let head = || Diag::error("Terraform encountered problems during initialisation, including problems\nwith the configuration, described below.\n\nThe Terraform configuration must be valid before initialization so that\nTerraform can determine which modules and providers need to be installed.", "");
    // Modules can only be found by reading the configuration, so settle the
    // backend from the root module before downloading anything.
    let (root, mut early) = config::peek_root(Path::new("."));
    let raw = early.clone();
    let mut files = Vec::new();
    match crate::testing::directory(a).and_then(|d| crate::suite::load(&d)) {
        Ok((f, w)) => {
            files = f;
            early.extend(w);
        }
        Err(d) => early.extend(d),
    }
    let wrong = registry::load_locks(Path::new(".")).1;
    if wrong.iter().any(|d| d.error) {
        return Err(wrong);
    }
    let broken = early.iter().any(|d| d.error);
    let mut backend = Diags::new();
    #[allow(unused_mut)]
    let mut held = Locks::new();
    #[allow(unused_mut)]
    let mut stored = false;
    #[cfg(feature = "experiments")]
    if let Some(block) = &root.modules[0].state_store {
        if !a.on("enable-pluggable-state-storage-experiment", false) && std::env::var_os("TF_ENABLE_PLUGGABLE_STATE_STORAGE").is_none() {
            let no = Diag::error("Pluggable state store experiment not supported", "Pluggable state store is an experiment which requires -enable-pluggable-state-storage-experiment flag").at(block.labels.first().map_or(block.ty_r, |l| l.1));
            return Err(early.into_iter().chain([no]).collect());
        }
        if !broken && a.on("backend", true) {
            if let Some(w) = crate::statestore::wanted(&root)? {
                let (vars, _) = s.vars(&root, a)?;
                held = state_store_provider(s, a, &http, &root, &w, upgrade)?;
                let mut locks = registry::load_locks(Path::new(".")).0;
                locks.extend(held.clone());
                step(s, &format!("\n[reset][bold]Initializing the state store {}...", go_quote(&w.kind)), "state_store_initialization_message");
                backend = crate::statestore::init(s, a, &root, &vars, &w, &locks).err().unwrap_or_default();
                space();
                stored = true;
            }
        }
    }
    if a.on("backend", true) && !stored {
        if root.modules[0].cloud.is_some() {
            step(s, "[reset][bold]Initializing HCP Terraform...", "initializing_terraform_cloud_message");
        } else {
            step(s, "[reset][bold]Initializing the backend...", "initializing_backend_message");
        }
        // Setting up the backend reads the configuration once more, and what is
        // wrong with it gets reported a second time.
        if !root.modules[0].unparsed && raw.iter().any(|d| d.error) {
            backend = raw.iter().cloned().map(|d| Diag { again: 1, ..d }).collect();
        }
        // What a broken configuration says about the backend is not certain.
        #[cfg(feature = "experiments")]
        if let Some(old) = crate::statestore::saved(s).filter(|_| !broken && !a.on("reconfigure", false)) {
            backend = crate::statestore::left(&old, &root);
        }
        if !broken && backend.is_empty() {
            backend = s.vars(&root, a).and_then(|(vars, _)| crate::migrate::init(s, a, &root, &vars)).err().unwrap_or_default();
        }
        // A prompt that got no answer has already ended its line.
        if !backend.iter().any(|d| d.summary.starts_with("Error asking for") && !d.summary.ends_with("input is disabled")) {
            space();
        }
    }
    // The engine starts once the backend is known, and `init` cannot go on
    // if it cannot be set up.
    let paths: Vec<&str> = a.all("policies").collect();
    if crate::policy::start(&paths, entitlement(s), s.color, s.width, &s.data) {
        s.show(early.into_iter().chain(backend).collect());
        return Ok(1);
    }
    let state = match broken || !backend.is_empty() {
        false => saved_backend(s, &held)?.read(&s.workspace()).map_err(|e| Diag::error(format!("Error refreshing state: {e}"), ""))?.unwrap_or_default(),
        true => State::default(),
    };
    let modules = !root.modules[0].calls.is_empty() || files.iter().any(|f| f.runs.iter().any(|r| r.module.is_some()));
    let (cfg, tests) = if modules && a.on("get", true) {
        if upgrade {
            step(s, "[reset][bold]Upgrading modules...", "upgrading_modules_message");
        } else {
            step(s, "[reset][bold]Initializing modules...", "initializing_modules_message");
        }
        let found = load_installing(s, a, &http, upgrade)?;
        if crate::policy::modules(&found.0) {
            return Err(Diag::error("Policy evaluation failed", "Module download blocked due to policy violations. Please review other diagnostics for details.").into());
        }
        space();
        found
    } else {
        // Being made for another version explains any other problem.
        let mut old = Diags::new();
        config::wrong_versions(&root, &mut old);
        if !old.is_empty() {
            return Err(old);
        }
        if broken {
            return Err(early.into_iter().chain(backend).chain([head()]).collect());
        }
        let cfg = s.config().map_err(|d| if backend.is_empty() { d.into_iter().chain([head()]).collect() } else { std::mem::take(&mut backend) })?;
        (cfg, Config::default())
    };
    if !backend.is_empty() {
        return Err(cfg.warnings.into_iter().chain(backend).collect());
    }
    let wrong = crate::imports::providers(&cfg);
    if !wrong.is_empty() {
        return Err(wrong);
    }
    // Requirements are gathered module by module, so those of tests can join.
    let all = Config { modules: cfg.modules.iter().chain(&tests.modules).cloned().collect(), warnings: Vec::new() };
    let unused: Diags = crate::migrate::unused_overrides(a, &root.modules[0]).into_iter().collect();
    let mut notes = providers(s, a, &http, &all, &state, upgrade, &held).map_err(|d| unused.iter().cloned().chain(d).collect::<Diags>())?;
    notes.extend(crate::cliconf::get().init_warnings());
    // The configuration is read more than once on the way here, and says the
    // same things each time: the root's own once more when modules make it be
    // read on its own first.
    // Every read registers its files anew, so places are compared by file name.
    let place = |d: &Diag| d.range.and_then(|r| crate::hcl::source(r.file).map(|f| (f.name.clone(), r.start, r.end)));
    let mut warned: Diags = unused;
    warned.extend(cfg.warnings.iter().flat_map(|w| [0, 1].map(|again| Diag { again, ..w.clone() })));
    if modules {
        warned.extend(cfg.warnings.iter().filter(|w| early.iter().any(|e| e.summary == w.summary && place(e) == place(w))).map(|w| Diag { again: 2, ..w.clone() }));
    }
    // Programs are told in the order things were found.
    let bad = if crate::ui::json() {
        s.show(warned) | s.show(notes)
    } else {
        s.show(warned.into_iter().chain(notes).collect())
    };
    let hosted = cfg.modules[0].cloud.is_some();
    if hosted {
        step(s, "[reset][bold][green]HCP Terraform has been successfully initialized![reset][green]", "output_init_success_cloud_message");
        if !s.automation {
            step(s, "[reset][green]\nYou may now begin working with HCP Terraform. Try running \"terraform plan\" to\nsee any changes that are required for your infrastructure.\n\nIf you ever set or change modules or Terraform Settings, run \"terraform init\"\nagain to reinitialize your working directory.", "output_init_success_cli_cloud_message");
        }
    } else {
        step(s, "[reset][bold][green]Terraform has been successfully initialized![reset][green]", "output_init_success_message");
    }
    if !s.automation && !hosted {
        step(s, "[reset][green]\nYou may now begin working with Terraform. Try running \"terraform plan\" to see\nany changes that are required for your infrastructure. All Terraform commands\nshould now work.\n\nIf you ever set or change modules or backend configuration for Terraform,\nrerun this command to reinitialize your working directory. If you forget, other\ncommands will detect it and remind you to do so if necessary.", "output_init_success_cli_message");
    }
    Ok(bad as i32)
}

struct Selection {
    addr: ProviderAddr,
    version: Version,
    constraints: String,
    trusted: BTreeSet<String>,
}

/// Installs the providers in use. Returns what there is to say about them.
fn providers(s: &Session, a: &Args, http: &Http, cfg: &Config, state: &State, upgrade: bool, held: &Locks) -> Result<Diags, Diags> {
    let space = || if !crate::ui::json() { println!() };
    let mut reqs = cfg.requirements();
    for p in state_providers(state) {
        reqs.entry(p).or_insert_with(Constraint::default);
    }
    step(s, "[reset][bold]Initializing provider plugins...", "initializing_provider_plugin_message");
    let mut diags = Diags::new();
    for (p, c) in reqs.iter().filter(|(p, _)| p.is_builtin()) {
        let why = if &*p.name != "terraform" {
            format!("this Terraform release has no built-in provider named {}", go_quote(&p.name.to_string()))
        } else if !c.to_string().is_empty() {
            "built-in providers do not support explicit version constraints".into()
        } else {
            tell(&format!("- {} is built in to Terraform", p.display()), &format!("{} is built in to Terraform", p.display()));
            continue;
        };
        diags.push(Diag::error("Invalid dependency on built-in provider", format!("Cannot use {}: {why}.", p.display())));
    }
    let old: Diags = reqs.keys().filter(|p| p.is_legacy()).map(|p| Diag::error("Invalid legacy provider address", format!("This configuration or its associated state refers to the unqualified provider {}.\n\nYou must complete the Terraform 0.13 upgrade process before upgrading to later versions.", go_quote(&p.name)))).collect();
    if !old.is_empty() {
        return Err(old);
    }
    reqs.retain(|p, _| !p.is_builtin() && !crate::cliconf::get().provided(p));
    let (locks, remarks) = registry::load_locks(Path::new("."));
    let all_names: Vec<ProviderAddr> = reqs.keys().cloned().collect();
    let readonly = a.get("lockfile") == Some("readonly");
    let mut chosen = Vec::new();
    for (p, c) in &reqs {
        let lock = held.get(p).or_else(|| locks.get(p).filter(|_| !upgrade));
        let found = if let Some(l) = lock {
            tell(&format!("- Reusing version {} of {} from the dependency lock file", l.version, p.display()), &format!("{}: Reusing version {} from the dependency lock file", p.display(), l.version));
            if c.allows(&l.version) { Ok(l.version.clone()) } else { Err(registry::Missing::Other(format!("locked provider {p} {} does not match configured version constraint {c}; must use terraform init -upgrade to allow selection of new versions", l.version))) }
        } else {
            let text = c.to_string();
            match text.is_empty() {
                true => tell(&format!("- Finding latest version of {}...", p.display()), &format!("{}: Finding latest version...", p.display())),
                false => tell(&format!("- Finding {} versions matching {}...", p.display(), go_quote(&text)), &format!("Finding matching versions for provider: {}, version_constraint: {}", p.display(), go_quote(&text))),
            }
            registry::versions(http, p).and_then(|all| registry::newest(&all, c).ok_or_else(|| registry::Missing::Other(format!("no available releases match the given constraints {text}"))))
        };
        match found {
            Ok(version) => {
                let unknown = crate::value::Value::unknown(crate::value::Type::Dyn);
                let at = cfg.modules[0].providers.iter().find(|(k, _)| cfg.modules[0].provider_addr(&k.0) == *p && k.1.is_none()).map(|(_, c)| c.range);
                if crate::policy::provider(&format!("provider[\"{p}\"]"), p, None, &version.to_string(), &unknown, at) {
                    diags.push(Diag::error("Failed to install provider", "Provider download blocked due to policy violations. Please review other diagnostics for details."));
                    continue;
                }
                let trusted = held.get(p).or_else(|| locks.get(p)).filter(|l| l.version == version).map(|l| l.hashes.clone()).unwrap_or_default();
                chosen.push(Selection { addr: p.clone(), version, constraints: c.to_string(), trusted });
            }
            Err(e) => diags.push(e.diag(http, p, all_names.iter())),
        }
    }
    // Nothing can work without all of them, so do not download the others.
    if !diags.is_empty() {
        return Err(diags);
    }
    let root = s.data.join("providers");
    let cache = crate::cliconf::get().plugin_cache.clone();
    // Downloads run side by side but report in order.
    let results: Vec<Result<(Lock, String), String>> = std::thread::scope(|sc| {
        let have: Vec<bool> = chosen.iter().map(|c| registry::executable(&registry::package_dir(&root, &c.addr, &c.version), &c.addr).is_some()).collect();
        let jobs: Vec<_> = chosen.iter().map(|c| sc.spawn(|| install(http, c, &root, cache.as_deref()))).collect();
        chosen.iter().zip(jobs).zip(have).map(|((c, j), have)| {
            let name = c.addr.display();
            if !have {
                tell(&format!("- Installing {name} v{}...", c.version), &format!("Installing provider version: {name} v{}...", c.version));
            }
            let r = j.join().unwrap_or_else(|_| Err("the installer stopped unexpectedly".into()));
            if let Ok((_, how)) = &r {
                let v = &c.version;
                match &**how {
                    "" => tell(&format!("- Using previously-installed {name} v{v}"), &format!("{name} v{v}: Using previously-installed provider version")),
                    "cache" => tell(&format!("- Using {name} v{v} from the shared cache directory"), &format!("{name} v{v}: Using from the shared cache directory")),
                    how => match how.split_once(", key ID ") {
                        Some((by, id)) => tell(&format!("- Installed {name} v{v} ({by}, key ID {})", crate::render::color(&format!("[reset][bold]{id}[reset]"), s.color)), &format!("Installed provider version: {name} v{v} ({by}key_id: {id})")),
                        None => tell(&format!("- Installed {name} v{v} ({how})"), &format!("Installed provider version: {name} v{v} ({how})")),
                    },
                }
            }
            r
        }).collect()
    });
    // Who else signs providers is worth knowing about.
    if results.iter().any(|r| r.as_ref().is_ok_and(|(_, how)| how.contains(", key ID "))) {
        line("Partner and community providers are signed by their developers.\nIf you'd like to know more about provider signing, you can read about it here:\nhttps://developer.hashicorp.com/terraform/cli/plugins/signing");
    }
    let mut new = Locks::new();
    for (c, r) in chosen.iter().zip(results) {
        match r {
            Ok((l, _)) => {
                new.insert(c.addr.clone(), l);
            }
            Err(e) => diags.push(Diag::error("Failed to install provider", format!("Error while installing {} v{}: {e}", c.addr.display(), c.version))),
        }
    }
    if !diags.is_empty() {
        return Err(diags);
    }
    let local: Vec<String> = new.iter().filter(|(p, l)| locks.get(*p) != Some(*l) && !l.hashes.is_empty() && l.hashes.iter().all(|h| !h.starts_with("zh:"))).map(|(p, _)| p.display()).collect();
    space();
    if new == locks {
        return Ok(remarks);
    }
    if readonly {
        return Err(Diag::error("Provider dependency changes detected", "Changes to the required provider dependencies were detected, but the lock file is read-only. To use and record these requirements, run \"terraform init\" without the \"-lockfile=readonly\" flag.").into());
    }
    registry::write_atomic(Path::new(LOCK_FILE), registry::format_locks(&new).as_bytes()).map_err(|e| Diag::error("Failed to write dependency lock file", e.to_string()))?;
    step(s, if locks.is_empty() {
        "Terraform has created a lock file [bold].terraform.lock.hcl[reset] to record the provider\nselections it made above. Include this file in your version control repository\nso that Terraform can guarantee to make the same selections by default when\nyou run \"terraform init\" in the future."
    } else {
        "Terraform has made some changes to the provider dependency selections recorded\nin the .terraform.lock.hcl file. Review those changes and commit them to your\nversion control system if they represent changes you intended to make."
    }, if locks.is_empty() { "lock_info" } else { "dependencies_lock_changes_info" });
    space();
    let (os, arch) = registry::platform();
    let mut out = remarks;
    if !local.is_empty() {
        out.push(Diag::warning("Incomplete lock file information for providers", format!("Due to your customized provider installation methods, Terraform was forced to calculate lock file checksums locally for the following providers:\n  - {}\n\nThe current .terraform.lock.hcl file only includes checksums for {os}_{arch}, so Terraform running on another platform will fail to install these providers.\n\nTo calculate additional checksums for another platform, run:\n  terraform providers lock -platform=linux_amd64\n(where linux_amd64 is the platform to generate)", local.join("\n  - "))));
    }
    Ok(out)
}

/// The backend the last `init` recorded, whether or not it is a state store.
fn saved_backend(s: &Session, held: &Locks) -> Result<crate::backend::Backend, Diags> {
    #[cfg(feature = "experiments")]
    if let Some(old) = crate::statestore::saved(s) {
        // The lock file may not be written yet.
        let mut locks = registry::load_locks(Path::new(".")).0;
        locks.extend(held.clone());
        return Ok(crate::backend::Backend::Remote(Box::new(crate::statestore::reopen(s, &old, &locks)?.store)));
    }
    let _ = held;
    Session::open_backend(s.saved_backend().as_ref())
}

/// Installs the provider of a state store, asking before trusting one that was
/// downloaded without a lock file entry to vouch for it.
#[cfg(feature = "experiments")]
fn state_store_provider(s: &Session, a: &Args, http: &Http, root: &Config, w: &crate::statestore::Wanted, upgrade: bool) -> Result<Locks, Diags> {
    let p = &w.addr;
    if p.is_builtin() || crate::cliconf::get().provided(p) {
        return Ok(Locks::new());
    }
    let c = root.requirements().get(p).cloned().unwrap_or_default();
    let allow_upgrade = upgrade && a.on("reconfigure", false);
    if upgrade && !allow_upgrade {
        s.show(vec![Diag::warning("Cannot upgrade the provider used for state storage during \"terraform init -upgrade\"", format!("Terraform will not upgrade the {} ({}) provider as part of this operation because it is used for state storage.\n\nPlease use \"terraform state migrate -upgrade\" to upgrade the state store provider and navigate migrating your state between the two versions.", p.name, go_quote(&p.display())))]);
    }
    step(s, &format!("[reset][bold]Installing provider {} for state store {}...", p.display(), go_quote(&w.kind)), "state_store_provider_install_message");
    let ask = StoreProvider { constraint: c, lock_file: a.get("state-provider-lock-file"), upgrade: allow_upgrade, migrating: false, held: Locks::new() };
    install_store_provider(s, a, http, p, ask)
}

/// What differs between the commands that install a state store's provider.
#[cfg(feature = "experiments")]
pub(crate) struct StoreProvider<'a> {
    pub constraint: Constraint,
    pub lock_file: Option<&'a str>,
    pub upgrade: bool,
    pub migrating: bool,
    /// Selections already made, over those of the lock file.
    pub held: Locks,
}

#[cfg(feature = "experiments")]
pub(crate) fn install_store_provider(s: &Session, a: &Args, http: &Http, p: &ProviderAddr, ask: StoreProvider) -> Result<Locks, Diags> {
    let StoreProvider { constraint: c, lock_file: given, upgrade, migrating, held } = ask;
    let mut out = Locks::new();
    if p.is_builtin() || crate::cliconf::get().provided(p) {
        return Ok(out);
    }
    // Without a flag of its own, `migrate` reads the working directory's file.
    let mut locks = registry::load_locks(Path::new(".")).0;
    locks.extend(held);
    if let Some(file) = given {
        let text = std::fs::read_to_string(file).map_err(|e| Diag::error("Failed to load the -state-provider-lock-file lock file", format!("Terraform experienced an error loading the file at {}: {e}", go_quote(file))))?;
        let Some(l) = registry::parse_locks(&text).0.remove(p) else {
            return Err(Diag::error("State store provider not described in dependency lock file supplied via -state-provider-lock-file flag", format!("Terraform checked the lock file at {}, supplied via the -state-provider-lock-file flag, but could not find the state store provider {} ({}). To get a sufficient lock file create a minimal configuration with the specific provider and version you want to use described in a required_providers block. Then, perform \"terraform init\" manually to create a dependency lock file describing that provider. After checking the lock file's contents you can retry the original command that produced this error by running: \"terraform init -input=false -state-provider-lock-file=<path to the newly-created lock file>\".", go_quote(file), go_quote(&p.name), p.display())).into());
        };
        locks.insert(p.clone(), l);
    }
    let had = locks.get(p).filter(|_| !upgrade).cloned();
    let version = match &had {
        Some(l) => {
            tell(&format!("- Reusing version {} of {} from the dependency lock file", l.version, p.display()), &format!("{}: Reusing version {} from the dependency lock file", p.display(), l.version));
            l.version.clone()
        }
        None => {
            let text = c.to_string();
            match text.is_empty() {
                true => tell(&format!("- Finding latest version of {}...", p.display()), &format!("{}: Finding latest version...", p.display())),
                false => tell(&format!("- Finding {} versions matching {}...", p.display(), go_quote(&text)), &format!("Finding matching versions for provider: {}, version_constraint: {}", p.display(), go_quote(&text))),
            }
            let found = registry::versions(http, p).and_then(|all| registry::newest(&all, &c).ok_or_else(|| registry::Missing::Other(format!("no available releases match the given constraints {text}"))));
            found.map_err(|e| Diags::from(e.diag(http, p, std::iter::once(p))))?
        }
    };
    let root = s.data.join("providers");
    let have = registry::executable(&registry::package_dir(&root, p, &version), p).is_some();
    if !have {
        tell(&format!("- Installing {} v{version}...", p.display()), &format!("Installing provider version: {} v{version}...", p.display()));
    }
    let trusted = had.as_ref().filter(|l| l.version == version).map(|l| l.hashes.clone()).unwrap_or_default();
    let chosen = Selection { addr: p.clone(), version: version.clone(), constraints: c.to_string(), trusted };
    let (lock, how) = install(http, &chosen, &root, crate::cliconf::get().plugin_cache.as_deref()).map_err(|e| Diag::error("Failed to install provider", format!("Error while installing {} v{version}: {e}", p.display())))?;
    match &*how {
        "" => tell(&format!("- Using previously-installed {} v{version}", p.display()), &format!("{} v{version}: Using previously-installed provider version", p.display())),
        "cache" => tell(&format!("- Using {} v{version} from the shared cache directory", p.display()), &format!("{} v{version}: Using from the shared cache directory", p.display())),
        how => tell(&format!("- Installed {} v{version} ({how})", p.display()), &format!("Installed provider version: {} v{version} ({how})", p.display())),
    }
    // A package from the network with nothing to check it against needs a yes.
    let downloaded = had.is_none() && !["", "cache", "unauthenticated"].contains(&how.as_str());
    if downloaded {
        if !a.on("input", true) {
            let problem = match given {
                Some(f) => format!("The lock file at {} (supplied via CLI flag) was empty or did not contain a lock for the state store provider.", go_quote(f)),
                None if locks.is_empty() => "Terraform used the working directory's lock file by default, but it was empty or did not exist.".into(),
                None => "Terraform used the working directory's lock file by default, but it did not contain a lock for the state store provider.".into(),
            };
            let (guidance, fix) = if migrating {
                ("When performing a \"terraform state migrate\" command in automation, make sure to supply a lock file for the source and/or destination state store providers using -source-provider-lock-file and/or -destination-provider-lock-file flags.", "To fix this, create a minimal configuration(s) containing the specific provider version(s) you need and then perform \"terraform init\" with input enabled. Check the contents of the lock file created by that command and then retry \"terraform state migrate -source-provider-lock-file=<path to lockfile> -destination-provider-lock-file=<path to lockfile>\".")
            } else {
                ("When performing a \"terraform init\" command in automation, make sure to supply a lock file for the state store provider using the -state-provider-lock-file flag.", "To fix this, create a minimal configuration containing the specific provider version(s) you need and then perform \"terraform init\" with input enabled. Check the contents of the lock file created by that command and then retry \"terraform init -state-provider-lock-file=<path to lockfile>\".\n")
            };
            return Err(Diag::error("Missing lock for state store provider", format!("Terraform is initializing a state store for the first time in a non-interactive mode but no lock was found for the state store provider.\n{problem}\n\n{guidance}\n\n{fix}")).into());
        }
        let (os, arch) = registry::platform();
        let hashes: String = lock.hashes.iter().map(|h| format!("- {h}\n")).collect();
        let answer = s.ask(&format!("Do you want to use provider {} ({p}), version {version}, for managing state?\nPlatform: {os}_{arch}\nAuthentication: {how}\nHashes:\n{hashes}\n", go_quote(&p.name)), &format!("Check the details above for provider {} and confirm that you trust the provider.\nOnly 'yes' will be accepted to confirm.", go_quote(&p.name)));
        if answer.as_deref() != Some("yes") {
            step(s, "[reset][bold]The state store provider was rejected by the user.", "state_store_provider_rejected_message");
            return Err(Diag::error(format!("State store provider {} ({p}) was not approved, so init cannot continue.", go_quote(&p.name)), "").into());
        }
        step(s, "[reset][bold]The state store provider was approved by the user.", "state_store_provider_approved_message");
    } else if given.is_some() {
        step(s, "[reset][bold]The state store provider was approved automatically.", "state_store_provider_approved_message");
    }
    out.insert(p.clone(), lock);
    Ok(out)
}

/// Puts one package in place; also says where it came from.
fn install(http: &Http, c: &Selection, root: &Path, cache: Option<&Path>) -> Result<(Lock, String), String> {
    let dest = registry::package_dir(root, &c.addr, &c.version);
    let lock = |hashes: BTreeSet<String>| Lock { version: c.version.clone(), constraints: c.constraints.clone(), hashes };
    let trusted = |dir: &Path| -> Option<BTreeSet<String>> {
        registry::executable(dir, &c.addr)?;
        let h = registry::hash_dir(dir).ok()?;
        c.trusted.contains(&h).then(|| c.trusted.clone())
    };
    // Without a lock file entry nothing vouches for what the cache holds.
    let unlocked = |dir: &Path| -> Option<BTreeSet<String>> {
        let found = crate::cliconf::get().cache_unlocked && c.trusted.is_empty() && registry::executable(dir, &c.addr).is_some();
        Some([registry::hash_dir(dir).ok().filter(|_| found)?].into())
    };
    if let Some(h) = trusted(&dest) {
        return Ok((lock(h), String::new()));
    }
    let Some(cache) = cache else {
        let i = registry::install(http, &c.addr, &c.version, &dest, &c.trusted)?;
        return Ok((lock(c.trusted.union(&i.hashes).cloned().collect()), i.auth));
    };
    let shared = registry::package_dir(cache, &c.addr, &c.version);
    let (hashes, how) = match trusted(&shared).or_else(|| unlocked(&shared)) {
        Some(h) => (h, "cache".to_string()),
        None => {
            let i = registry::install(http, &c.addr, &c.version, &shared, &c.trusted)?;
            (c.trusted.union(&i.hashes).cloned().collect(), i.auth)
        }
    };
    registry::install_locked(&dest, |d| registry::link_package(&shared, d))?;
    Ok((lock(hashes), how))
}

// ---- plan and apply ----

pub fn wait(a: &Args) -> Result<std::time::Duration, Diags> {
    a.get("lock-timeout").map_or(Ok(Default::default()), |t| duration(t).map_err(|e| Diag::error("Invalid -lock-timeout option", e).into()))
}

/// Settings shared by everything that plans.
pub fn plan_opts(s: &Session, a: &Args, vars: BTreeMap<Str, Value>, destroy: bool) -> Result<Opts, Diags> {
    let mut bad = Diags::new();
    let mut targets = |k: &str| -> Vec<Target> {
        a.all(k).filter_map(|t| Target::read(&crate::state::mark_wild(t), "").map_err(|e| bad.push(Diag::error(format!("Invalid target {}", go_quote(t)), e.detail))).ok()).collect()
    };
    let (picked, excludes) = (targets("target"), targets("exclude"));
    let mut allowed = targets("allow-destroy");
    crate::view::CONCISE.store(a.on("concise", false), Ordering::Relaxed);
    for t in std::env::var("TF_ALLOW_DESTROY").unwrap_or_default().split(',').map(str::trim).filter(|t| !t.is_empty()) {
        match Target::read(&crate::state::mark_wild(t), "") {
            Ok(t) => allowed.push(t),
            Err(e) => bad.push(Diag::error(format!("Invalid address {} in TF_ALLOW_DESTROY", go_quote(t)), e.detail)),
        }
    }
    let _ = crate::plan::ALLOW_DESTROY.set(allowed);
    let mut replace: Vec<Addr> = Vec::new();
    for t in a.all("replace") {
        let r = Target::read_instance(t, "").and_then(|r| if r.res.data { Err(Diag::error("", "Only managed resources can be used with the -replace=... option.")) } else { Ok(r) });
        match r {
            Ok(r) => replace.push(r),
            Err(e) => bad.push(Diag::error(format!("Invalid force-replace address {}", go_quote(t)), e.detail)),
        }
    }
    if !bad.is_empty() {
        return Err(misuse(bad));
    }
    let parallelism = match a.get("parallelism").and_then(|p| p.parse::<i64>().ok()) {
        Some(p) if p < 0 => return Err(Diag::error("Invalid parallelism value", format!("The parallelism must be a positive value. Not {p}.")).into()),
        None | Some(0) => 10,
        Some(p) => p as usize,
    };
    let usage = |d: Diag| misuse(d);
    let mut invoke = None;
    for t in a.all("invoke") {
        let t = crate::actions::parse_target(t).map_err(|e| usage(Diag::error(format!("Invalid target {}", go_quote(t)), e)))?;
        if invoke.replace(t).is_some() {
            return Err(usage(Diag::error("Invalid arguments", "Only one action can be invoked at a time.")));
        }
    }
    let o = Opts { invoke, parallelism, refresh: a.on("refresh", true), minimal: a.on("minimal-refresh", false), refresh_only: a.on("refresh-only", false), destroy, targets: picked, excludes, replace, generate: a.get("generate-config-out").filter(|p| !p.is_empty()).map(String::from), ..s.opts(vars) };
    if o.invoke.is_some() && a.on("refresh-command", false) {
        return Err(misuse(Diag::error("Invalid arguments", "Actions cannot be specified during refresh operations.")));
    }
    if o.destroy && o.refresh_only {
        return Err(misuse(if a.on("destroy", false) { Diag::error("Incompatible plan mode options", "The -destroy and -refresh-only options are mutually-exclusive.") } else { Diag::error("Invalid mode option", "The -refresh-only option is not valid for \"terraform destroy\".") }));
    }
    if o.invoke.is_some() && o.destroy {
        return Err(Diag::error("Incompatible plan options", "Must be in RefreshOnlyMode when invoking actions. This is a bug in Terraform.").into());
    }
    if o.refresh_only && !o.refresh {
        return Err(misuse(Diag::error("Incompatible refresh options", "It doesn't make sense to use -refresh-only at the same time as -refresh=false, because Terraform would have nothing to do.")));
    }
    if (o.refresh_only || o.destroy) && !o.replace.is_empty() {
        return Err(Diag::error("Unsupported plan mode", "Forcing resource instance replacement (with -replace=...) is allowed only in normal planning mode.").into());
    }
    if o.minimal && a.on("refresh-command", false) {
        return Err(misuse(Diag::error("Invalid mode option", "The -minimal-refresh option is not valid for \"terraform refresh\".")));
    }
    if o.minimal && (o.refresh_only || o.invoke.is_some()) {
        return Err(misuse(Diag::error("Incompatible plan mode options", "The -minimal-refresh option can only be used in normal or destroy planning modes, but the current mode is RefreshOnlyMode.")));
    }
    if o.minimal && !o.refresh {
        return Err(misuse(Diag::error("Incompatible refresh options", "The -minimal-refresh and -refresh=false options are mutually-exclusive, because -minimal-refresh only affects whether Terraform refreshes.")));
    }
    // Invoking an action changes nothing else, and destroying an object
    // needs no fresh copy of it.
    Ok(Opts { refresh_only: o.refresh_only || o.invoke.is_some(), refresh: o.refresh && !(o.minimal && o.destroy), ..o })
}

/// Runs work while reporting on slow operations and reacting to interrupts.
pub fn attended<T>(core: &Core, f: impl FnOnce() -> T) -> T {
    let done = AtomicBool::new(false);
    std::thread::scope(|sc| {
        let ticker = sc.spawn(|| core.tick(&done));
        let watcher = sc.spawn(|| {
            while !done.load(Ordering::Relaxed) {
                if STOP.load(Ordering::Relaxed) && crate::term::INTERRUPTS.load(Ordering::Relaxed) > 0 {
                    line("\nInterrupt received.\nPlease wait for Terraform to exit or data loss may occur.\nGracefully shutting down...\n\nStopping operation...");
                    core.stop_providers();
                    return;
                }
                std::thread::park_timeout(std::time::Duration::from_millis(100));
            }
        });
        let r = f();
        done.store(true, Ordering::Relaxed);
        ticker.thread().unpark();
        watcher.thread().unpark();
        r
    })
}

struct Planned {
    /// How many of the problems had been found before planning.
    validated: usize,
    core: Core,
    outputs: Vec<OutputChange>,
}

fn require_config(what: &str) -> Result<(), Diags> {
    if config::has_config(Path::new(".")) {
        return Ok(());
    }
    Err(Diag::error("No configuration files", format!("{what} requires configuration to be present. {}If you would like to destroy everything, run {what} with the -destroy option. Otherwise, create a Terraform configuration file (.tf file) and try again.", if what == "Plan" { "Planning without a configuration would mark everything for destruction, which is normally not what is desired. " } else { "Applying without a configuration would mark everything for destruction, which is normally not what is desired. " })).into())
}

fn make_plan(s: &Session, a: &Args, mut cfg: Config, vars: BTreeMap<Str, Value>, warnings: Diags, state: State, destroy: bool) -> Result<Planned, Diags> {
    let plugins = s.plugins(&cfg, &state)?;
    let opts = plan_opts(s, a, vars, destroy)?;
    if let Some(p) = &opts.generate {
        if destroy || opts.refresh_only {
            return Err(Diag::error("Invalid generate-config-out flag", "Config can only be generated during a normal plan operation, and not during a refresh-only or destroy plan.").into());
        }
        crate::genconfig::check_target(p)?;
        crate::imports::stand_ins(&mut cfg);
    }
    let mut core = Core::new(cfg, opts, plugins, state)?;
    lock(&core.diags).extend(warnings);
    let w = std::mem::take(&mut core.cfg.warnings);
    lock(&core.diags).extend(w);
    crate::commands::validate_all(&core);
    if core.failed() {
        return Err(unique(drain(&core)));
    }
    let validated = lock(&core.diags).len();
    let some = core.opts.invoke.is_none() && (!core.opts.targets.is_empty() || !core.opts.excludes.is_empty());
    if some {
        let text = if core.opts.excludes.is_empty() { "You are creating a plan with the -target option, which means that the result of this plan may not represent all of the changes requested by the current configuration.\n\nThe -target option is not for routine use, and is provided only for exceptional situations such as recovering from errors or mistakes, or when Terraform specifically suggests to use it as part of an error message." } else { "You are creating a plan with either the -target option or the -exclude option, which means that the result of this plan may not represent all of the changes requested by the current configuration.\n\nThe -target and -exclude options are not for routine use, and are provided only for exceptional situations such as recovering from errors or mistakes, or when Terraform specifically suggests to use it as part of an error message." };
        lock(&core.diags).push(Diag::warning("Resource targeting is in effect", text));
    }
    crate::moves::prepare(&mut core);
    if core.failed() {
        return Err(std::mem::take(&mut *lock(&core.diags)));
    }
    if let Some(t) = &core.opts.invoke {
        crate::actions::exists(&core, t)?;
    }
    let outputs = attended(&core, || plan::run(&core));
    if core.failed() {
        core.close_ephemerals();
    }
    if !core.failed() {
        // Earlier results say nothing about this run.
        lock(&core.state).checks = None;
        plan::checks(&core);
        unmatched(&core);
    }
    Ok(Planned { core, outputs, validated })
}

/// Points out replacement requests that lack the key of an instance.
fn unmatched(core: &Core) {
    let values = lock(&core.values);
    for a in core.opts.replace.iter().filter(|a| a.key == crate::state::Key::None) {
        let Some(m) = core.module_of(&a.module).filter(|m| core.cfg.modules[*m].resources.contains_key(&a.res)) else { continue };
        let _ = m;
        let keys: Vec<crate::state::Key> = values.get(&(a.module.clone(), a.res.clone())).map(|v| v.keys().cloned().collect()).unwrap_or_default();
        let option = |k: &crate::state::Key| format!("\n  -replace={}", go_quote(&Addr { key: k.clone(), ..a.clone() }.to_string()));
        let why = match &keys[..] {
            [crate::state::Key::None] => continue,
            [] => "this resource doesn't have any instances.".to_string(),
            [k] => format!("it lacks an instance key.\n\nTo force replacement of the single declared instance, use the following option instead:{}", option(k)),
            all => format!("it lacks an instance key.\n\nTo force replacement of particular instances, use one or more of the following options instead:{}", all.iter().map(option).collect::<String>()),
        };
        lock(&core.diags).push(Diag::warning("Incompletely-matched force-replace resource instance", format!("Your force-replace request for {a} doesn't match any resource instances because {why}")));
    }
}

fn view<'a>(s: &Session, core: &'a Core) -> View<'a> {
    View { core, color: s.color, width: s.width, errored: core.failed(), automation: s.automation }
}

/// Gives `console` and `import` the variables kept in the workspace, which
/// `plan` and `apply` run here go without. They rank below
/// every value given locally, which is where the environment puts them.
/// Sensitive ones are never sent back, so they stay unset.
pub fn stored_variables(s: &Session, a: &Args, cfg: &Config) -> Result<(), Diags> {
    if cfg.modules[0].cloud.is_none() && cfg.modules[0].backend.as_ref().is_none_or(|b| b.labels.first().is_none_or(|l| &*l.0 != "remote")) {
        return Ok(());
    }
    let (vars, _) = s.vars(cfg, a)?;
    let backend = s.backend(Some(cfg), &vars)?;
    let crate::backend::Backend::Remote(r) = &backend else { return Ok(()) };
    let Some(cloud) = r.cloud() else { return Ok(()) };
    let ws = s.workspace();
    for (name, value, hcl, sensitive) in cloud.variables(&ws).map_err(crate::cloud::diags)? {
        let key = format!("TF_VAR_{name}");
        if sensitive || std::env::var_os(&key).is_some() {
            continue;
        }
        // A quoted string written as HCL would otherwise keep its quotes.
        let value = match Json::parse(&value) {
            Ok(Json::Str(text)) if hcl => text.to_string(),
            _ => value,
        };
        std::env::set_var(key, value);
    }
    Ok(())
}

/// `query` on the server, when the workspace runs there.
pub fn query_on_server(s: &Session, a: &Args, cfg: &Config) -> Result<Option<i32>, Diags> {
    let server = |k: &str| matches!(k, "cloud" | "remote");
    if !(cfg.modules[0].cloud.is_some() || cfg.modules[0].backend.as_ref().is_some_and(|b| b.labels.first().is_some_and(|l| server(&l.0)))) {
        return Ok(None);
    }
    let (vars, _) = s.vars(cfg, a)?;
    let backend = s.backend(Some(cfg), &vars)?;
    let crate::backend::Backend::Remote(r) = &backend else { return Ok(None) };
    let Some(cloud) = r.cloud() else { return Ok(None) };
    let ws = s.workspace();
    if cloud.runs_here(&ws).map_err(crate::cloud::diags)? {
        return Ok(None);
    }
    crate::cloud::run::query(s, a, cloud, cfg, &ws).map(Some)
}

/// Hands the operation to the server when the backend is HCP Terraform and
/// the workspace runs there.
fn on_server(s: &Session, a: &Args, cfg: &Config, kind: crate::cloud::run::Kind, plan_file: Option<&str>) -> Result<Option<i32>, Diags> {
    let server = |k: &str| matches!(k, "cloud" | "remote");
    if !(cfg.modules[0].cloud.is_some() || cfg.modules[0].backend.as_ref().is_some_and(|b| b.labels.first().is_some_and(|l| server(&l.0)))) {
        return Ok(None);
    }
    // Insists that init has seen the configuration.
    let (vars, _) = s.vars(cfg, a)?;
    let backend = s.backend(Some(cfg), &vars)?;
    let crate::backend::Backend::Remote(r) = &backend else { return Ok(None) };
    let Some(cloud) = r.cloud() else { return Ok(None) };
    let ws = s.workspace();
    if cloud.runs_here(&ws).map_err(crate::cloud::diags)? {
        return Ok(None);
    }
    let saved = plan_file.and_then(crate::cloud::run::bookmark);
    let local = plan_file.is_some() && saved.is_none();
    crate::cloud::run::operate(s, a, cloud, cfg, &ws, kind, saved, local).map(Some)
}

fn plan_cmd(s: &Session, a: &Args) -> Result<i32, Diags> {
    if !a.pos.is_empty() {
        return Err(misuse(Diag::error("Too many command line arguments", "To specify a working directory for the plan, use the global -chdir flag.")));
    }
    let destroy = a.on("destroy", false);
    if !destroy {
        require_config("Plan")?;
    }
    let cfg = s.config()?;
    if let Some(done) = on_server(s, a, &cfg, crate::cloud::run::Kind::Plan, None)? {
        return Ok(done);
    }
    let (mut vars, warn) = s.vars(&cfg, a)?;
    s.prompt_vars(&cfg, &mut vars);
    s.require_vars(&cfg, &vars)?;
    let backend = s.backend(Some(&cfg), &vars)?;
    let acc = Access::open(backend, &s.workspace(), a.get("state"), Some("-"), Locking { on: a.on("lock", true), wait: wait(a)?, op: "OperationTypePlan" })?;
    let Planned { core, outputs, .. } = make_plan(s, a, cfg, vars, warn, acc.state(), destroy)?;
    let v = view(s, &core);
    let changed = v.applyable(&outputs);
    let made: Vec<_> = lock(&core.changes).values().filter_map(|c| {
        let id = match &c.import {
            Some(crate::imports::By::Id(i)) => Some(i.clone()),
            _ => None,
        };
        Some((id, c.generated.clone()?))
    }).collect();
    if let (Some(p), false) = (&core.opts.generate, made.is_empty()) {
        crate::genconfig::write(p, &made)?;
        core.report(Diag::warning("Config generation is experimental", "Generating configuration during import is currently experimental, and the generated configuration format may change in future versions."));
    }
    if let Some(p) = a.get("out").filter(|p| !p.is_empty() && !core.unplanned.load(Ordering::Relaxed)) {
        if let Err(e) = planfile::save(Path::new(p), &core, &outputs, &crate::modules::Manifest::read(&s.data), &planfile::Backend::recorded(&s.data)) {
            core.report(Diag::error("Failed to write plan file", format!("The plan file could not be written: {e}.")));
            s.show(drain(&core));
            return Ok(1);
        }
    }
    if crate::ui::json() {
        crate::ui::plan(&core, &outputs);
    } else {
        print!("{}", v.plan(&outputs));
    }
    let diags = std::mem::take(&mut *lock(&core.diags));
    if s.show(diags) || STOP.load(Ordering::Relaxed) {
        return Ok(1);
    }
    let out = a.get("out").filter(|p| !p.is_empty());
    if !s.automation && !crate::ui::json() && changed {
        println!("\n{}", rule(s.color, s.width));
        if let (Some(p), false) = (&core.opts.generate, made.is_empty()) {
            println!("\n{}", crate::render::wrap(&format!("Terraform has generated configuration and written it to {p}. Please review the configuration and edit it as necessary before adding it to version control."), s.width - 1));
        }
        match out {
            Some(p) => println!("\nSaved the plan to: {p}\n\nTo perform exactly these actions, run the following command to apply:\n    terraform apply {}", go_quote(p)),
            None => println!("\n{}", crate::render::wrap("Note: You didn't use the -out option to save this plan, so Terraform can't guarantee to take exactly these actions if you run \"terraform apply\" now.", s.width - 1)),
        }
    }
    Ok(if changed && a.on("detailed-exitcode", false) { 2 } else { 0 })
}

/// Writes to a different file than the state was read from.
struct Elsewhere<'a> {
    from: &'a Access,
    to: Option<Access>,
}

impl Persist for Elsewhere<'_> {
    fn save(&self, s: &State, done: i64) -> Result<(), String> {
        self.to.as_ref().unwrap_or(self.from).save(s, done)
    }
}

/// The selections a lock file makes, without its comments and layout.
fn locked(text: &[u8]) -> Vec<String> {
    String::from_utf8_lossy(text).lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')).map(String::from).collect()
}

/// The variables a saved plan is applied with. Most were settled with the
/// plan, and only those that it does not keep are to be given again.
fn applied_vars(s: &Session, a: &Args, decl: &BTreeMap<Str, config::Variable>, p: &planfile::Saved) -> Result<(BTreeMap<Str, Value>, Diags), Diags> {
    let mut out = p.opts.vars.clone();
    let mut diags = Diags::new();
    let mut stray = 0;
    for g in s.given_vars(decl)? {
        let known = decl.get(&g.name).filter(|d| d.ephemeral || p.opts.vars.contains_key(&g.name));
        let Some(d) = known else {
            match &g.from {
                Origin::Env => {}
                Origin::Flag => diags.push(Diag::error("Value for undeclared variable", format!("A variable named {} was assigned on the command line, but the root module does not declare a variable of that name. To use this value, add a \"variable\" block to the configuration.", go_quote(&g.name)))),
                Origin::Auto(f, r) | Origin::File(f, r) => {
                    stray += 1;
                    if stray <= 2 {
                        diags.push(crate::session::undeclared(&g.name, f, *r));
                    }
                }
            }
            continue;
        };
        if d.ephemeral {
            if !p.apply_time.contains(&g.name) {
                diags.push(Diag::error("Ephemeral variable was not set during planning", format!("The ephemeral input variable {} was not set during the planning phase, and so must remain unset during the apply phase.", go_quote(&g.name))));
            } else if g.value.is_null() {
                diags.push(Diag::error("Ephemeral variable must be set for apply", format!("The ephemeral input variable {} was set during the planning phase, and so must be set again during the apply phase.", go_quote(&g.name))));
            } else {
                out.insert(g.name, g.value);
            }
            continue;
        }
        let planned = &p.opts.vars[&g.name];
        if planned.ty == g.value.ty && planned.to_plain_json().compact() == g.value.to_plain_json().compact() {
            continue;
        }
        let text = |v: &Value| if d.sensitive { "(sensitive value)".to_string() } else { crate::core::compact(v) };
        let (old, new) = (text(planned), text(&g.value));
        let hint = "To declare an ephemeral variable which is not saved in the plan file, use ephemeral = true.";
        let (how, at) = match &g.from {
            Origin::Auto(..) => continue,
            Origin::Env => {
                diags.push(Diag::warning("Ignoring variable when applying a saved plan", format!("The variable {} cannot be overridden when applying a saved plan file, because a saved plan includes the variable values that were set when it was created. The saved plan specifies {old} as the value whereas during apply the value {new} was set by an environment variable. {hint}", g.name)));
                continue;
            }
            Origin::Flag => ("set by a CLI argument", None),
            Origin::File(_, r) => ("set by a .tfvars file passed through -var-file argument", Some(*r)),
        };
        let mut e = Diag::error("Can't change variable when applying a saved plan", format!("The variable {} cannot be set using the -var and -var-file options when applying a saved plan file, because a saved plan includes the variable values that were set when it was created. The saved plan specifies {old} as the value whereas during apply the value {new} was {how}. {hint}", g.name));
        e.range = at;
        diags.push(e);
    }
    if stray > 2 {
        diags.push(crate::session::more_undeclared(stray - 2));
    }
    if !diags.iter().any(|d| d.error) {
        for n in p.apply_time.iter().filter(|n| !out.contains_key(*n)) {
            diags.push(Diag::error("No value for required variable", format!("The ephemeral input variable {} was set during the plan phase, and so must also be set during the apply phase.", go_quote(n))));
        }
    }
    let _ = a;
    if diags.iter().any(|d| d.error) { Err(diags) } else { Ok((out, diags)) }
}

fn apply_cmd(s: &Session, a: &Args, destroy: bool) -> Result<i32, Diags> {
    let name = if destroy { "destroy" } else { "apply" };
    if a.pos.len() > 1 || (a.on("refresh-command", false) && !a.pos.is_empty()) {
        return Err(misuse(Diag::error("Too many command line arguments", "Expected at most one positional argument.")));
    }
    if destroy && !a.on("apply-command", false) && a.on("destroy", false) {
        return Err(misuse(Diag::error("Invalid mode option", "The -destroy option is not valid for \"terraform destroy\", because this command always runs in destroy mode.")));
    }
    if let (Some(p), true) = (a.pos.first(), destroy && !a.on("apply-command", false)) {
        return Err(Diag::error("Destroy can't be called with a plan file", format!("If this plan was created using plan -destroy, apply it using:\n  terraform apply {}", go_quote(p))).into());
    }
    {
        use crate::cloud::run::Kind;
        let kind = if a.on("refresh-command", false) { Kind::Refresh } else if destroy && !a.on("apply-command", false) { Kind::Destroy } else { Kind::Apply };
        if let Some(p) = a.pos.first() {
            planfile::preload(Path::new(p));
        }
        if let Some(done) = on_server(s, a, &s.config()?, kind, a.pos.first().map(String::as_str))? {
            return Ok(done);
        }
    }
    let saved = match a.pos.first() {
        Some(p) => {
            let bad = |e: String| Diag::error(format!("Failed to load {} as a plan file", go_quote(p)), e);
            // Named after the system call that looks the path up.
            if let Err(e) = std::fs::metadata(p) {
                let op = if cfg!(windows) { "GetFileAttributesEx" } else { "stat" };
                return Err(bad(format!("Error: {op} {p}: {}", crate::registry::plain(&e))).into());
            }
            if Path::new(p).is_dir() {
                return Err(bad("The specified path is a directory, not a plan file. You can use the global -chdir flag to use this directory as the configuration root.".into()).into());
            }
            Some(planfile::open(Path::new(p)).map_err(|e| bad(format!("Error: {e}")))?.ok_or_else(|| bad(format!("Error: {}", planfile::refusal(Path::new(p)))))?)
        }
        None => None,
    };
    let refreshing = a.on("refresh-command", false);
    let auto = a.on("auto-approve", false) || a.on("force", false) || saved.is_some();
    if !auto && crate::ui::json() {
        return Err(Diag::error("Plan file or auto-approve required", "Terraform cannot ask for interactive approval when -json is set. You can either apply a saved plan file, or enable the -auto-approve option.").into());
    }
    if !auto && !s.input {
        return Err(Diag::error("Plan requires approval", format!("Cannot ask for approval while input is disabled. Run \"terraform {name}\" with -auto-approve, or save a plan with \"terraform plan -out\" and apply that.")).into());
    }
    if !destroy && saved.is_none() {
        require_config("Apply")?;
    }
    let cfg = s.config()?;
    let (vars, warn) = match &saved {
        Some(p) => {
            if p.errored {
                return Err(Diag::error("Cannot apply incomplete plan", "Terraform encountered an error when generating this plan, so it cannot be applied.").into());
            }
            applied_vars(s, a, &cfg.modules[0].vars, p)?
        }
        None => {
            let (mut v, w) = s.vars(&cfg, a)?;
            s.prompt_vars(&cfg, &mut v);
            s.require_vars(&cfg, &v)?;
            (v, w)
        }
    };
    let ws = s.workspace();
    let l = || -> Result<_, Diags> { Ok(Locking { on: a.on("lock", true), wait: wait(a)?, op: "OperationTypeApply" }) };
    let acc = Access::open(s.backend(Some(&cfg), &vars)?, &ws, a.get("state"), a.get("backup"), l()?)?;
    let to = match a.get("state-out") {
        Some(p) => Some(Access::open(crate::backend::Backend::local(Path::new("")), "default", Some(p), a.get("backup"), l()?)?),
        None => None,
    };
    let state = acc.state();
    let mut warn = warn;
    if a.on("refresh-command", false) && !state.resources.iter().any(|(a, i)| !a.res.data && (i.current.is_some() || !i.deposed.is_empty())) {
        warn.insert(0, Diag::warning("Empty or non-existent state", "There are currently no remote objects tracked in the state, so there is nothing to refresh."));
    }
    let core = match &saved {
        Some(p) => {
            if p.opts.workspace != ws {
                return Err(Diag::error("Saved plan is for another workspace", format!("The plan was created in workspace {}, but the current one is {}.", go_quote(&p.opts.workspace), go_quote(&ws))).into());
            }
            // The state the plan was built on; what came before it may be blank.
            let first = p.state.lineage.is_empty() && p.state.serial == 0;
            if !first && p.state.lineage != state.lineage {
                return Err(Diag::error("Saved plan does not match the given state", "The given plan file can not be applied because it was created from a different state lineage.").into());
            }
            if p.state.serial != state.serial {
                return Err(Diag::error("Saved plan is stale", "The given plan file can no longer be applied because the state was changed by another operation after the plan was created.").into());
            }
            let plugins = s.plugins(&cfg, &state)?;
            let now = plan_opts(s, a, BTreeMap::new(), destroy)?;
            if !now.targets.is_empty() && (now.targets.iter().any(|t| !p.opts.targets.iter().any(|x| planfile::target_str(t) == planfile::target_str(x))) || p.opts.targets.iter().any(|x| !now.targets.iter().any(|t| planfile::target_str(t) == planfile::target_str(x)))) {
                warn.push(Diag::warning("Can't change resource targeting when applying a saved plan", "The -target address(es) supplied to the apply command do not match the target options used to create the saved plan. The apply-time options will be ignored and the saved plan will be applied as-is."));
            }
            let mode = if now.destroy && !p.opts.destroy { Some("destroy") } else if now.refresh_only && !p.opts.refresh_only { Some("refresh-only") } else { None };
            warn.extend(mode.map(|m| Diag::warning("Can't change plan mode when applying a saved plan", format!("The -{m} flag was supplied to the apply command, but the plan file was not created with the -{m} flag. This flag will be ignored and won't influence the apply operation."))));
            let mut core = Core::new(cfg, Opts { parallelism: now.parallelism, color: s.color, vars: vars.clone(), ..p.opts.clone() }, plugins, state)?;
            lock(&core.diags).extend(std::mem::take(&mut warn));
            if locked(&p.locks) != locked(&std::fs::read(crate::registry::LOCK_FILE).unwrap_or_default()) {
                return Err(Diag::error("Inconsistent dependency lock file", "The given plan file was created with a different set of external dependency selections than the current configuration. A saved plan can be applied only to the same configuration it was created from.\n\nCreate a new plan from the updated configuration.").into());
            }
            p.restore(&mut core).map_err(|e| {
                let mut d = std::mem::take(&mut *lock(&core.diags));
                d.push(Diag::error("Failed to read the saved plan", e));
                d
            })?;
            core
        }
        None => {
            let Planned { core, outputs, validated } = make_plan(s, a, cfg, vars, warn, state, destroy).map_err(crate::session::without_schemas)?;
            // `plan` drops what it was already told while validating, `apply` keeps it.
            lock(&core.diags).iter_mut().skip(validated).for_each(|d| d.again = d.again.max(1));
            let v = view(s, &core);
            if crate::ui::json() && !refreshing {
                crate::ui::plan(&core, &outputs);
            } else if !refreshing || core.failed() {
                print!("{}", v.plan(&outputs));
            }
            if core.failed() || STOP.load(Ordering::Relaxed) {
                let d = std::mem::take(&mut *lock(&core.diags));
                s.show(d);
                return Ok(1);
            }
            if v.applyable(&outputs) && !auto {
                let d = std::mem::take(&mut *lock(&core.diags));
                s.show(d);
                let other = (ws != "default").then_some(&ws);
                let (q, text) = if destroy {
                    (other.map_or("Do you really want to destroy all resources?".into(), |w| format!("Do you really want to destroy all resources in workspace \"{w}\"?")), "Terraform will destroy all your managed infrastructure, as shown above.\nThere is no undo. Only 'yes' will be accepted to confirm.")
                } else if core.opts.refresh_only {
                    (other.map_or("Would you like to update the Terraform state to reflect these detected changes?".into(), |w| format!("Would you like to update the Terraform state for \"{w}\" to reflect these detected changes?")), "Terraform will write these changes to the state without modifying any real infrastructure.\nThere is no undo. Only 'yes' will be accepted to confirm.")
                } else {
                    (other.map_or("Do you want to perform these actions?".into(), |w| format!("Do you want to perform these actions in workspace \"{w}\"?")), "Terraform will perform the actions described above.\nOnly 'yes' will be accepted to approve.")
                };
                println!();
                let Some(answer) = s.ask(&q, text) else {
                    return Err(Diag::error("error asking for approval: EOF", "").into());
                };
                if answer != "yes" {
                    println!("{} cancelled.", if destroy { "Destroy" } else { "Apply" });
                    return Ok(1);
                }
            }
            core
        }
    };
    // Only the command itself changes the closing words, not -destroy.
    let destroy = core.opts.destroy && a.get("apply-command").is_none();
    let counts = Counts::default();
    let store = Elsewhere { from: &acc, to };
    crate::policy::hold(false);
    attended(&core, || apply::run(&core, &store, &counts));
    crate::policy::resources(&core);
    if !core.failed() && !STOP.load(Ordering::Relaxed) {
        plan::checks(&core);
    }
    let mut st = lock(&core.state).clone();
    // A refresh keeps the state as it was read back, without check results.
    if refreshing {
        st.checks = None;
    }
    if let Ok(full) = crate::jsonout::state(&core) {
        *lock(&crate::cloud::JSON_STATE) = Some(full.compact());
    }
    if let Err(e) = store.to.as_ref().unwrap_or(&acc).write(&st) {
        core.report(Diag::error("Failed to save state", e));
    }
    let diags = std::mem::take(&mut *lock(&core.diags));
    let stopped = STOP.load(Ordering::Relaxed);
    let told = diags.iter().any(|d| d.summary == "execution halted");
    if s.show(diags) || stopped {
        if stopped && !told {
            s.show(vec![Diag::error("execution halted", "")]);
        }
        return Ok(1);
    }
    let n = |c: &std::sync::atomic::AtomicUsize| c.load(Ordering::Relaxed);
    let (ran, failed) = (n(&counts.invoked), n(&counts.failed));
    let (add, change, gone, imported) = (n(&counts.added), n(&counts.changed), n(&counts.removed), n(&counts.imported));
    if crate::ui::json() {
        if !refreshing {
            crate::ui::summary(if destroy { "destroy" } else { "apply" }, [add, change, imported, gone], [ran, failed]);
        }
        if !destroy {
            crate::ui::outputs(&st.outputs);
        }
        return Ok(0);
    }
    let summary = if destroy {
        format!("Destroy complete! Resources: {gone} destroyed.")
    } else {
        format!("Apply complete! Resources: {}{add} added, {change} changed, {gone} destroyed.", if imported > 0 { format!("{imported} imported, ") } else { String::new() })
    };
    if !refreshing {
        let acts = if ran == 0 { String::new() } else { format!("[reset][bold][green] Actions: {ran} invoked{}.", if failed > 0 { format!(", {failed} failed") } else { String::new() }) };
        say(s, &format!("[reset][bold][green]\n{summary}{acts}"));
    }
    if let (true, Some(p)) = (add > 0 || change > 0, a.get("state-out")) {
        println!("\n{}\n\nState path: {p}", crate::render::wrap("The state of your infrastructure has been saved to the path below. This state is required to modify and destroy your infrastructure, so keep it safe. To inspect the complete state use the `terraform show` command.", s.width - 1));
    }
    if !destroy && !st.outputs.is_empty() {
        say(s, "[reset][bold][green]\nOutputs:\n[reset]");
        print!("{}", output_values(&st.outputs));
    }
    Ok(0)
}

fn refresh(s: &Session, a: &Args) -> Result<i32, Diags> {
    let mut f = Args { flags: a.flags.clone(), pos: a.pos.clone() };
    f.flags.push(("refresh-command".into(), "true".into()));
    f.flags.push(("refresh-only".into(), "true".into()));
    f.flags.push(("auto-approve".into(), "true".into()));
    apply_cmd(s, &f, false)
}

/// Prepares a core for commands that only look things up.
pub fn reading_core(s: &Session, a: &Args, cfg: Config, state: State) -> Result<Core, Diags> {
    let (vars, warn) = s.vars(&cfg, a)?;
    let plugins = s.plugins(&cfg, &state).map_err(crate::session::without_schemas)?;
    let core = Core::new(cfg, s.opts(vars), plugins, state)?;
    lock(&core.diags).extend(warn);
    Ok(core)
}

/// Drops repeated reports: an expression can be reached in several ways.
pub fn unique(all: Diags) -> Diags {
    let mut out = Diags::new();
    for d in all {
        if !out.contains(&d) {
            out.push(d);
        }
    }
    out
}

pub fn drain(core: &Core) -> Diags {
    std::mem::take(&mut *lock(&core.diags))
}

pub fn finish(s: &Session, core: &Core) -> i32 {
    let d = drain(core);
    let bad = has_errors(&d);
    s.show(d);
    bad as i32
}

pub fn visible(c: &Change) -> bool {
    c.action != crate::render::Action::NoOp || c.prev.is_some() || c.import.is_some()
}
