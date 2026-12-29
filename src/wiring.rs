//! Checks how provider configurations travel between modules.

use crate::config::{Call, Config, Module, ProviderConf, ProviderKey};
use crate::core::place;
use crate::diag::{Diag, Diags};
use crate::hcl::Range;
use crate::loader::key_text;
use crate::registry::{provider_part, ProviderAddr};
use crate::value::{go_quote, Str};
use std::collections::BTreeMap;

const UNDEFINED: &str = "Reference to undefined provider";
const MISSING: &str = "Missing required provider configuration";

/// A configuration block that gives nothing but its name.
fn is_empty(p: &ProviderConf) -> bool {
    p.body.attrs.is_empty() && p.body.blocks.is_empty() && !p.versioned
}

fn implied(local: &str) -> ProviderAddr {
    Module::default().provider_addr(local)
}

fn default_addr(local: &str) -> ProviderAddr {
    ProviderAddr { host: "registry.terraform.io".into(), namespace: "hashicorp".into(), name: local.into() }
}

pub fn providers(cfg: &Config, diags: &mut Diags) {
    for m in &cfg.modules {
        metas(m, diags);
    }
    module(cfg, 0, None, None, diags);
}

fn metas(m: &Module, diags: &mut Diags) {
    let mut seen: BTreeMap<ProviderAddr, &(Str, crate::hcl::Body, Range)> = BTreeMap::new();
    for x in &m.metas {
        if let Some(old) = seen.insert(m.provider_addr(&x.0), x) {
            diags.push(Diag::error("Duplicate provider_meta block", format!("A provider_meta block for provider {} was already declared at {}. Providers may only have one provider_meta block per module.", go_quote(&old.0), place(old.2))).at(x.2));
        }
    }
}

/// Checks one module and those it calls. `legacy` is the argument that forbids
/// the module to have provider configurations of its own.
fn module(cfg: &Config, i: usize, call: Option<&Call>, legacy: Option<Range>, diags: &mut Diags) {
    let m = &cfg.modules[i];
    for c in m.calls.values().filter(|c| c.child != 0) {
        let at = c.count.as_ref().or(c.for_each.as_ref()).or(c.depends_on.first()).map(|e| e.r);
        module(cfg, c.child, Some(c), at.or(legacy), diags);
    }
    let name_of = |i: usize| if i == 0 { "the root module".to_string() } else { cfg.modules[i].path_str() };
    let (me, parent) = (name_of(i), name_of(m.parent.unwrap_or(0)));
    let configured = |k: &ProviderKey| m.providers.get(k).is_some_and(|p| !is_empty(p));
    requirements(m, diags);
    for p in m.calls.values().flat_map(|c| &c.passed).filter(|p| p.parent.1.is_none()) {
        let name = &p.parent.0;
        let own = configured(&p.parent);
        let addr = default_addr(name).display();
        if !own && !m.required.contains_key(name) {
            diags.push(Diag::warning(UNDEFINED, format!("There is no explicit declaration for local provider name {0} in {me}, so Terraform is assuming you mean to pass a configuration for provider {1}.\n\nTo clarify your intent and silence this warning, add to {parent} a required_providers entry named {0} with source = {1}, or a different source address if appropriate.", go_quote(name), go_quote(&addr))).at(p.parent_r));
            continue;
        }
        if let (Some(call), false) = (call, own || call.is_some_and(|c| c.providers.contains_key(&p.parent))) {
            diags.push(Diag::warning(MISSING, format!("The configuration for {me} expects to inherit a configuration for provider {addr} with local name {0}, but {parent} doesn't pass a configuration under that name.\n\nTo satisfy this requirement, add an entry for {0} to the \"providers\" argument in the module {1} block.", go_quote(name), go_quote(m.path.last().map_or("", |p| p)))).at(call.range));
        }
    }
    let Some(call) = call else { return };
    let up = &cfg.modules[m.parent.unwrap_or(0)];
    if let (Some(at), true) = (legacy, m.providers.values().any(|p| !is_empty(p))) {
        diags.push(Diag::error("Module is incompatible with count, for_each, and depends_on", format!("The module at {me} is a legacy module which contains its own local provider configurations, and so calls to it may not use the count, for_each, or depends_on arguments.\n\nIf you also control the module {}, consider updating this module to instead expect provider configurations to be passed by its caller.", go_quote(&call.source))).at(at));
    }
    for (n, a, _) in &m.expects {
        let k = (n.clone(), a.clone());
        if !configured(&k) && !call.providers.contains_key(&k) {
            let local = key_text(&k);
            diags.push(Diag::error(MISSING, format!("The child module requires an additional configuration for provider {}, with the local name {}.\n\nRefer to the module's documentation to understand the intended purpose of this additional provider configuration, and then add an entry for {local} in the \"providers\" meta-argument in the module block to choose which provider configuration the module should use for that purpose.", m.provider_addr(n).display(), go_quote(&local))).at(call.range));
        }
    }
    for p in &call.passed {
        let (child, given) = (key_text(&p.child), key_text(&p.parent));
        if configured(&p.child) {
            diags.push(Diag::error("Cannot override provider configuration", format!("The configuration of {me} has its own local configuration for {child}, and so it cannot accept an overridden configuration provided by {parent}.")).at(p.child_r));
        }
        let expected = m.expects.iter().any(|(n, a, _)| (n, a) == (&p.child.0, &p.child.1));
        let declared = p.child.1.is_none() && m.required.contains_key(&p.child.0);
        let addr = m.provider_addr(&p.child.0);
        let shown = go_quote(&addr.display());
        if !expected && !declared && !m.providers.get(&p.child).is_some_and(is_empty) {
            let d = if addr == default_addr(&addr.name) {
                Diag::warning(UNDEFINED, format!("There is no explicit declaration for local provider name {0} in {me}, so Terraform is assuming you mean to pass a configuration for {shown}.\n\nIf you also control the child module, add a required_providers entry named {0} with the source address {shown}.", go_quote(&child)))
            } else {
                Diag::error(UNDEFINED, format!("The child module does not declare any provider requirement with the local name {0}.\n\nIf you also control the child module, you can add a required_providers entry named {0} with the source address {shown} to accept this provider configuration.", go_quote(&child)))
            };
            diags.push(d.at(p.child_r));
        }
        let theirs = up.provider_addr(&p.parent.0);
        if addr == theirs {
            continue;
        }
        const SUMMARY: &str = "Provider type mismatch";
        let from = go_quote(&theirs.display());
        diags.push(match m.required.iter().find(|(_, (a, _))| *a == theirs) {
            Some((other, _)) => Diag::error(SUMMARY, format!("The assigned configuration is for provider {from}, but local name {} in {parent} represents {shown}.\n\nTo pass this configuration to the child module, use the local name {} instead.", go_quote(&p.child.0), go_quote(other))).at(p.child_r),
            None => Diag::error(SUMMARY, format!("The local name {} in {parent} represents provider {from}, but {1} in {me} represents {shown}.\n\nEach provider has its own distinct configuration schema and provider types, so this module's {1} can be assigned only a configuration for {2}, which is not required by {me}.", go_quote(&given), go_quote(&child), addr.display())).at(p.parent_r),
        });
    }
    proxies(m, &me, diags);
}

/// Finds providers that go by more than one name in a module.
fn requirements(m: &Module, diags: &mut Diags) {
    const TWICE: &str = "Duplicate required provider";
    let mut seen: BTreeMap<&ProviderAddr, &Str> = BTreeMap::new();
    for (name, (addr, _)) in &m.required {
        let at = |d: Diag| match m.required_r.get(name) {
            Some(r) => d.at(*r),
            None => d,
        };
        if let Some(old) = seen.get(addr) {
            diags.push(at(Diag::warning(TWICE, format!("Provider {} with the local name {} was previously required as {}. A provider can only be required once within required_providers.", addr.display(), go_quote(name), go_quote(old)))));
        } else if *addr == default_addr(&addr.name) && **name != *addr.name && m.providers.keys().any(|(l, _)| **l == *addr.name) {
            diags.push(at(Diag::warning(TWICE, format!("Provider {} with the local name {} was implicitly required via a configuration block as {}. The provider configuration block name must match the name used in required_providers.", addr.display(), go_quote(name), go_quote(&addr.name)))));
        }
        seen.insert(addr, name);
    }
    for (k, r) in m.resources.iter().filter(|(_, r)| r.provider.is_none()) {
        let local = crate::config::local_provider(k, r);
        if let Err(e) = provider_part(&local) {
            diags.push(Diag::error("Invalid provider local name", format!("{} is an invalid implied provider local name: {e}", go_quote(&local))).at(r.range));
            continue;
        }
        if m.required.contains_key(&local) {
            continue;
        }
        let addr = implied(&local);
        for name in m.required.iter().filter(|(_, (a, _))| *a == addr).map(|x| go_quote(x.0)) {
            diags.push(Diag::warning(TWICE, format!("Provider {} was implicitly required via resource {}, but listed in required_providers as {name}. Either the local name in required_providers must match the resource name, or the {name} provider must be assigned within the resource block.", go_quote(&addr.to_string()), go_quote(&k.to_string()))).at(r.range));
        }
    }
}

/// Suggests the current way to say which configurations a module expects.
fn proxies(m: &Module, me: &str, diags: &mut Diags) {
    let mut found: BTreeMap<&Str, Vec<(String, bool, Range)>> = BTreeMap::new();
    for (k, p) in m.providers.iter().filter(|(_, p)| is_empty(p)) {
        found.entry(&k.0).or_default().push((key_text(k), k.1.is_some(), p.range));
    }
    for (name, mut uses) in found {
        uses.sort_by(|a, b| a.0.cmp(&b.0));
        let addr = m.required.get(name).filter(|_| !uses[0].1).map_or_else(|| default_addr(name), |r| r.0.clone());
        let mut d = format!("Earlier versions of Terraform used empty provider blocks (\"proxy provider configurations\") for child modules to declare their need to be passed a provider configuration by their callers. That approach was ambiguous and is now deprecated.\n\nIf you control this module, you can migrate to the new declaration syntax by removing all of the empty provider {} blocks and then adding or updating an entry like the following to the required_providers block of {me}:\n    {name} = {{\n      source = {}\n", go_quote(name), go_quote(&addr.display()));
        if uses.iter().any(|u| u.1) {
            d += "      configuration_aliases = [\n";
            uses.iter().for_each(|u| d += &format!("        {},\n", u.0));
            d += "      ]\n";
        }
        let first = uses.iter().map(|u| (place(u.2), u.2)).min_by(|a, b| a.0.cmp(&b.0)).map(|x| x.1);
        let d = Diag::warning("Redundant empty provider block", d + "    }");
        diags.push(match first {
            Some(r) => d.at(r),
            None => d,
        });
    }
}
