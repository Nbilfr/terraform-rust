//! Brings state files of Terraform v0.11 and earlier into the current format.

use crate::json::Json;
use crate::state::State;
use crate::value::go_quote;
use std::collections::{BTreeMap, BTreeSet};

type Attrs = BTreeMap<String, String>;

fn text<'a>(j: &'a Json, k: &str) -> &'a str {
    j.get(k).and_then(Json::as_str).unwrap_or("")
}

fn object(o: Vec<(&str, Json)>) -> Json {
    Json::Obj(o.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}

/// Reads a state of format 1, 2 or 3.
pub fn upgrade(old: &Json, version: i64) -> Result<State, String> {
    let new = convert(old, version).map_err(|e| format!("State format upgrade failed: Error upgrading state file format from version 3 to version 4: {e}."))?;
    State::parse(&new.compact())
}

fn convert(old: &Json, version: i64) -> Result<Json, String> {
    let serial = old.get("serial").and_then(Json::as_i64).unwrap_or(0);
    if serial < 0 {
        return Err("state has serial less than zero, which is invalid".into());
    }
    let mut resources = Vec::new();
    let mut outputs = Vec::new();
    for m in old.get("modules").map(Json::as_arr).unwrap_or(&[]) {
        let path: Vec<&str> = m.get("path").map(Json::as_arr).unwrap_or(&[]).iter().filter_map(Json::as_str).collect();
        // The first format allowed the root module to go without a name.
        let path = if version == 1 && path.is_empty() { vec!["root"] } else { path };
        let shown = || format!("[]string{{{}}}", path.iter().map(|p| go_quote(p)).collect::<Vec<_>>().join(", "));
        if path.first() != Some(&"root") {
            return Err(format!("state contains invalid module path {}", shown()));
        }
        if let Some(n) = path[1..].iter().find(|n| !crate::hcl::valid_identifier(n)) {
            return Err(format!("state contains invalid module path {}: {} is not a valid identifier; rename it in Terraform 0.11 before upgrading to Terraform 0.12", shown(), go_quote(n)));
        }
        let module = path[1..].iter().map(|n| format!("module.{n}")).collect::<Vec<_>>().join(".");
        let mut groups: BTreeMap<(bool, String, String), (String, Vec<Json>)> = BTreeMap::new();
        for (addr, r) in m.get("resources").map(Json::as_obj).unwrap_or(&[]) {
            let (data, ty, name, key) = address(addr)?;
            let provider = provider(text(r, "provider"), &module, &ty, addr)?;
            let list = &mut groups.entry((data, ty, name)).or_insert_with(|| (provider, Vec::new())).1;
            if let Some(i) = r.get("primary").filter(|i| !matches!(i, Json::Null)) {
                list.push(instance(i, key, "", version));
            }
            for (n, i) in r.get("deposed").map(Json::as_arr).unwrap_or(&[]).iter().enumerate() {
                list.push(instance(i, key, &format!("{:08x}", n + 1), version));
            }
        }
        resources.extend(groups.into_iter().map(|((data, ty, name), (provider, instances))| {
            object(vec![
                ("module", Json::str(&*module)), ("mode", Json::str(if data { "data" } else { "managed" })), ("type", Json::str(ty)), ("name", Json::str(name)),
                ("provider", Json::str(provider)), ("instances", Json::Arr(instances)),
            ])
        }));
        if path.len() > 1 {
            continue;
        }
        for (name, o) in m.get("outputs").map(Json::as_obj).unwrap_or(&[]) {
            let (value, sensitive) = if version == 1 { (o.clone(), false) } else { (o.get("value").cloned().unwrap_or(Json::Null), o.get("sensitive").and_then(Json::as_bool).unwrap_or(false)) };
            let ty = simplify(implied(&value));
            outputs.push((name.clone(), object(vec![("value", value), ("type", ty), ("sensitive", Json::Bool(sensitive))])));
        }
    }
    let by = text(old, "terraform_version");
    // The first format had no lineage; without one a state counts as absent.
    let lineage = match text(old, "lineage") {
        l if l.is_empty() => crate::funcs::uuid4()?,
        l => l.to_string(),
    };
    Ok(object(vec![
        ("version", Json::int(4)), ("terraform_version", Json::str(if by.is_empty() { "0.0.0" } else { by })), ("serial", Json::int(serial)),
        ("lineage", Json::str(lineage)), ("outputs", Json::Obj(outputs)), ("resources", Json::Arr(resources)),
    ]))
}

/// Splits an address like `data.aws_ami.x.0`.
fn address(s: &str) -> Result<(bool, String, String, Option<i64>), String> {
    let bad = || format!("invalid internal resource address format: {s}");
    let mut parts: Vec<&str> = s.split('.').collect();
    if !(2..=4).contains(&parts.len()) {
        return Err(bad());
    }
    let data = parts.len() > 2 && parts[0] == "data";
    if data {
        parts.remove(0);
    }
    if parts.len() > 3 {
        return Err(bad());
    }
    let key = parts.get(2).map(|n| n.parse::<i64>().map_err(|_| format!("error parsing resource address {}: strconv.ParseInt: parsing {}: invalid syntax", go_quote(s), go_quote(n)))).transpose()?;
    Ok((data, parts[0].into(), parts[1].into(), key))
}

/// The provider's address. Its namespace is not known, which "-" stands for.
fn provider(old: &str, module: &str, ty: &str, addr: &str) -> Result<String, String> {
    let write = |module: &str, name: &str, alias: Option<&str>| {
        let source = if name == "terraform" { "terraform.io/builtin/terraform".to_string() } else { format!("registry.terraform.io/-/{name}") };
        let dot = if module.is_empty() { "" } else { "." };
        format!("{module}{dot}provider[\"{source}\"]{}", alias.map_or(String::new(), |a| format!(".{a}")))
    };
    if old.is_empty() {
        return Ok(write(module, ty.split('_').next().unwrap_or(ty), None));
    }
    let (kind, module, rest) = match old.rfind("provider.") {
        Some(i) => ("provider", old[..i].trim_end_matches('.'), &old[i + 9..]),
        None => ("legacy provider", module, old),
    };
    let mut parts = rest.splitn(2, '.');
    let (name, alias) = (parts.next().unwrap_or(""), parts.next());
    if crate::hcl::valid_identifier(name) && alias.is_none_or(crate::hcl::valid_identifier) {
        return Ok(write(module, name, alias));
    }
    let why = if old.contains("${") {
        "this alias seems to contain a template interpolation sequence, which was not supported but also not error-checked in Terraform 0.11. To proceed, rename the associated provider alias to a valid identifier and apply the change with Terraform 0.11 before upgrading to Terraform 0.12"
    } else {
        "Invalid provider configuration address: The prefix \"provider.\" must be followed by a provider type name."
    };
    Err(format!("invalid {kind} config reference {} for {addr}: {why}", go_quote(old)))
}

fn instance(i: &Json, key: Option<i64>, deposed: &str, version: i64) -> Json {
    let mut attrs: Attrs = i.get("attributes").map(Json::as_obj).unwrap_or(&[]).iter().filter_map(|(k, v)| Some((k.clone(), v.as_str()?.to_string()))).collect();
    if version < 3 {
        collections(&mut attrs);
    }
    let id = text(i, "id");
    if !id.is_empty() && attrs.get("id").is_none_or(String::is_empty) {
        attrs.insert("id".into(), id.into());
    }
    let mut schema = 0;
    let mut private = Vec::new();
    for (k, v) in i.get("meta").map(Json::as_obj).unwrap_or(&[]) {
        let number = match v {
            Json::Str(s) => s.parse::<u32>().ok().map(i64::from),
            v => v.as_i64(),
        };
        match number {
            Some(n) if k == "schema_version" => schema = n,
            _ => private.push((k.clone(), v.clone())),
        }
    }
    let mut out = vec![("schema_version", Json::int(schema)), ("attributes_flat", Json::Obj(attrs.into_iter().map(|(k, v)| (k, Json::str(v))).collect()))];
    out.extend(key.map(|k| ("index_key", Json::int(k))));
    if !deposed.is_empty() {
        out.push(("deposed", Json::str(deposed)));
    }
    if i.get("tainted").and_then(Json::as_bool) == Some(true) {
        out.push(("status", Json::str("tainted")));
    }
    if !private.is_empty() {
        private.sort_by(|a, b| a.0.cmp(&b.0));
        use base64::Engine;
        out.push(("private", Json::str(base64::engine::general_purpose::STANDARD.encode(Json::Obj(private).compact()))));
    }
    object(out)
}

/// Maps used to be counted the way lists are, and nothing was left out.
fn collections(attrs: &mut Attrs) {
    let prefixes: Vec<String> = attrs.keys().filter_map(|k| k.strip_suffix(".#")).map(|k| format!("{k}.")).collect();
    for p in prefixes {
        let keys: BTreeSet<&str> = attrs.keys().filter_map(|k| k.strip_prefix(&*p)).filter(|k| *k != "#").map(|k| k.split('.').next().unwrap_or(k)).collect();
        let (empty, map) = (keys.is_empty(), keys.iter().any(|k| k.parse::<i64>().is_err()));
        if !empty && !map {
            continue;
        }
        let count = attrs.remove(&format!("{p}#"));
        if let (true, Some(n)) = (map, count) {
            attrs.insert(format!("{p}%"), n);
        }
    }
}

/// The exact type of a value, in the notation of state files.
fn implied(v: &Json) -> Json {
    match v {
        Json::Null => Json::str("dynamic"),
        Json::Bool(_) => Json::str("bool"),
        Json::Str(_) => Json::str("string"),
        Json::Arr(a) => Json::Arr(vec![Json::str("tuple"), Json::Arr(a.iter().map(implied).collect())]),
        Json::Obj(o) => {
            let sorted: BTreeMap<&String, Json> = o.iter().map(|(k, v)| (k, implied(v))).collect();
            Json::Arr(vec![Json::str("object"), Json::Obj(sorted.into_iter().map(|(k, v)| (k.clone(), v)).collect())])
        }
        _ => Json::str("number"),
    }
}

/// Reads tuples and objects of equal parts as lists and maps.
fn simplify(ty: Json) -> Json {
    let Json::Arr(t) = &ty else { return ty };
    let (kind, parts): (&str, Vec<&Json>) = match &t[1] {
        Json::Arr(a) => ("list", a.iter().collect()),
        Json::Obj(o) => ("map", o.iter().map(|x| &x.1).collect()),
        _ => return ty,
    };
    match parts.split_first() {
        Some((first, rest)) if rest.iter().all(|r| r.compact() == first.compact()) => Json::Arr(vec![Json::str(kind), simplify((*first).clone())]),
        _ => ty,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::Type;

    #[test]
    fn version_three_is_upgraded() {
        let src = r#"{"version":3,"serial":4,"lineage":"l","terraform_version":"0.11.14","modules":[
            {"path":["root"],"outputs":{"o":{"sensitive":true,"type":"list","value":["a","b"]}},"resources":{
                "null_resource.a.1":{"type":"null_resource","primary":{"id":"7","attributes":{"id":"7","triggers.%":"0"},"meta":{"schema_version":"2","x":1},"tainted":true},"deposed":[{"id":"6"}],"provider":"provider.null.other"},
                "data.null_data_source.d":{"primary":{"id":"s"}}}},
            {"path":["root","m"],"outputs":{},"resources":{"null_resource.b":{"primary":{"id":"8"},"provider":"module.m.provider.null"}}}]}"#;
        let s = State::parse(src).unwrap();
        assert_eq!((s.serial, &*s.lineage, &*s.version), (4, "l", "0.11.14"));
        assert_eq!(s.outputs["o"].ty, Type::List(std::sync::Arc::new(Type::Str)));
        let all: Vec<String> = s.resources.keys().map(ToString::to_string).collect();
        assert!(all.contains(&"null_resource.a[1]".to_string()) && all.contains(&"module.m.null_resource.b".to_string()) && all.contains(&"data.null_data_source.d".to_string()), "{all:?}");
        let (_, a) = s.resources.iter().find(|(a, _)| a.to_string() == "null_resource.a[1]").unwrap();
        let o = a.current.as_ref().unwrap();
        assert_eq!((o.tainted, o.schema_version, a.deposed.len(), &*a.provider), (true, 2, 1, "provider[\"registry.terraform.io/-/null\"].other"));
        assert_eq!(o.private, br#"{"x":1}"#);
    }

    #[test]
    fn older_maps_are_counted_differently() {
        let mut a: Attrs = [("tags.#", "1"), ("tags.x", "y"), ("l.#", "1"), ("l.0", "z"), ("e.#", "0")].map(|(k, v)| (k.to_string(), v.to_string())).into();
        collections(&mut a);
        assert_eq!(a.keys().map(|k| &**k).collect::<Vec<_>>(), ["l.#", "l.0", "tags.%", "tags.x"]);
    }

    #[test]
    fn broken_states_are_refused() {
        assert!(State::parse(r#"{"version":3,"modules":[{"path":["x"]}]}"#).unwrap_err().contains("invalid module path []string{\"x\"}"));
        assert!(State::parse(r#"{"version":3,"modules":[{"path":["root"],"resources":{"a":{}}}]}"#).is_err());
        assert!(State::parse(r#"{"version":0}"#).unwrap_err().contains("version number of zero"));
        assert!(State::parse("junk").unwrap_err().contains("byte offset 1."));
    }
}
