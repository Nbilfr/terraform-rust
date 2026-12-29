//! Addresses of objects in a stack.

use crate::value::Value;

/// Path of embedded stack names from the main stack.
pub type StackPath = Vec<String>;

pub fn stack_name(path: &[String]) -> String {
    if path.is_empty() {
        return "<main>".into();
    }
    path.iter().map(|n| format!("stack.{n}")).collect::<Vec<_>>().join(".")
}

/// An object of one stack, as written from the main one.
pub fn in_stack(path: &[String], item: &str) -> String {
    if path.is_empty() { item.into() } else { format!("{}.{item}", stack_name(path)) }
}

/// The key of one of several instances.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Key {
    None,
    Int(i64),
    Str(String),
    /// Stands for instances that are not known yet.
    Wildcard,
}

impl Key {
    pub fn value(&self) -> Value {
        match self {
            Key::Int(i) => Value::int(*i),
            Key::Str(s) => Value::str(s),
            _ => Value::null(crate::value::Type::Str),
        }
    }
}

impl std::fmt::Display for Key {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Key::None => Ok(()),
            Key::Int(i) => write!(f, "[{i}]"),
            Key::Str(s) => write!(f, "[{}]", crate::value::go_quote(s)),
            Key::Wildcard => f.write_str("[*]"),
        }
    }
}
