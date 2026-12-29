//! Human-readable diffs, following Terraform's structured plan renderer.

use crate::hcl::valid_identifier;
use crate::json::Json;
use crate::schema::{Attr, Block, NestedAttrs, Nesting};
use crate::value::{go_quote, Str, Type, Value, SENSITIVE, V};
use std::collections::{BTreeMap, BTreeSet};

/// Expands `[bold]`-style tokens in a trusted template, or strips them.
pub fn color(s: &str, on: bool) -> String {
    const CODES: [(&str, &str); 10] = [
        ("reset", "0"), ("bold", "1"), ("underline", "4"), ("red", "31"), ("green", "32"),
        ("yellow", "33"), ("cyan", "36"), ("dark_gray", "90"), ("light_gray", "37"), ("light_magenta", "95"),
    ];
    let mut out = String::with_capacity(s.len());
    let mut rest = s;
    let mut used = false;
    while let Some(i) = rest.find('[') {
        out += &rest[..i];
        rest = &rest[i..];
        match CODES.iter().find(|(n, _)| rest[1..].strip_prefix(n).is_some_and(|r| r.starts_with(']'))) {
            Some((n, code)) => {
                if on {
                    out += &format!("\x1b[{code}m");
                    used = true;
                }
                rest = &rest[n.len() + 2..];
            }
            None => {
                out.push('[');
                rest = &rest[1..];
            }
        }
    }
    out += rest;
    if used {
        out += "\x1b[0m";
    }
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Action {
    NoOp,
    Create,
    Read,
    Update,
    DeleteThenCreate,
    CreateThenDelete,
    /// Replacements that leave the old object alone.
    ForgetThenCreate,
    CreateThenForget,
    Delete,
    Forget,
}

impl Action {
    pub fn symbol(self) -> &'static str {
        match self {
            Action::DeleteThenCreate => "[red]-[reset]/[green]+[reset]",
            Action::CreateThenDelete => "[green]+[reset]/[red]-[reset]",
            Action::ForgetThenCreate => "[red].[reset]/[green]+[reset]",
            Action::CreateThenForget => " [green]+[reset]/[red].[reset]",
            Action::Create => "  [green]+[reset]",
            Action::Delete => "  [red]-[reset]",
            Action::Forget => " [red].[reset]",
            Action::Read => " [cyan]<=[reset]",
            Action::Update => "  [yellow]~[reset]",
            Action::NoOp => "   ",
        }
    }

    pub fn is_replace(self) -> bool {
        matches!(self, Action::DeleteThenCreate | Action::CreateThenDelete) || self.leaves()
    }

    /// Replaces an object without destroying the old one.
    pub fn leaves(self) -> bool {
        matches!(self, Action::ForgetThenCreate | Action::CreateThenForget)
    }

    /// The new object of a replacement comes first.
    pub fn creates_first(self) -> bool {
        matches!(self, Action::CreateThenDelete | Action::CreateThenForget)
    }

    fn merge(self, next: Action) -> Action {
        match next {
            Action::NoOp => self,
            n if n != self => Action::Update,
            _ => self,
        }
    }
}

/// A step into a value.
#[derive(Clone, Debug)]
pub enum PStep {
    Attr(Str),
    Index(Value),
}

pub type Path = Vec<PStep>;

#[derive(Clone)]
struct Change<'a> {
    before: Option<&'a Value>,
    after: Option<&'a Value>,
    before_set: bool,
    after_set: bool,
    /// Set while showing the prior value of something now unknown.
    unknown: bool,
    kids_unknown: bool,
    see_through: bool,
    replace: Vec<&'a [PStep]>,
    modern: bool,
    /// Whether either side is a null that must not be revealed as such.
    veiled: (bool, bool),
}

fn norm(v: Option<&Value>) -> Option<&Value> {
    v.filter(|v| !v.is_null())
}

/// Equality of the JSON forms of two values, ignoring their exact types.
fn same(a: Option<&Value>, b: Option<&Value>) -> bool {
    match (norm(a), norm(b)) {
        (None, None) => true,
        (Some(a), Some(b)) => match (&a.v, &b.v) {
            (V::Seq(x), V::Seq(y)) => x.len() == y.len() && x.iter().zip(y.iter()).all(|(x, y)| same(Some(x), Some(y))),
            (V::Map(x), V::Map(y)) => {
                x.len() == y.len() && x.iter().zip(y.iter()).all(|((k, x), (l, y))| k == l && same(Some(x), Some(y)))
            }
            (V::Bool(x), V::Bool(y)) => x == y,
            (V::Num(x), V::Num(y)) => x == y,
            (V::Str(x), V::Str(y)) => x == y,
            (V::Unknown(_), V::Unknown(_)) => true,
            _ => false,
        },
        _ => false,
    }
}

fn veiled(v: Option<&Value>) -> bool {
    v.is_some_and(|v| v.is_null() && v.marks & SENSITIVE != 0)
}

impl<'a> Change<'a> {
    fn new(before: Option<&'a Value>, after: Option<&'a Value>, replace: Vec<&'a [PStep]>) -> Change<'a> {
        Change { before: norm(before), after: norm(after), before_set: false, after_set: false, unknown: false, kids_unknown: false, see_through: false, replace, modern: false, veiled: (veiled(before), veiled(after)) }
    }

    fn is_unknown(&self) -> bool {
        self.unknown || self.after.is_some_and(|a| !a.is_known())
    }

    fn after_known(&self) -> Option<&'a Value> {
        self.after.filter(|a| a.is_known())
    }

    fn sensitive(&self) -> (bool, bool) {
        let s = |v: Option<&Value>, null: bool| !self.see_through && (null || v.is_some_and(|v| v.marks & SENSITIVE != 0));
        (s(self.before, self.veiled.0), s(self.after, self.veiled.1))
    }

    fn replaces(&self) -> bool {
        self.replace.iter().any(|p| p.is_empty())
    }

    fn action(&self) -> Action {
        let after = self.after_known();
        let (b, a) = (self.before.is_some() || self.before_set, after.is_some() || self.after_set);
        match (b, a) {
            (false, true) => Action::Create,
            (true, false) => Action::Delete,
            _ if same(self.before, after) && self.before_set == self.after_set && self.sensitive().0 == self.sensitive().1 => Action::NoOp,
            _ => Action::Update,
        }
    }

    fn start(&self) -> Action {
        match (self.before, self.after_known()) {
            (None, Some(_)) => Action::Create,
            (Some(_), None) => Action::Delete,
            _ => Action::NoOp,
        }
    }

    fn as_delete(&self) -> Change<'a> {
        Change { after: None, after_set: false, unknown: false, veiled: (self.veiled.0, false), ..self.clone() }
    }

    fn as_create(&self) -> Change<'a> {
        Change { before: None, before_set: false, veiled: (false, self.veiled.1), ..self.clone() }
    }

    fn child(&self, before: Option<&'a Value>, after: Option<&'a Value>, step: impl Fn(&PStep) -> bool) -> Change<'a> {
        let replace = self.replace.iter().filter_map(|p| p.split_first().filter(|(s, _)| step(s)).map(|(_, r)| r)).collect();
        Change {
            before: norm(before), after: norm(after), before_set: before.is_some(), after_set: after.is_some(),
            unknown: self.kids_unknown, kids_unknown: false, see_through: false, replace, modern: self.modern,
            veiled: (veiled(before), veiled(after)),
        }
    }

    fn key(&self, k: &str) -> Change<'a> {
        let get = |v: Option<&'a Value>| v.and_then(|v| v.entries()).and_then(|m| m.get(k));
        self.child(get(self.before), get(self.after), |s| match s {
            PStep::Attr(n) => &**n == k,
            PStep::Index(i) => i.as_str() == Some(k),
        })
    }

    fn slices(&self) -> (&'a [Value], &'a [Value]) {
        (self.before.map_or(&[], |v| v.seq()), self.after.map_or(&[], |v| v.seq()))
    }

    fn index(&self, i: usize, j: usize) -> Change<'a> {
        let (b, a) = self.slices();
        self.child(b.get(i), a.get(j), |s| match s {
            PStep::Index(k) => k.as_num().is_none_or(|n| n.to_i64() == Some(i.min(j) as i64)),
            PStep::Attr(_) => false,
        })
    }

    fn keys(&self) -> BTreeSet<&'a Str> {
        [self.before, self.after].into_iter().flatten().filter_map(|v| v.entries()).flat_map(|m| m.keys()).collect()
    }
}

pub struct Diff {
    pub action: Action,
    replace: bool,
    r: R,
}

struct BlockSet {
    items: Vec<(String, Diff)>,
    replace: bool,
    sensitive: (bool, bool),
    unknown: bool,
}

enum R {
    Prim(Option<Value>, Option<Value>),
    Block(BTreeMap<Str, Diff>, BTreeMap<Str, BlockSet>),
    Map(BTreeMap<Str, Diff>, bool),
    Object(BTreeMap<Str, Diff>, bool),
    List(Vec<Diff>, bool),
    Set(Vec<Diff>, bool),
    Sensitive(Box<Diff>, bool, bool),
    SensitiveBlock(Box<Diff>, bool, bool),
    Unknown(Option<Box<Diff>>),
    TypeChange(Box<Diff>, Box<Diff>),
    WriteOnly(bool),
}

fn mk(action: Action, replace: bool, r: R) -> Diff {
    Diff { action, replace, r }
}

/// Handles sensitive and unknown values, which hide whatever is inside them.
fn special(c: &Change, block: bool, structural: bool, inner: &dyn Fn(&Change) -> Diff) -> Option<Diff> {
    let (bs, as_) = c.sensitive();
    if bs || as_ {
        let d = inner(&Change { see_through: true, ..c.clone() });
        let absent = c.before.is_none() && !c.before_set && c.after.is_none() && !c.after_set;
        let action = if d.action == Action::NoOp && bs != as_ && !absent { Action::Update } else { d.action };
        let d = Box::new(d);
        return Some(mk(action, c.replaces(), if block { R::SensitiveBlock(d, bs, as_) } else { R::Sensitive(d, bs, as_) }));
    }
    if !c.is_unknown() {
        return None;
    }
    let mut now = c.clone();
    now.after_set = true;
    let prior = c.before.filter(|b| b.is_known()).map(|_| Box::new(inner(&Change { kids_unknown: structural, ..c.as_delete() })));
    Some(mk(now.action(), c.replaces(), R::Unknown(prior)))
}

fn diff_type(c: &Change, ty: &Type) -> Diff {
    let mut c = c.clone();
    if !c.modern {
        let blank = |v: &&Value| v.as_str() != Some("");
        c.before = c.before.filter(blank);
        c.after = c.after.filter(blank);
    }
    if let Some(d) = special(&c, false, false, &|c| diff_type(c, ty)) {
        return d;
    }
    match ty {
        Type::Dyn => diff_plain(&c),
        Type::Bool | Type::Num | Type::Str => mk(c.action(), c.replaces(), R::Prim(c.before.cloned(), c.after.cloned())),
        Type::Object(o) => {
            let (attrs, action) = object(&c, o.attrs.iter().map(|(k, t)| (k, t)), &|c, t| diff_type(c, t));
            mk(action, c.replaces(), R::Object(attrs, true))
        }
        Type::Map(t) => {
            let (els, action) = elements(&c, &|c| diff_type(c, t));
            mk(action, c.replaces(), R::Map(els, false))
        }
        Type::List(t) => {
            let (els, action) = sequence(&c, &|c| diff_type(c, t), &|_| matches!(**t, Type::Object(_)));
            mk(action, c.replaces(), R::List(els, true))
        }
        Type::Tuple(ts) => {
            let mut action = c.start();
            let els = ts.iter().enumerate().map(|(i, t)| {
                let d = diff_type(&c.index(i, i), t);
                action = action.merge(d.action);
                d
            }).collect();
            mk(action, c.replaces(), R::List(els, true))
        }
        Type::Set(t) => {
            let (els, action) = set(&c, &|c| diff_type(c, t));
            mk(action, c.replaces(), R::Set(els, false))
        }
    }
}

fn object<'t, T: 't>(c: &Change, attrs: impl Iterator<Item = (&'t Str, &'t T)>, f: &dyn Fn(&Change, &T) -> Diff) -> (BTreeMap<Str, Diff>, Action) {
    let mut action = c.start();
    let mut out = BTreeMap::new();
    for (k, t) in attrs {
        let mut ch = c.key(k);
        (ch.before_set, ch.after_set) = (false, false);
        let d = f(&ch, t);
        if d.action == Action::NoOp && ch.before.is_none() && ch.after.is_none() {
            continue;
        }
        action = action.merge(d.action);
        out.insert(k.clone(), d);
    }
    (out, action)
}

fn elements(c: &Change, f: &dyn Fn(&Change) -> Diff) -> (BTreeMap<Str, Diff>, Action) {
    let mut action = c.start();
    let out = c.keys().into_iter().map(|k| {
        let d = f(&c.key(k));
        action = action.merge(d.action);
        (k.clone(), d)
    }).collect();
    (out, action)
}

/// Pairs up two lists through their longest common subsequence.
fn sequence(c: &Change, f: &dyn Fn(&Change) -> Diff, is_obj: &dyn Fn(&Value) -> bool) -> (Vec<Diff>, Action) {
    let (b, a) = c.slices();
    let mut action = c.start();
    let mut out = Vec::new();
    align(b, a, &|x, y| same(Some(x), Some(y)), is_obj, &mut |i, j| {
        let d = f(&c.index(i, j));
        action = action.merge(d.action);
        out.push(d);
    });
    (out, action)
}

fn align<T>(b: &[T], a: &[T], eq: &dyn Fn(&T, &T) -> bool, is_obj: &dyn Fn(&T) -> bool, f: &mut dyn FnMut(usize, usize)) {
    if b.len() == a.len() && !b.iter().all(|x| a.iter().any(|y| eq(x, y))) {
        return (0..b.len()).for_each(|i| f(i, i));
    }
    // Table of common subsequence lengths, indexed by prefix lengths.
    let w = a.len() + 1;
    let mut t = vec![0u32; (b.len() + 1) * w];
    for i in 1..=b.len() {
        for j in 1..=a.len() {
            t[i * w + j] = if eq(&b[i - 1], &a[j - 1]) { t[(i - 1) * w + j - 1] + 1 } else { t[(i - 1) * w + j].max(t[i * w + j - 1]) };
        }
    }
    let mut lcs = Vec::new();
    let (mut i, mut j) = (b.len(), a.len());
    while i > 0 && j > 0 {
        if eq(&b[i - 1], &a[j - 1]) {
            lcs.push(i - 1);
            i -= 1;
            j -= 1;
        } else if t[(i - 1) * w + j] > t[i * w + j - 1] {
            i -= 1;
        } else {
            j -= 1;
        }
    }
    lcs.reverse();
    let (mut i, mut j, mut l) = (0, 0, 0);
    while i < b.len() || j < a.len() {
        let common = |x: &T, l: usize| lcs.get(l).is_some_and(|k| eq(x, &b[*k]));
        while i < b.len() && !common(&b[i], l) {
            if is_obj(&b[i]) && a.get(j).is_some_and(|x| is_obj(x) && !common(x, l)) {
                f(i, j);
                j += 1;
            } else {
                f(i, a.len());
            }
            i += 1;
        }
        while j < a.len() && !common(&a[j], l) {
            f(b.len(), j);
            j += 1;
        }
        if l < lcs.len() {
            f(i, j);
            i += 1;
            j += 1;
            l += 1;
        }
    }
}

fn set(c: &Change, f: &dyn Fn(&Change) -> Diff) -> (Vec<Diff>, Action) {
    let (b, a) = c.slices();
    let mut action = c.start();
    let mut taken = vec![false; a.len()];
    let mut out = Vec::new();
    let mut add = |ch: Change| {
        let d = f(&ch);
        action = action.merge(d.action);
        out.push(d);
    };
    for (i, x) in b.iter().enumerate() {
        let m = a.iter().enumerate().position(|(j, y)| !taken[j] && same(Some(x), Some(y)) && x.marks == y.marks && y.is_known());
        if let Some(j) = m {
            taken[j] = true;
        }
        add(c.index(i, m.unwrap_or(a.len())));
    }
    for j in (0..a.len()).filter(|j| !taken[*j]) {
        add(c.index(b.len(), j));
    }
    (out, action)
}

fn diff_attr(c: &Change, a: &Attr) -> Diff {
    match &a.nested {
        Some(n) => diff_nested(c, n, n.nesting),
        None => diff_type(c, &a.ty),
    }
}

fn diff_nested(c: &Change, n: &NestedAttrs, mode: Nesting) -> Diff {
    if let Some(d) = special(c, false, true, &|c| diff_nested(c, n, mode)) {
        return d;
    }
    let one = |c: &Change| diff_nested(c, n, Nesting::Single);
    match mode {
        Nesting::Single | Nesting::Group => {
            let (mut attrs, action) = object(c, n.attrs.iter().filter(|(_, a)| !a.write_only), &diff_attr);
            write_only(&mut attrs, &n.attrs, c, action);
            mk(action, c.replaces(), R::Object(attrs, false))
        }
        Nesting::Map => {
            let (els, action) = elements(c, &one);
            mk(action, c.replaces(), R::Map(els, true))
        }
        Nesting::List => {
            let (els, action) = by_index(c, &one);
            mk(action, c.replaces(), R::List(els, false))
        }
        Nesting::Set => {
            let (els, action) = set(c, &one);
            mk(action, c.replaces(), R::Set(els, true))
        }
    }
}

fn by_index(c: &Change, f: &dyn Fn(&Change) -> Diff) -> (Vec<Diff>, Action) {
    let (b, a) = c.slices();
    let mut action = c.start();
    let out = (0..b.len().max(a.len())).map(|i| {
        let d = f(&c.index(i, i));
        action = action.merge(d.action);
        d
    }).collect();
    (out, action)
}

fn write_only(out: &mut BTreeMap<Str, Diff>, attrs: &BTreeMap<Str, Attr>, c: &Change, action: Action) {
    for (k, _) in attrs.iter().filter(|(_, a)| a.write_only) {
        let shown = if action == Action::Update { Action::NoOp } else { action };
        out.insert(k.clone(), mk(shown, c.replaces(), R::WriteOnly({
            let (before, after) = c.sensitive();
            before || after
        })));
    }
}

/// Newer schema features mean empty strings are meaningful.
fn modern(b: &Block) -> bool {
    b.blocks.values().any(|n| matches!(n.nesting, Nesting::Map | Nesting::Group))
        || b.attrs.values().any(|a| {
            a.nested.is_some() || a.ty.has_dyn() || matches!(a.ty, Type::Tuple(_) | Type::Object(_))
                || a.ty.elem().and_then(|e| e.elem()).is_some_and(|e| !e.is_primitive())
        })
}

fn diff_block(c: &Change, b: &Block) -> Diff {
    if let Some(d) = special(c, true, true, &|c| diff_block(c, b)) {
        return d;
    }
    let c = Change { modern: c.modern || modern(b), ..c.clone() };
    let (mut attrs, mut action) = object(&c, b.attrs.iter().filter(|(_, a)| !a.write_only), &diff_attr);
    let mut blocks = BTreeMap::new();
    for (k, nb) in &b.blocks {
        let ch = c.key(k);
        let one = |c: &Change| diff_block(c, &nb.block);
        let plain = |(v, a): (Vec<Diff>, Action)| (v.into_iter().map(|d| (String::new(), d)).collect(), a);
        // Marks on the block collection hide its contents item by item.
        let open = Change { see_through: true, ..ch.clone() };
        let (items, act): (Vec<(String, Diff)>, _) = match nb.nesting {
            Nesting::Single | Nesting::Group => {
                let d = one(&ch);
                let a = d.action;
                (vec![(String::new(), d)], a)
            }
            Nesting::List => plain(by_index(&open, &one)),
            Nesting::Set => plain(set(&open, &one)),
            Nesting::Map => {
                let (m, a) = elements(&open, &one);
                (m.into_iter().map(|(k, d)| (format!(" {}", go_quote(&k)), d)).collect(), a)
            }
        };
        let single = matches!(nb.nesting, Nesting::Single | Nesting::Group);
        let unknown = ch.is_unknown() && !single;
        if act == Action::NoOp && ch.before.is_none() && ch.after.is_none() && !unknown {
            continue;
        }
        action = action.merge(act);
        blocks.insert(k.clone(), BlockSet { items, replace: ch.replaces(), sensitive: if single { (false, false) } else { ch.sensitive() }, unknown });
    }
    write_only(&mut attrs, &b.attrs, &c, action);
    mk(action, c.replaces(), R::Block(attrs, blocks))
}

/// Diff of a value with no schema, compared by the shape of its data.
fn diff_plain(c: &Change) -> Diff {
    if let Some(d) = special(c, false, false, &diff_plain) {
        return mk(d.action, false, d.r);
    }
    let kind = |v: Option<&Value>| match v.map(|v| &v.v) {
        None | Some(V::Null | V::Unknown(_)) => 0,
        Some(V::Bool(_)) => 1,
        Some(V::Num(_)) => 2,
        Some(V::Str(_)) => 3,
        Some(V::Seq(_)) => 4,
        Some(V::Map(_)) => 5,
    };
    let (b, a) = (kind(c.before), kind(c.after));
    if b != a && !(a == 0 && !c.after_set) && !(b == 0 && !c.before_set) {
        return mk(Action::Update, false, R::TypeChange(Box::new(diff_plain(&c.as_delete())), Box::new(diff_plain(&c.as_create()))));
    }
    match b.max(a) {
        5 => {
            let (els, action) = elements(c, &diff_plain);
            mk(action, false, R::Object(els, true))
        }
        4 => {
            let (els, action) = sequence(c, &diff_plain, &|v| v.entries().is_some());
            mk(action, false, R::List(els, true))
        }
        _ => {
            let action = match (c.before.is_some() || c.before_set, c.after.is_some() || c.after_set) {
                (false, true) => Action::Create,
                (true, false) => Action::Delete,
                _ if same(c.before, c.after) => Action::NoOp,
                _ => Action::Update,
            };
            mk(action, false, R::Prim(c.before.cloned(), c.after.cloned()))
        }
    }
}

pub fn resource(b: &Block, before: &Value, after: &Value, replace: &[Path]) -> Diff {
    diff_block(&Change::new(Some(before), Some(after), replace.iter().map(|p| &p[..]).collect()), b)
}

/// An unchanged value shown with its full type.
pub fn typed(v: &Value) -> Diff {
    diff_type(&Change::new(Some(v), Some(v), Vec::new()), &v.ty)
}

pub fn output(before: Option<&Value>, after: Option<&Value>) -> Diff {
    diff_plain(&Change::new(before, after, Vec::new()))
}

#[derive(Clone, Copy, Default)]
pub struct Opts {
    pub color: bool,
    pub show_unchanged: bool,
    pub hide_symbols: bool,
    pub no_null: bool,
    pub force: bool,
    pub forbid: bool,
}

fn ind(n: usize) -> String {
    "    ".repeat(n)
}

fn name(k: &str) -> String {
    if valid_identifier(k) { k.into() } else { go_quote(k) }
}

fn pad(s: &str, n: usize) -> String {
    format!("{s}{}", " ".repeat(n.saturating_sub(s.len())))
}

impl Opts {
    fn sym(&self, a: Action) -> String {
        if self.hide_symbols { String::new() } else { format!("{} ", color(a.symbol(), self.color)) }
    }

    fn null(&self, a: Action) -> String {
        if !self.no_null && a == Action::Delete { color(" [dark_gray]-> null[reset]", self.color) } else { String::new() }
    }

    fn forces(&self, r: bool) -> String {
        if (r || self.force) && !self.forbid { color(" [red]# forces replacement[reset]", self.color) } else { String::new() }
    }

    fn hidden(&self, what: &str, n: usize) -> String {
        color(&format!("[dark_gray]# ({n} unchanged {what}{} hidden)[reset]", if n == 1 { "" } else { "s" }), self.color)
    }

    fn arrow(&self) -> String {
        color("[yellow]->[reset]", self.color)
    }
}

fn important(k: &str) -> bool {
    matches!(k, "id" | "name" | "tags")
}

impl Diff {
    fn warnings(&self, i: usize, o: Opts) -> String {
        let (R::Sensitive(d, b, a) | R::SensitiveBlock(d, b, a)) = &self.r else { return String::new() };
        if b == a || matches!(d.action, Action::Create | Action::Delete) {
            return String::new();
        }
        let thing = if matches!(self.r, R::SensitiveBlock(..)) { "block" } else { "attribute value" };
        let mut w = if *b {
            format!("  # [yellow]Warning[reset]: this {thing} will no longer be marked as sensitive\n{}  # after applying this change.", ind(i))
        } else {
            format!("  # [yellow]Warning[reset]: this {thing} will be marked as sensitive and will not\n{}  # display in UI output after applying this change.", ind(i))
        };
        if d.action == Action::NoOp {
            w += " The value is unchanged.";
        }
        format!("{}{}\n", ind(i), color(&w, o.color))
    }

    pub fn render(&self, i: usize, o: Opts) -> String {
        let (act, forces) = (self.action, o.forces(self.replace));
        let close = |c: char, o: Opts| format!("{}{}{c}", ind(i), o.sym(Action::NoOp));
        match &self.r {
            R::Prim(b, a) => prim(self, b.as_ref(), a.as_ref(), i, o),
            R::WriteOnly(s) => format!("({}write-only attribute){}{forces}", if *s { "sensitive, " } else { "" }, o.null(act)),
            R::Sensitive(..) => format!("(sensitive value){}{forces}", o.null(act)),
            R::SensitiveBlock(..) => {
                let p = format!("{}{}", ind(i + 1), o.sym(Action::NoOp));
                format!("{{{forces}\n{p}# At least one attribute in this block is (or was) sensitive,\n{p}# so its contents will not be displayed.\n{}", close('}', o))
            }
            R::Unknown(prior) => match prior {
                Some(p) if act != Action::Create => {
                    let bo = Opts { no_null: true, forbid: o.forbid || self.replace, ..o };
                    format!("{} -> (known after apply){forces}", p.render(i, bo))
                }
                _ => format!("(known after apply){forces}"),
            },
            R::TypeChange(b, a) => {
                let o = Opts { no_null: true, ..o };
                format!("{} {} {}", b.render(i, o), o.arrow(), a.render(i, o))
            }
            R::Object(attrs, plain) => {
                if attrs.is_empty() {
                    return format!("{{}}{}{forces}", o.null(act));
                }
                let ao = Opts { no_null: *plain, ..o };
                format!("{{{forces}\n{}{}{}", rows(attrs, i, o, ao), close('}', o), o.null(act))
            }
            R::Map(els, nested) => {
                let own = o.forces(self.replace && !nested);
                if els.is_empty() {
                    return format!("{{}}{}{own}", o.null(act));
                }
                let eo = Opts { no_null: act == Action::Delete || *nested, force: self.replace && *nested, ..o };
                let w = els.keys().map(|k| go_quote(k).len()).max().unwrap_or(0);
                let (mut out, mut hidden) = (format!("{{{own}\n"), 0);
                for (k, d) in els {
                    if d.action == Action::NoOp && !o.show_unchanged {
                        hidden += 1;
                        continue;
                    }
                    let comma = if matches!(d.r, R::Object(..)) { "," } else { "" };
                    let key = if *nested { go_quote(k) } else { pad(&go_quote(k), w) };
                    out += &format!("{}{}{}{key} = {}{comma}\n", d.warnings(i + 1, o), ind(i + 1), eo.sym(d.action), d.render(i + 1, eo));
                }
                if hidden > 0 {
                    out += &format!("{}{}{}\n", ind(i + 1), o.sym(Action::NoOp), o.hidden("element", hidden));
                }
                format!("{out}{}{}", close('}', o), o.null(act))
            }
            R::Set(els, nested) => {
                let own = o.forces(self.replace && !nested);
                if els.is_empty() {
                    return format!("[]{}{own}", o.null(act));
                }
                let eo = Opts { no_null: true, force: self.replace && *nested, ..o };
                let (mut out, mut hidden) = (format!("[{own}\n"), 0);
                for d in els {
                    if d.action == Action::NoOp && !o.show_unchanged {
                        hidden += 1;
                        continue;
                    }
                    out += &format!("{}{}{}{},\n", d.warnings(i + 1, o), ind(i + 1), eo.sym(d.action), d.render(i + 1, eo));
                }
                if hidden > 0 {
                    out += &format!("{}{}{}\n", ind(i + 1), o.sym(Action::NoOp), o.hidden("element", hidden));
                }
                format!("{out}{}{}", close(']', o), o.null(act))
            }
            R::List(els, context) => {
                if els.is_empty() {
                    return format!("[]{}{forces}", o.null(act));
                }
                let eo = Opts { no_null: true, ..o };
                let uo = Opts { show_unchanged: true, ..o };
                let mut out = format!("[{forces}\n");
                let mut quiet: Vec<&Diff> = Vec::new();
                let mut next = false;
                for d in els {
                    if d.action == Action::NoOp && !next && !o.show_unchanged {
                        quiet.push(d);
                        continue;
                    }
                    next = false;
                    let mut lo = eo;
                    if *context {
                        if quiet.len() > 1 {
                            out += &format!("{}{}{}\n", ind(i + 1), o.sym(Action::NoOp), o.hidden("element", quiet.len() - 1));
                        }
                        if let Some(l) = quiet.last() {
                            out += &format!("{}{}{},\n", ind(i + 1), o.sym(l.action), l.render(i + 1, uo));
                        }
                        quiet.clear();
                        if d.action == Action::NoOp {
                            lo = uo;
                        } else {
                            next = true;
                        }
                    }
                    out += &format!("{}{}{}{},\n", d.warnings(i + 1, lo), ind(i + 1), lo.sym(d.action), d.render(i + 1, lo));
                }
                if !quiet.is_empty() {
                    out += &format!("{}{}{}\n", ind(i + 1), o.sym(Action::NoOp), o.hidden("element", quiet.len()));
                }
                format!("{out}{}{}", close(']', o), o.null(act))
            }
            R::Block(attrs, blocks) => {
                if attrs.is_empty() && blocks.is_empty() {
                    return format!("{{}}{forces}");
                }
                let mut out = format!("{{{forces}\n{}", rows(attrs, i, o, o));
                let mut hidden = 0;
                for (k, set) in blocks {
                    let mut found = false;
                    let (bs, as_) = set.sensitive;
                    let unknown = set.unknown.then(|| mk(act, false, R::Unknown(None)));
                    let items = unknown.iter().map(|d| ("", d)).chain(set.items.iter().map(|(k, d)| (k.as_str(), d)));
                    for (label, d) in items {
                        let covered = match d.action {
                            Action::Create => as_,
                            Action::Delete => bs,
                            _ => bs || as_,
                        };
                        let shown = if covered && d.action == Action::NoOp && bs != as_ { Action::Update } else { d.action };
                        if shown == Action::NoOp && !o.show_unchanged {
                            hidden += 1;
                            continue;
                        }
                        if !found && !attrs.is_empty() {
                            out.push('\n');
                            found = true;
                        }
                        let bo = Opts { force: set.replace, ..o };
                        let text = if covered {
                            let p = format!("{}{}", ind(i + 2), bo.sym(Action::NoOp));
                            format!("{{{}\n{p}# At least one attribute in this block is (or was) sensitive,\n{p}# so its contents will not be displayed.\n{}{}}}", bo.forces(d.replace), ind(i + 1), bo.sym(Action::NoOp))
                        } else {
                            d.render(i + 1, bo)
                        };
                        out += &format!("{}{}{}{}{label} {text}\n", d.warnings(i + 1, bo), ind(i + 1), bo.sym(shown), name(k));
                    }
                }
                if hidden > 0 {
                    out += &format!("\n{}{}{}\n", ind(i + 1), o.sym(Action::NoOp), o.hidden("block", hidden));
                }
                out + &close('}', o)
            }
        }
    }
}

fn rows(attrs: &BTreeMap<Str, Diff>, i: usize, o: Opts, ao: Opts) -> String {
    let w = attrs.keys().map(|k| name(k).len()).max().unwrap_or(0);
    let (mut out, mut hidden) = (String::new(), 0);
    for (k, d) in attrs {
        let mut lo = ao;
        if important(k) {
            lo.show_unchanged = true;
        } else if d.action == Action::NoOp && !o.show_unchanged {
            hidden += 1;
            continue;
        }
        out += &format!("{}{}{}{} = {}\n", d.warnings(i + 1, lo), ind(i + 1), lo.sym(d.action), pad(&name(k), w), d.render(i + 1, lo));
    }
    if hidden > 0 {
        out += &format!("{}{}{}\n", ind(i + 1), o.sym(Action::NoOp), o.hidden("attribute", hidden));
    }
    out
}

fn prim(d: &Diff, b: Option<&Value>, a: Option<&Value>, i: usize, o: Opts) -> String {
    let forces = o.forces(d.replace);
    let null = || color("[dark_gray]null[reset]", o.color);
    let simple = |v: Option<&Value>| match v.map(|v| &v.v) {
        Some(V::Bool(x)) => x.to_string(),
        Some(V::Num(x)) => x.to_string(),
        Some(V::Str(x)) => go_quote(x),
        _ => null(),
    };
    let text = |v: Option<&Value>| v.and_then(|v| v.as_str()).map(String::from);
    let as_json = |s: &Option<String>| {
        let s = s.as_deref().filter(|s| s.starts_with(['{', '[']))?;
        Json::parse(s).ok().map(|j| Value::from_plain_json(&j))
    };
    let (bs, as_) = (text(b), text(a));
    let (bj, aj) = (as_json(&bs), as_json(&as_));
    let multi = |s: &Option<String>| s.as_ref().is_some_and(|s| s.contains('\n'));
    let line = |act: Action, l: &str| format!("{}{}{l}", ind(i + 1), o.sym(act));
    let heredoc = |lines: Vec<String>| {
        format!("<<-EOT{forces}\n{}\n{}{}EOT{}", lines.join("\n"), ind(i), o.sym(Action::NoOp), o.null(d.action))
    };
    match d.action {
        Action::Update => {
            if let (Some(x), Some(y)) = (&bj, &aj) {
                return json_string(d, Some(x), Some(y), i, o);
            }
            if bj.is_some() || aj.is_some() {
                let part = |act, b: Option<&Value>, a: Option<&Value>| mk(act, false, R::Prim(b.cloned(), a.cloned()));
                let o = Opts { no_null: true, ..o };
                return format!("{} {} {}", part(Action::Delete, b, None).render(i, o), o.arrow(), part(Action::Create, None, a).render(i, o));
            }
            if !multi(&bs) && !multi(&as_) {
                return format!("{} {} {}{forces}", simple(b), o.arrow(), simple(a));
            }
            let trim = |s: &Option<String>| match s {
                Some(s) if s.contains('\n') => s.trim().to_string(),
                Some(s) => s.clone(),
                None => String::new(),
            };
            let (bt, at) = (trim(&bs), trim(&as_));
            let (bl, al): (Vec<&str>, Vec<&str>) = (bt.split('\n').collect(), at.split('\n').collect());
            let mut out = Vec::new();
            align(&bl, &al, &|x, y| x == y, &|_| false, &mut |x, y| match (bl.get(x), al.get(y)) {
                (Some(p), Some(q)) if p == q => out.push(line(Action::NoOp, p)),
                (p, q) => {
                    out.extend(p.map(|p| line(Action::Delete, p)));
                    out.extend(q.map(|q| line(Action::Create, q)));
                }
            });
            heredoc(out)
        }
        act => {
            let (v, s, j) = if act == Action::Delete { (b, &bs, &bj) } else { (a, &as_, &aj) };
            if j.is_some() {
                return json_string(d, bj.as_ref().filter(|_| act != Action::Create), aj.as_ref().filter(|_| act != Action::Delete), i, o);
            }
            match s {
                Some(s) if s.contains('\n') => heredoc(s.trim().split('\n').map(|l| line(Action::NoOp, l)).collect()),
                _ if v.is_none() && s.is_none() => format!("{}{forces}", null()),
                _ => format!("{}{}{forces}", simple(v), o.null(act)),
            }
        }
    }
}

fn json_string(d: &Diff, b: Option<&Value>, a: Option<&Value>, i: usize, o: Opts) -> String {
    let mut c = Change::new(b, a, Vec::new());
    (c.before_set, c.after_set) = (d.action != Action::Create, d.action != Action::Delete);
    let j = diff_plain(&c);
    let mut jo = Opts { no_null: true, ..o };
    let (mut act, mut space, mut forces) = (d.action, "", String::new());
    if j.action == Action::NoOp && d.action == Action::Update {
        space = if d.replace { " # whitespace changes force replacement" } else { " # whitespace changes" };
        jo.show_unchanged = true;
        act = Action::NoOp;
    } else {
        forces = o.forces(d.replace);
    }
    let text = j.render(i + 1, jo);
    if matches!(d.action, Action::Create | Action::Delete) {
        act = Action::NoOp;
    }
    if text.contains('\n') {
        format!("jsonencode({space}\n{}{}{text}{forces}\n{}{}){}", ind(i + 1), o.sym(act), ind(i), o.sym(Action::NoOp), o.null(d.action))
    } else {
        format!("jsonencode({text}){space}{forces}")
    }
}

/// Greedy word wrap that never splits words, as used for prose.
pub fn wrap(text: &str, width: usize) -> String {
    let one = |line: &str| {
        let (mut out, mut n) = (String::new(), 0);
        for word in line.split(' ') {
            let w = word.chars().count();
            if n > 0 && n + 1 + w > width {
                out.push('\n');
                n = 0;
            } else if !out.is_empty() {
                out.push(' ');
                n += 1;
            }
            out += word;
            n += w;
        }
        out
    };
    text.split('\n').map(|l| if l.starts_with(' ') { l.to_string() } else { one(l) }).collect::<Vec<_>>().join("\n")
}

/// Expression-like form used by `terraform output` and the console.
pub fn console(v: &Value, i: usize) -> String {
    if v.marks & SENSITIVE != 0 {
        return "(sensitive value)".into();
    }
    if v.marks & crate::value::EPHEMERAL != 0 {
        return "(ephemeral value)".into();
    }
    let pad = "  ".repeat(i);
    match (&v.v, &v.ty) {
        (V::Unknown(_), _) => "(known after apply)".into(),
        (V::Null, t) => match t {
            Type::Dyn => "null".into(),
            Type::Str => "tostring(null)".into(),
            Type::Num => "tonumber(null)".into(),
            Type::Bool => "tobool(null)".into(),
            Type::List(e) => format!("tolist(null) /* of {} */", e.friendly()),
            Type::Set(e) => format!("toset(null) /* of {} */", e.friendly()),
            Type::Map(e) => format!("tomap(null) /* of {} */", e.friendly()),
            t => format!("null /* {} */", t.friendly()),
        },
        (V::Bool(b), _) => b.to_string(),
        (V::Num(n), _) => n.to_string(),
        (V::Str(s), _) if s.contains('\n') => {
            let mut mark = "EOT".to_string();
            while s.split('\n').any(|l| l.trim() == mark) {
                mark.push('_');
            }
            let body: String = s.split('\n').map(|l| format!("{pad}{l}\n")).collect();
            format!("{}{mark}\n{body}{pad}{mark}", if i > 0 { "<<-" } else { "<<" })
        }
        (V::Str(s), _) => go_quote(s),
        (V::Seq(s), t) => {
            let body = if s.is_empty() {
                "[]".to_string()
            } else {
                format!("[\n{}{pad}]", s.iter().map(|e| format!("{pad}  {},\n", console(e, i + 1))).collect::<String>())
            };
            match t {
                Type::List(_) => format!("tolist({body})"),
                Type::Set(_) => format!("toset({body})"),
                _ => body,
            }
        }
        (V::Map(m), t) => {
            let body = if m.is_empty() {
                "{}".to_string()
            } else {
                format!("{{\n{}{pad}}}", m.iter().map(|(k, e)| format!("{pad}  {} = {}\n", go_quote(k), console(e, i + 1))).collect::<String>())
            };
            if matches!(t, Type::Map(_)) { format!("tomap({body})") } else { body }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn d(b: &str, a: &str) -> String {
        let v = |s: &str| (!s.is_empty()).then(|| Value::from_plain_json(&Json::parse(s).unwrap()));
        output(v(b).as_ref(), v(a).as_ref()).render(0, Opts::default())
    }

    #[test]
    fn lists_show_context_around_changes() {
        assert_eq!(d("[1,2,3,4]", "[1,2,9,3,4]"), "[\n        # (1 unchanged element hidden)\n        2,\n      + 9,\n        3,\n        # (1 unchanged element hidden)\n    ]");
        assert_eq!(d("{\"a\":1}", "{\"a\":\"x\"}"), "{\n      ~ a = 1 -> \"x\"\n    }");
    }

    #[test]
    fn json_strings_are_diffed_structurally() {
        assert_eq!(d(r#""{\"a\":1}""#, r#""{\"a\":2}""#), "jsonencode(\n      ~ {\n          ~ a = 1 -> 2\n        }\n    )");
        assert_eq!(d(r#""{\"a\":1}""#, r#""{ \"a\":1}""#), "jsonencode( # whitespace changes\n        {\n            a = 1\n        }\n    )");
    }

    #[test]
    fn color_tokens_leave_user_text_alone() {
        assert_eq!(color("[bold]x[0] [reset][nope]", false), "x[0] [nope]");
        assert_eq!(color("[red]x", true), "\x1b[31mx\x1b[0m");
        assert_eq!(wrap("aa bb cc", 5), "aa bb\ncc");
    }
}
