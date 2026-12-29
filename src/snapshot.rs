//! The configuration files carried inside a saved plan, which stand in for
//! whatever is on disk while that plan is looked at or applied.

use std::collections::BTreeMap;
use std::path::{Component, Path, PathBuf};
use std::sync::RwLock;

/// One module as it was when the plan was made.
#[derive(Clone, Debug, Default)]
pub struct Module {
    pub dir: String,
    pub source: String,
    pub version: Option<String>,
    pub files: BTreeMap<String, Vec<u8>>,
}

/// Modules by their dotted path, the root one under the empty name.
pub type Snapshot = BTreeMap<String, Module>;

static ACTIVE: RwLock<Option<Snapshot>> = RwLock::new(None);

/// Makes configuration be read from `s` from here on.
pub fn activate(s: Snapshot) {
    *ACTIVE.write().unwrap_or_else(|e| e.into_inner()) = Some(s);
}

fn with<T>(f: impl FnOnce(&Snapshot) -> T) -> Option<T> {
    ACTIVE.read().unwrap_or_else(|e| e.into_inner()).as_ref().map(f)
}

pub fn active() -> Option<Snapshot> {
    with(Snapshot::clone)
}

/// The same directory however it was written.
fn plain(p: &Path) -> PathBuf {
    p.components().filter(|c| *c != Component::CurDir).collect()
}

/// The files of a directory, if configuration comes from a snapshot.
pub fn list(dir: &Path) -> Option<Vec<PathBuf>> {
    with(|s| {
        let want = plain(dir);
        s.values().find(|m| plain(Path::new(&m.dir)) == want).map(|m| m.files.keys().map(|f| dir.join(f)).collect())
    })
    .map(Option::unwrap_or_default)
}

/// One file's content, if configuration comes from a snapshot.
pub fn read(path: &Path) -> Option<std::io::Result<Vec<u8>>> {
    with(|s| {
        let dir = plain(path.parent().unwrap_or(Path::new("")));
        let name = path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
        s.values().find(|m| plain(Path::new(&m.dir)) == dir).and_then(|m| m.files.get(&name)).cloned().ok_or_else(|| std::io::Error::from(std::io::ErrorKind::NotFound))
    })
}
