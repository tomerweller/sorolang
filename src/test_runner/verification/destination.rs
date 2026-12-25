//! Reports are published by contract name. Invalidate by source first, since
//! the contract may have changed names or no longer parse.
use super::*;
use crate::output::{ensure_dir, open_lock, remove_regular};

const ROOT: &str = "target/verification";

pub(super) struct Destination {
    pub dir: PathBuf,
    _writer: fs::File,
}

impl Destination {
    fn lock(dir: PathBuf) -> Result<Self> {
        ensure_dir(&dir)?;
        let writer = open_lock(&dir.join(".writer"))?;
        writer
            .try_lock()
            .map_err(|e| format!("cannot lock verification output {}: {e}", dir.display()))?;
        Ok(Self {
            dir,
            _writer: writer,
        })
    }

    pub fn clear(&self) -> Result<()> {
        let files = ["report.html", "counterexample.test.soro", "report.json"];
        collect_errors(files.map(|name| remove_regular(&self.dir.join(name))))
    }

    pub fn for_contract(contract: &str) -> Result<Self> {
        Self::lock(Path::new(ROOT).join(contract))
    }
}

fn collect_errors(results: impl IntoIterator<Item = Result<()>>) -> Result<()> {
    let errors: Vec<_> = results.into_iter().filter_map(Result::err).collect();
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors.join("\n"))
    }
}

#[derive(serde::Deserialize)]
struct Owner {
    source: PathBuf,
    contract: String,
}

fn belongs_to(dir: &Path, source: &Path) -> bool {
    let path = dir.join("report.json");
    if !fs::symlink_metadata(&path).is_ok_and(|m| m.is_file()) {
        return false;
    }
    let Ok(file) = fs::File::open(path) else {
        return false;
    };
    let Ok(owner) = serde_json::from_reader::<_, Owner>(std::io::BufReader::new(file)) else {
        return false;
    };
    dir.file_name() == Some(owner.contract.as_ref()) && owner.source == source
}

// Resolve the parent once for both lookup and publication. Two source
// symlinks can have different companions, so retain the final component.
pub(super) fn prepare(path: &Path) -> Result<PathBuf> {
    let mut source = std::path::absolute(path).map_err(err)?;
    if let (Some(name), Some(parent)) = (source.file_name(), source.parent())
        && let Ok(dir) = parent.canonicalize()
    {
        source = dir.join(name);
    }
    invalidate(&source).map_err(|e| format!("cannot invalidate prior verification output: {e}"))?;
    Ok(source)
}

// Only visit real, immediate children. Never construct an output path from
// report contents, and recheck ownership under the same lock used by writers.
fn invalidate(source: &Path) -> Result<()> {
    let root = Path::new(ROOT);
    if !root.try_exists().map_err(err)? {
        return Ok(());
    }
    ensure_dir(root)?;
    collect_errors(fs::read_dir(root).map_err(err)?.map(|entry| {
        let entry = entry.map_err(err)?;
        if entry.file_type().map_err(err)?.is_dir() && belongs_to(&entry.path(), source) {
            let output = Destination::lock(entry.path())?;
            if belongs_to(&output.dir, source) {
                output.clear()?;
            }
        }
        Ok(())
    }))
}
