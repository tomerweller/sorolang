//! A report is published by contract name, but a broken input may no longer
//! have a name. Use the last report's source path to invalidate it in that case.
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

    fn clear(&self) -> Result<()> {
        let files = ["report.html", "counterexample.test.soro", "report.json"];
        collect_errors(files.map(|name| remove_regular(&self.dir.join(name))))
    }

    pub fn begin(contract: &str) -> Result<Self> {
        let output = Self::lock(Path::new(ROOT).join(contract))?;
        output.clear()?;
        Ok(output)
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

// Keep the final component: two source symlinks can have different companions.
fn source_path(path: &Path) -> std::io::Result<PathBuf> {
    let path = std::path::absolute(path)?;
    if let (Some(name), Some(parent)) = (path.file_name(), path.parent())
        && let Ok(dir) = parent.canonicalize()
    {
        return Ok(dir.join(name));
    }
    Ok(path)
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
    dir.file_name() == Some(owner.contract.as_ref())
        && source_path(&owner.source).is_ok_and(|p| p == source)
}

// Only visit real, immediate children. Never construct an output path from
// report contents, and recheck ownership under the same lock used by writers.
fn invalidate(path: &Path) -> Result<()> {
    let root = Path::new(ROOT);
    if !root.try_exists().map_err(err)? {
        return Ok(());
    }
    ensure_dir(root)?;
    let source = source_path(path).map_err(err)?;
    collect_errors(fs::read_dir(root).map_err(err)?.map(|entry| {
        let entry = entry.map_err(err)?;
        if entry.file_type().map_err(err)?.is_dir() && belongs_to(&entry.path(), &source) {
            let output = Destination::lock(entry.path())?;
            if belongs_to(&output.dir, &source) {
                output.clear()?;
            }
        }
        Ok(())
    }))
}

pub(super) fn input_error(path: &Path, error: String) -> String {
    match invalidate(path) {
        Ok(()) => error,
        Err(e) => format!("{error}\ncannot invalidate prior verification output: {e}"),
    }
}
