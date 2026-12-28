//! Lock the source before any contract output. A source can change names,
//! and different sources can publish under the same contract name.
use super::*;
use crate::output::{ensure_dir, open_lock, remove_regular};

const ROOT: &str = "target/verification";

pub(super) fn lock_source(source: &Path) -> Result<fs::File> {
    let root = Path::new(ROOT);
    ensure_dir(root)?;
    let key = hex::encode(digest(source.as_os_str().as_encoded_bytes()));
    let lock = open_lock(&root.join(format!(".source-{key}")))?;
    lock.try_lock()
        .map_err(|e| format!("cannot lock verification source {}: {e}", source.display()))?;
    Ok(lock)
}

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

// Only visit real, immediate children. Never construct an output path from
// report contents, and recheck ownership under the same lock used by writers.
pub(super) fn invalidate(source: &Path) -> Result<()> {
    let root = Path::new(ROOT);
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
