//! Virtual-offset source map and structured compiler diagnostics.

/// Identifier for a source file tracked by a [`SourceMap`].
/// `FileId(0)` is always the root source; imported files receive sequential IDs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FileId(pub u32);

/// Machine-readable classification for compiler diagnostics so callers can
/// match on error causes without parsing rendered text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    /// A general syntax, module, type, or backend error.
    General,
    /// A host import or feature unavailable on the requested target protocol.
    UnsupportedProtocol(u32),
}

/// A structured compiler error anchored to a virtual offset in a [`SourceMap`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    /// Virtual byte offset into the active [`SourceMap`].
    pub at: usize,
    /// Machine-readable error classification.
    pub kind: ErrorKind,
    /// Human-readable error message without a location prefix.
    pub message: String,
}

impl Diagnostic {
    /// Construct a general diagnostic at virtual offset `at`.
    pub fn new(at: usize, message: impl Into<String>) -> Self {
        Self {
            at,
            kind: ErrorKind::General,
            message: message.into(),
        }
    }

    /// Construct a protocol-unavailability diagnostic for `protocol`.
    pub fn unsupported_protocol(protocol: u32, message: impl Into<String>) -> Self {
        Self {
            at: 0,
            kind: ErrorKind::UnsupportedProtocol(protocol),
            message: message.into(),
        }
    }

    /// Drop classification metadata when adapting to `(usize, String)` callers.
    pub fn into_pair(self) -> (usize, String) {
        (self.at, self.message)
    }
}

impl From<(usize, String)> for Diagnostic {
    fn from((at, message): (usize, String)) -> Self {
        Self::new(at, message)
    }
}

#[derive(Clone, Debug)]
struct SourceFile {
    label: Option<String>,
    text: String,
    base: usize,
    imported_at: Option<usize>,
}

/// Maps non-overlapping virtual byte offsets back to the root or imported file
/// and 1-based line/column where a token originated.
#[derive(Clone, Debug)]
pub struct SourceMap {
    files: Vec<SourceFile>,
    next_base: usize,
}

impl SourceMap {
    /// Create a source map rooted at `text` with virtual offset `0`.
    pub fn new(text: impl Into<String>) -> Self {
        let text = text.into();
        let next_base = text.len() + 1;
        Self {
            files: vec![SourceFile {
                label: None,
                text,
                base: 0,
                imported_at: None,
            }],
            next_base,
        }
    }

    /// Register an imported file and return its non-overlapping virtual base offset.
    pub fn add(&mut self, label: String, text: String, imported_at: usize) -> usize {
        let base = self.next_base;
        self.next_base = base + text.len() + 1;
        self.files.push(SourceFile {
            label: Some(label),
            text,
            base,
            imported_at: Some(imported_at),
        });
        base
    }

    /// Return the [`FileId`] whose virtual offset range contains `at`.
    pub fn file(&self, at: usize) -> FileId {
        let idx = self
            .files
            .partition_point(|f| f.base <= at)
            .saturating_sub(1);
        FileId(idx as u32)
    }

    /// Render a diagnostic at `at`, delegating root-file formatting to `format_root`.
    pub fn format_with(
        &self,
        at: usize,
        msg: &str,
        format_root: impl FnOnce(usize) -> String,
    ) -> String {
        let mut chain = Vec::new();
        let mut cur = at;
        loop {
            let file = &self.files[self.file(cur).0 as usize];
            match &file.label {
                Some(label) => {
                    let (line, col) = line_col(&file.text, cur - file.base);
                    chain.push(format!("{label}:{line}:{col}"));
                    match file.imported_at {
                        Some(site) if site < file.base => cur = site,
                        _ => break,
                    }
                }
                None => {
                    chain.push(format_root(cur - file.base));
                    break;
                }
            }
        }
        chain.reverse();
        format!("{}: {msg}", chain.join(": "))
    }

    /// Render a diagnostic at virtual offset `at`.
    pub fn format(&self, at: usize, msg: &str) -> String {
        let root = &self.files[0].text;
        self.format_with(at, msg, |offset| {
            let (line, col) = line_col(root, offset);
            format!("{line}:{col}")
        })
    }

    /// Render a structured [`Diagnostic`].
    pub fn format_diagnostic(&self, diagnostic: &Diagnostic) -> String {
        self.format(diagnostic.at, &diagnostic.message)
    }
}

/// Compute 1-based `(line, column)` for a byte offset inside `source`.
pub(crate) fn line_col(source: &str, at: usize) -> (usize, usize) {
    let before = source.get(..at).unwrap_or_default();
    let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
    let column = before.rsplit('\n').next().unwrap().chars().count() + 1;
    (line, column)
}

/// Format a root-only location diagnostic (`"{line}:{col}: {msg}"`).
pub(crate) fn format_location(source: &str, at: usize, msg: &str) -> String {
    let (line, col) = line_col(source, at);
    format!("{line}:{col}: {msg}")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn root_and_nested_import_formatting() {
        let root = "contract App {\n    use \"./a\"\n}\n";
        let a = "use \"./b\"\n";
        let b = "fn f() {\n    bad\n}\n";
        let mut map = SourceMap::new(root);
        let import_a = root.find("use").unwrap();
        let base_a = map.add("./a.soro".into(), a.into(), import_a);
        let base_b = map.add("./b.soro".into(), b.into(), base_a);

        assert_eq!(map.file(0), FileId(0));
        assert_eq!(map.file(root.len()), FileId(0));
        assert_eq!(map.file(base_a), FileId(1));
        assert_eq!(map.file(base_a + a.len()), FileId(1));
        assert_eq!(map.file(base_b), FileId(2));
        assert_eq!(map.file(base_b + b.len()), FileId(2));

        assert_eq!(map.format(import_a, "root error"), "2:5: root error");
        let bad_in_b = base_b + b.find("bad").unwrap();
        assert_eq!(
            map.format(bad_in_b, "unknown value `bad`"),
            "2:5: ./a.soro:1:1: ./b.soro:2:5: unknown value `bad`"
        );
    }

    #[test]
    fn empty_files_do_not_overlap() {
        let mut map = SourceMap::new("");
        let base_a = map.add("./a.soro".into(), "".into(), 0);
        let base_b = map.add("./b.soro".into(), "x".into(), base_a);
        assert_eq!(map.file(0), FileId(0));
        assert_eq!(map.file(base_a), FileId(1));
        assert_eq!(map.file(base_b), FileId(2));
        assert_eq!(
            map.format(base_b, "boom"),
            "1:1: ./a.soro:1:1: ./b.soro:1:1: boom"
        );
    }

    #[test]
    fn backend_returns_typed_unsupported_protocol_diagnostic() {
        let src = "contract C {
            struct Order { amount: i128, owner: Address }
            pub fn check_order(order: Order) -> i128 {
                unpack(order)
                return order.amount
            }
        }";
        let (_, err) = crate::Source::new(src, std::path::Path::new("."))
            .compile_raw(27)
            .unwrap_err();
        assert_eq!(err.kind, ErrorKind::UnsupportedProtocol(27));
    }
}
