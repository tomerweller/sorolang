//! Compile Soro contracts to Soroban WebAssembly, run local tests, or generate
//! Lean models of the type-checked contract. Compilation operates on source
//! strings and returns bytes without writing any files. Imports read local
//! files relative to the working directory unless you supply a [`Source`].
//!
//! ```
//! let source = r#"
//! contract Answer {
//!     pub view fn answer() -> u32 { return 42 }
//! }
//! test "answer" { assert answer() == 42 }
//! "#;
//! let wasm = soro::compile(source)?;
//! assert!(wasm.starts_with(b"\0asm"));
//! assert_eq!(soro::run_tests(source)?, 1);
//! # Ok::<(), String>(())
//! ```

mod abi;
mod audit;
mod backend;
pub mod certora;
pub mod guarantees;
mod ir;
mod lean;
mod modules;
mod poseidon;
mod spec;
mod syntax;
mod test_runner;
mod tooling;
pub use backend::constant_contract;
pub use ir::builtin_signatures;
use std::path::Path;
pub use syntax::STANDARD;
pub use test_runner::verification;
pub use test_runner::{TEST_HELPERS, run_named_tests, run_test_file, run_tests};
pub use tooling::format_source;
type Result<T> = std::result::Result<T, (usize, String)>;

/// Compile one contract for protocol 30, excluding tests from the emitted module.
/// Source diagnostics start with the one-based line and column.
pub fn compile(source: &str) -> std::result::Result<Vec<u8>, String> {
    compile_for_protocol(source, 30)
}

/// Compile for protocol 28 or 30. Unsupported targets and host imports that
/// are unavailable on the selected protocol return an error.
pub fn compile_for_protocol(source: &str, protocol: u32) -> std::result::Result<Vec<u8>, String> {
    Source::new(source, Path::new(".")).compile(protocol)
}

/// A source string and its base directory for relative and project imports.
pub struct Source<'a> {
    text: &'a str,
    dir: &'a Path,
}
pub(crate) fn format_error(source: &str, at: usize, msg: String) -> String {
    let before = source.get(..at).unwrap_or_default();
    let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
    let column = before.rsplit('\n').next().unwrap().chars().count() + 1;
    format!("{line}:{column}: {msg}")
}

impl<'a> Source<'a> {
    /// Resolve `./` imports relative to `dir` and packages from its nearest
    /// enclosing project. Sources are read again on each compilation.
    pub fn new(text: &'a str, dir: &'a Path) -> Self {
        Self { text, dir }
    }
    /// Compile this contract for protocol 28 or 30, excluding tests.
    pub fn compile(&self, protocol: u32) -> std::result::Result<Vec<u8>, String> {
        if !matches!(protocol, 28 | 30) {
            return Err("supported target protocols: 28, 30".into());
        }
        self.process(|ir| backend::emit(ir, protocol))
    }
    /// Report effects after expanding imports and checking the contract.
    pub fn analyze(&self) -> std::result::Result<String, String> {
        self.process(|ir| Ok(ir.report()))
    }
    /// Review possible effects and authority flows without invoking a prover.
    pub fn audit(&self) -> std::result::Result<String, String> {
        self.audit_with_baseline().map(|(report, _)| report)
    }
    /// Return the human review and the location-independent static baseline.
    pub fn audit_with_baseline(&self) -> std::result::Result<(String, String), String> {
        self.process(|ir| Ok(audit::report(ir, self.text)))
    }
    /// Emit a standalone Lean model with the logical host included.
    pub fn emit_lean(&self) -> std::result::Result<String, String> {
        self.process(lean::emit)
    }
    /// Emit a Lean model that imports the shared `SoroHost` module.
    pub fn emit_shared_lean(&self) -> std::result::Result<String, String> {
        self.process(lean::shared)
    }
    /// Extract backend-independent contract guarantees (authored specs, profiles,
    /// module policies, and inferred straight-line summaries).
    pub fn guarantees(&self) -> std::result::Result<guarantees::Guarantees, String> {
        self.process(|ir| Ok(guarantees::extract(ir)))
    }
    /// Emit a Certora verification WASM bundle targeting the unmodified release module.
    pub fn emit_certora(&self, protocol: u32) -> std::result::Result<certora::Bundle, String> {
        if !matches!(protocol, 28 | 30) {
            return Err("supported target protocols: 28, 30".into());
        }
        self.process(|ir| {
            let release = backend::emit(ir, protocol)?;
            certora::emit_bundle(ir, &release)
        })
    }
    /// Proof obligations for the generated shared model, checked by `soro verify`.
    pub fn emit_proofs(&self) -> std::result::Result<String, String> {
        self.process(lean::spec::proofs)
    }
    /// List static assumptions of the expanded Lean model.
    pub fn lean_assumptions(&self) -> std::result::Result<String, String> {
        self.process(lean::assumptions)
    }

    fn process<T>(
        &self,
        f: impl FnOnce(&ir::Typed) -> Result<T>,
    ) -> std::result::Result<T, String> {
        let source = self.text;
        syntax::parse(source, self.dir)
            .and_then(modules::expand)
            .and_then(ir::check)
            .and_then(|c| f(&c))
            .map_err(|(at, msg)| format_error(source, at, msg))
    }
}
/// Report the static effects of each function, including calls through helpers.
/// This runs module expansion and type checking without executing the contract.
pub fn analyze(source: &str) -> std::result::Result<String, String> {
    Source::new(source, Path::new(".")).analyze()
}

/// Generate a standalone Lean model with the logical host included.
/// Checking the generated definitions alone proves no contract property.
pub fn emit_lean(source: &str) -> std::result::Result<String, String> {
    Source::new(source, Path::new(".")).emit_lean()
}
/// Generate `SoroHost.lean` for use with [`emit_shared_lean`].
pub use lean::runtime as lean_host;
/// Generate a contract module importing `SoroHost` for cross-contract proofs.
/// Compile the output of [`lean_host`] first, using the same compiler revision.
pub fn emit_shared_lean(source: &str) -> std::result::Result<String, String> {
    Source::new(source, Path::new(".")).emit_shared_lean()
}
/// List static model dependencies across all branches, independently of any proof.
pub fn lean_assumptions(source: &str) -> std::result::Result<String, String> {
    Source::new(source, Path::new(".")).lean_assumptions()
}
