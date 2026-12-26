//! Compile Soro contracts to Soroban WebAssembly, run local tests, or verify
//! compiled contracts directly with Certora Prover. Compilation operates on
//! source strings and returns bytes without writing any files. Imports read
//! local files relative to the working directory unless you supply a [`Source`].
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
mod diagnostic;
pub mod guarantees;
mod ir;
mod modules;
mod output;
mod poseidon;
mod spec;
mod syntax;
mod test_runner;
mod tooling;
pub use backend::constant_contract;
pub use ir::{Type, builtin_signatures};
pub use output::publish;
use std::path::Path;
pub use syntax::STANDARD;
pub use syntax::test_helpers::TEST_HELPERS;
pub use test_runner::verification;
pub use test_runner::{run_named_tests, run_test_file, run_tests};
pub use tooling::format_source;
type Result<T> = std::result::Result<T, (usize, String)>;

/// Public target when neither the caller nor the test companion selects one.
pub const DEFAULT_PROTOCOL: u32 = 30;

/// Validate a public compilation or verification target. Internal differential
/// replay also compiles historical artifacts for older host interfaces.
pub fn validate_protocol(protocol: u32) -> std::result::Result<(), String> {
    match protocol {
        28 | DEFAULT_PROTOCOL => Ok(()),
        _ => Err(format!(
            "supported target protocols: 28, {DEFAULT_PROTOCOL}"
        )),
    }
}

/// Compile one contract for protocol 30, excluding tests from the emitted module.
/// Source diagnostics start with the one-based line and column.
pub fn compile(source: &str) -> std::result::Result<Vec<u8>, String> {
    compile_for_protocol(source, DEFAULT_PROTOCOL)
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
    diagnostic::format_location(source, at, &msg)
}

impl<'a> Source<'a> {
    /// Resolve `./` imports relative to `dir` and packages from its nearest
    /// enclosing project. Sources and the optional `soro.build.json` in
    /// `dir` are read again on each compilation.
    pub fn new(text: &'a str, dir: &'a Path) -> Self {
        Self { text, dir }
    }
    /// Compile this contract for protocol 28 or 30, excluding tests.
    pub fn compile(&self, protocol: u32) -> std::result::Result<Vec<u8>, String> {
        validate_protocol(protocol)?;
        self.process(|ir| backend::emit(ir, protocol))
    }
    pub(crate) fn compile_raw(
        &self,
        protocol: u32,
    ) -> std::result::Result<Vec<u8>, (diagnostic::SourceMap, diagnostic::Diagnostic)> {
        self.process_raw(|ir, _| backend::emit(ir, protocol))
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
        self.process_raw(|ir, sources| Ok(audit::report(ir, sources)))
            .map_err(|(sources, err)| sources.format_diagnostic(&err))
    }
    /// Extract backend-independent contract guarantees (authored specs, profiles,
    /// module policies, and inferred straight-line summaries).
    pub fn guarantees(&self) -> std::result::Result<guarantees::Guarantees, String> {
        self.process(|ir| Ok(guarantees::extract(ir)))
    }
    /// Emit a Certora verification WASM bundle targeting the unmodified release module.
    pub fn emit_certora(&self, protocol: u32) -> std::result::Result<certora::Bundle, String> {
        validate_protocol(protocol)?;
        self.process(|ir| {
            let release = backend::emit(ir, protocol)?;
            Ok(certora::emit_bundle(ir, &release)?)
        })
    }
    /// Summarize Certora verification assumptions and unmodeled claims for this contract.
    pub fn certora_assumptions(&self, protocol: u32) -> std::result::Result<String, String> {
        self.emit_certora(protocol)
            .map(|bundle| certora::assumptions(&bundle))
    }

    fn process_raw<T>(
        &self,
        f: impl FnOnce(
            &ir::Typed,
            &diagnostic::SourceMap,
        ) -> std::result::Result<T, diagnostic::Diagnostic>,
    ) -> std::result::Result<T, (diagnostic::SourceMap, diagnostic::Diagnostic)> {
        let (contract, sources) = syntax::parse_with_sources(self.text, self.dir)
            .map_err(|(sources, err)| (sources, err.into()))?;
        let result = modules::expand(contract)
            .and_then(ir::check)
            .map_err(diagnostic::Diagnostic::from)
            .and_then(|ir| f(&ir, &sources));
        result.map_err(|err| (sources, err))
    }

    fn process<T>(
        &self,
        f: impl FnOnce(&ir::Typed) -> std::result::Result<T, diagnostic::Diagnostic>,
    ) -> std::result::Result<T, String> {
        self.process_raw(|ir, _| f(ir))
            .map_err(|(sources, err)| sources.format_diagnostic(&err))
    }
}
/// Report the static effects of each function, including calls through helpers.
/// This runs module expansion and type checking without executing the contract.
pub fn analyze(source: &str) -> std::result::Result<String, String> {
    Source::new(source, Path::new(".")).analyze()
}

/// Emit a Certora verification WASM bundle for protocol 30 targeting the
/// unmodified compiled contract.
pub fn emit_certora(source: &str) -> std::result::Result<certora::Bundle, String> {
    Source::new(source, Path::new(".")).emit_certora(DEFAULT_PROTOCOL)
}
