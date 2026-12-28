//! Pure Soro compiler frontend, IR checker, WebAssembly backend, static
//! analyzer, and Certora Prover rule emitter.

#[doc(hidden)]
pub mod abi;
#[doc(hidden)]
pub mod audit;
#[doc(hidden)]
pub mod backend;
pub mod certora;
#[doc(hidden)]
pub mod diagnostic;
pub mod guarantees;
#[doc(hidden)]
pub mod ir;
#[doc(hidden)]
pub mod modules;
#[doc(hidden)]
pub mod output;
mod poseidon;
#[doc(hidden)]
pub mod spec;
#[doc(hidden)]
pub mod syntax;
mod tooling;
#[doc(hidden)]
pub mod wasm_bytes;

pub use backend::constant_contract;
pub use ir::{Type, builtin_signatures};
pub use output::publish;
use std::path::Path;
pub use syntax::STANDARD;
pub use syntax::test_helpers::TEST_HELPERS;
pub use tooling::format_source;

#[doc(hidden)]
pub type Result<T> = std::result::Result<T, (usize, String)>;

/// Soroban protocol used by all Soro modules.
pub const PROTOCOL: u32 = soroban_env_common::meta::INTERFACE_VERSION.protocol;
const _: () = assert!(PROTOCOL == 30);

/// Compile one contract for protocol 30, excluding tests from the emitted module.
/// Source diagnostics start with the one-based line and column.
pub fn compile(source: &str) -> std::result::Result<Vec<u8>, String> {
    Source::new(source, Path::new(".")).compile()
}

/// A source string and its base directory for relative and project imports.
pub struct Source<'a> {
    text: &'a str,
    dir: &'a Path,
}

#[doc(hidden)]
pub fn format_error(source: &str, at: usize, msg: String) -> String {
    diagnostic::format_location(source, at, &msg)
}

impl<'a> Source<'a> {
    /// Resolve `./` imports relative to `dir` and packages from its nearest
    /// enclosing project. Sources and the optional `soro.build.json` in
    /// `dir` are read again on each compilation.
    pub fn new(text: &'a str, dir: &'a Path) -> Self {
        Self { text, dir }
    }
    /// Compile this contract for protocol 30, excluding tests.
    pub fn compile(&self) -> std::result::Result<Vec<u8>, String> {
        self.process(|ir, _| backend::emit(ir))
    }
    /// Report effects after expanding imports and checking the contract.
    pub fn analyze(&self) -> std::result::Result<String, String> {
        self.process(|ir, _| Ok(ir.report()))
    }
    /// Review possible effects and authority flows without invoking a prover.
    pub fn audit(&self) -> std::result::Result<String, String> {
        self.audit_with_baseline().map(|(report, _)| report)
    }
    /// Return the human review and the location-independent static baseline.
    pub fn audit_with_baseline(&self) -> std::result::Result<(String, String), String> {
        self.process(|ir, sources| Ok(audit::report(ir, sources)))
    }
    /// Extract backend-independent contract guarantees (authored specs, profiles,
    /// module policies, and inferred straight-line summaries).
    pub fn guarantees(&self) -> std::result::Result<guarantees::Guarantees, String> {
        self.process(|ir, _| Ok(guarantees::extract(ir)))
    }
    /// Emit a Certora verification WASM bundle targeting the unmodified release module.
    pub fn emit_certora(&self) -> std::result::Result<certora::Bundle, String> {
        self.emit_certora_with_guarantees()
            .map(|(bundle, _)| bundle)
    }
    /// Emit a verification bundle and its guarantees from the same checked source
    /// and imports. Use these together when rendering a proof baseline.
    pub fn emit_certora_with_guarantees(
        &self,
    ) -> std::result::Result<(certora::Bundle, guarantees::Guarantees), String> {
        self.certora_domain(false)
    }

    /// Select the small-input arithmetic mode only when explicitly requested.
    pub fn certora_domain(
        &self,
        bounded_i128: bool,
    ) -> std::result::Result<(certora::Bundle, guarantees::Guarantees), String> {
        self.process(|ir, _| {
            let release = backend::emit(ir)?;
            let guarantees = guarantees::extract(ir);
            let bundle = certora::build_bundle(&ir.contract, &guarantees, &release, bounded_i128)
                .map_err(|msg| (0, msg))?;
            Ok((bundle, guarantees))
        })
    }
    fn process<T>(
        &self,
        f: impl FnOnce(&ir::Typed, &diagnostic::SourceMap) -> Result<T>,
    ) -> std::result::Result<T, String> {
        let (contract, sources) = syntax::parse_with_sources(self.text, self.dir)
            .map_err(|(sources, (at, msg))| sources.format(at, &msg))?;
        modules::expand(contract)
            .and_then(ir::check)
            .and_then(|ir| f(&ir, &sources))
            .map_err(|(at, msg)| sources.format(at, &msg))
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
    Source::new(source, Path::new(".")).emit_certora()
}
