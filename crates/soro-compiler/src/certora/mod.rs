//! Compile Soro guarantees directly into Certora Prover WASM rules attached to
//! the unmodified compiled contract module.
use crate::guarantees::{self, ClaimId};
mod compile;
mod runner;
pub(crate) mod support;
mod wasm;
pub use support::MODEL_LIMITS;

#[doc(hidden)]
pub use compile::presence_probe;
pub use runner::{
    ProveError, ProveOptions, ProveReport, assumptions, find_jar, prove_bundle, prove_harness,
};
pub use wasm::{HarnessImport, HarnessRule, instrument_sunbeam};

/// A release and its obligations derived from one immutable checked program.
/// Host tests can still run if building the symbolic rules fails.
///
/// ```compile_fail,E0616
/// fn omit(release: &mut soro_compiler::certora::Release) {
///     release.guarantees.methods.remove("transfer");
/// }
/// ```
/// ```compile_fail,E0432
/// use soro_compiler::certora::build_bundle;
/// ```
/// ```compile_fail,E0616
/// fn replace(ir: &mut soro_compiler::ir::Typed) {
///     ir.spec = Default::default();
/// }
/// ```
pub struct Release {
    ir: crate::ir::Typed,
    wasm: Vec<u8>,
    guarantees: guarantees::Guarantees,
    bounded_i128: bool,
}

impl Release {
    /// Emit the host WASM and classify obligations for the chosen domain.
    pub fn new(ir: crate::ir::Typed, bounded_i128: bool) -> crate::Result<Self> {
        Ok(Self {
            wasm: crate::backend::emit(&ir)?,
            guarantees: guarantees::extract(&ir, bounded_i128),
            ir,
            bounded_i128,
        })
    }

    /// Inspect the checked program used to emit this release.
    pub fn ir(&self) -> &crate::ir::Typed {
        &self.ir
    }

    /// Instrument this release with all of its formal obligations.
    pub fn bundle(&self) -> Result<Bundle, String> {
        compile::build_bundle(self)
    }

    /// Transfer the release bytes, schema and domain-specific obligations to the host.
    pub fn into_parts(self) -> (Vec<u8>, crate::ir::Contract, guarantees::Guarantees) {
        (self.wasm, self.ir.into_contract(), self.guarantees)
    }
}

/// Bound small `i128` rule inputs/reads to `[-2^48, 2^48]` so linear sums and
/// differences stay within 56-bit `I128Small` (tag 11).
const SMALL_I128_BOUND: i64 = 1i64 << 48;

/// Model information for the reviewed guarantee baseline.
pub fn lock_metadata() -> guarantees::BackendMeta {
    guarantees::BackendMeta {
        name: "Certora",
        assumptions: "8.22.0-soro.3; bitvectors; full i128 inputs and snapshots",
    }
}
/// Rule-only static symbol bytes near the top of linear memory page 0.
const RULE_DATA_BASE: i32 = 65536 - 1024;
/// Rule-only scratch region at the top of linear memory page 0 (8-byte aligned).
const RULE_SCRATCH: i32 = 65536 - 256;
/// A rule builds one vector of 64-bit Soroban Vals in the scratch region.
const RULE_KEY_CAPACITY: usize = (65536 - RULE_SCRATCH) as usize / 8;

/// Category of a compiled Certora verification rule.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RuleKind {
    /// Module-boundary policy guard rejection rule.
    Policy,
    /// Public method postcondition rule.
    Method,
    /// Inductive contract invariant preservation rule.
    Invariant,
    /// Reachability witness (native satisfy or a deliberate failed assertion).
    Reachability,
}

/// Metadata for one exported Certora rule in a [`Bundle`].
#[derive(Clone, Debug)]
pub struct Rule {
    /// Exported WASM function name passed to Certora Prover `-rule`.
    pub name: String,
    /// Rule category.
    pub kind: RuleKind,
    /// Target contract function name.
    pub method: String,
    /// Source claims checked by this rule, before applying proof facets.
    pub claims: Vec<ClaimId>,
    /// True for reachability witnesses expected to report a violation (`FAIL`).
    pub expect_violation: bool,
}

/// Guarantee claim not compiled into a Certora rule, with the reason it was skipped.
#[derive(Clone, Debug)]
pub struct SkippedClaim {
    /// Obligation and scope for the missing evidence.
    pub id: ClaimId,
    /// Explanation of why Certora could not model or check this claim.
    pub reason: String,
    /// True when omitting this claim must fail verification (explicit specs,
    /// module policies, and non-inferred invariants).
    pub required: bool,
}

/// Overall proof coverage status returned by [`prove_bundle`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProofStatus {
    /// The bundle has no skipped or partially covered claims.
    Checked,
    /// All safety rules, reachability witnesses, and required specs/policies
    /// passed, but the bundle has skips or a partially covered claim.
    Partial,
}

impl ProofStatus {
    /// Canonical lowercase status string for JSON reports and CLI output.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Checked => "checked",
            Self::Partial => "partial",
        }
    }
}

/// Compiler-generated verification module. Its bytes, claims and expected
/// outcomes are read-only so a caller cannot drop rules before verification.
///
/// ```compile_fail,E0616
/// fn suppress(bundle: &mut soro_compiler::certora::Bundle) {
///     bundle.skipped.clear();
/// }
/// ```
#[derive(Clone, Debug)]
pub struct Bundle {
    pub(crate) wasm: Vec<u8>,
    pub(crate) release_sha256: String,
    pub(crate) rules: Vec<Rule>,
    pub(crate) skipped: Vec<SkippedClaim>,
    pub(crate) requirements: Vec<crate::guarantees::ReportClaim>,
    pub(crate) bounded_i128: bool,
    full_width_i128: bool,
}

impl Bundle {
    /// Whether the bundle uses the unrestricted symbolic i128 domain.
    pub fn full_width_i128(&self) -> bool {
        self.full_width_i128
    }

    /// Record the input domain that was actually used to construct the rules.
    pub fn lock_metadata(&self) -> guarantees::BackendMeta {
        let mut meta = lock_metadata();
        if self.bounded_i128 {
            meta.assumptions =
                "8.22.0-soro.3; bitvectors; i128 inputs and snapshots in [-2^48, 2^48]";
        }
        meta
    }
    /// Verification WASM with relocated calls and appended rules.
    pub fn wasm(&self) -> &[u8] {
        &self.wasm
    }

    /// SHA-256 hex digest of the unmodified release WASM.
    pub fn release_sha256(&self) -> &str {
        &self.release_sha256
    }

    /// Compiled Certora rules exported by `wasm`.
    pub fn rules(&self) -> &[Rule] {
        &self.rules
    }

    /// Claims omitted from `wasm` with concrete reasons.
    pub fn skipped(&self) -> &[SkippedClaim] {
        &self.skipped
    }

    /// Runtime and static requirements outside the symbolic proof domain.
    pub fn requirements(&self) -> &[crate::guarantees::ReportClaim] {
        &self.requirements
    }

    /// Whether the whole bundle requires accepting Certora's `[-2^48, 2^48]`
    /// domain for symbolic `i128` inputs and storage reads. Even unused type
    /// and interface declarations can trigger this conservative classification.
    pub fn bounded_i128(&self) -> bool {
        self.bounded_i128
    }
}
