//! One host runner and one evidence model for examples and generated calls.
use super::*;
use crate::{
    certora,
    guarantees::{ClaimId, Guarantees},
};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::{fs, path::PathBuf};
mod destination;
mod explore;
mod mutation;
pub(super) mod observe;
mod report;
mod translation;
mod values;
use observe::observe;
use report::{CHECKED, INCOMPLETE, NOT_RUN, PARTIAL};
use values::Seed;

/// Largest case budget accepted by the CLI and [`verify`].
pub const MAX_CASES: usize = 10_000;
const TEST_CASES: usize = 32;
const BOUNDARIES: usize = 6;

/// Select the host exploration budget and additional verification stages.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Mode {
    /// Run boundary sequences without invoking Certora Prover.
    Quick,
    /// Add randomized histories and Certora proofs.
    #[default]
    Default,
    /// Explore longer histories and replay them on contract mutations.
    Deep,
}

impl Mode {
    /// Attempts per property and sequence budget before a `cases` override.
    pub fn default_cases(self) -> usize {
        match self {
            Self::Quick => BOUNDARIES,
            Self::Default => 24,
            Self::Deep => 128,
        }
    }

    fn random_steps(self) -> usize {
        match self {
            Self::Quick => 0,
            Self::Default => 5,
            Self::Deep => 12,
        }
    }
}

/// Profile defaults and evidence vocabulary for `soro --help verify`.
pub fn help() -> String {
    let default_cases = Mode::Default.default_cases();
    let deep_cases = Mode::Deep.default_cases();
    format!(
        "Command\tAttempts\tSequences\tRandom steps\tMutations\tAudit\tProver
soro test\t{TEST_CASES}\t0\t0\t0\tno\tno
soro verify --quick\t{BOUNDARIES}\t{BOUNDARIES}\t0\t0\tyes\tno
soro verify\t{default_cases}\t{default_cases}\t{}\t0\tyes\tyes
soro verify --deep\t{deep_cases}\t{deep_cases}\t{}\t{}\tyes\tyes
soro verify --infer\t0\t0\t0\t0\tno\tyes
soro verify --lock\t0\t0\t0\t0\tno\tyes

Attempts are per property. The first {BOUNDARIES} sequences visit each supported entry.
--cases 1..{MAX_CASES} sets both budgets; quick stops at {BOUNDARIES} sequences.
--seed N selects the input stream (default 0). Mutation attempts are shared.
Quick compares an existing .audit.lock. Default and deep also compare .spec.lock.
--infer prints and --lock replaces the proof baseline; neither writes a run report.
--bounded-i128 accepts Certora proofs whose symbolic i128 inputs and stored state
are restricted to [-2^48, 2^48]; without it those claims are reported partial.
For proofs, install Java 21, z3, cvc5 and rustfilt. Set SORO_CERTORA_JAR to
the Certora Prover 8.22.0-soro.1 JAR or put certora-prover-8.22.0-soro.1.jar in target/.
See soro --help model for symbolic coverage limits.

Host verdicts: {}, {}, {}
Proof verdicts: {CHECKED}, {PARTIAL}, {}, {}, {NOT_RUN}, {INCOMPLETE}",
        Mode::Default.random_steps(),
        Mode::Deep.random_steps(),
        mutation::LIMIT,
        report::TESTED,
        report::REFUTED,
        report::NOT_OBSERVED,
        report::UNMODELED,
        report::OUTSIDE_PROOF,
    )
}

/// A binary XDR ledger entry and the Stellar contract it must describe.
#[derive(Debug)]
pub struct Deployment {
    /// Path to the contract instance snapshot.
    pub path: PathBuf,
    /// Expected contract identity, independent of the snapshot.
    pub contract_id: ContractId,
}

impl Deployment {
    /// Parse the expected Stellar contract address without opening the snapshot.
    pub fn new(path: impl Into<PathBuf>, contract_id: &str) -> Result<Self> {
        Ok(Self {
            path: path.into(),
            contract_id: contract_id
                .parse()
                .map_err(|e| format!("invalid contract ID: {e:?}"))?,
        })
    }
}

/// Host exploration, proof and comparison settings for [`verify`].
///
/// ```
/// use soro::verification::{Deployment, Mode, Options};
/// let options = Options {
///     mode: Mode::Quick,
///     deployment: Some(Deployment::new(
///         "instance.xdr",
///         "CAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABSC4",
///     )?),
///     ..Options::default()
/// };
/// # Ok::<(), String>(())
/// ```
#[derive(Default)]
pub struct Options {
    /// Verification profile, defaulting to [`Mode::Default`].
    pub mode: Mode,
    /// Deterministic input stream identifier.
    pub seed: u64,
    /// Override attempts per property and the sequence budget.
    pub cases: Option<usize>,
    /// WASM to execute independently on the generated histories.
    pub reference: Option<PathBuf>,
    /// WASM that must match the compiled bytes exactly.
    pub artifact: Option<PathBuf>,
    /// Check the deployment's identity and executable hash.
    pub deployment: Option<Deployment>,
    /// Compiler protocol override; defaults to the suite's target.
    pub protocol: Option<u32>,
    /// Explicitly accept Certora proofs bounded to small i128 inputs/state.
    pub accept_bounded_i128: bool,
}

impl Options {
    fn validate(&self) -> Result<()> {
        if let Some(protocol) = self.protocol {
            crate::validate_protocol(protocol)?;
        }
        if self.cases.is_some_and(|n| !(1..=MAX_CASES).contains(&n)) {
            return Err(format!("cases must be 1..{MAX_CASES}"));
        }
        Ok(())
    }
}
#[derive(Clone, Default, Serialize)]
struct Coverage {
    success: usize,
    #[serde(rename = "rejections")]
    failures: BTreeMap<String, usize>,
    #[serde(rename = "max_cpu")]
    cpu: i64,
    #[serde(rename = "max_memory")]
    memory: i64,
    #[serde(rename = "max_ledger")]
    ledger: u32,
}
#[derive(Default)]
pub(super) struct Evidence {
    hash: [u8; 32],
    seed: u64,
    cases: usize,
    examples: usize,
    properties: usize,
    discarded: usize,
    sequences: usize,
    generated: usize,
    foreign: usize,
    comparisons: usize,
    feedback_rows: usize,
    adversaries: BTreeMap<String, usize>,
    coverage: BTreeMap<String, Coverage>,
    hits: BTreeMap<ClaimId, usize>,
    refuted: Option<ClaimId>,
    expectation_failed: bool,
    unsupported: BTreeMap<String, String>,
    replay: Option<String>,
    reference_history: Option<String>,
    witnesses: Vec<(String, Vec<ScVal>)>,
}
impl Evidence {
    fn hit(&mut self, id: ClaimId) {
        *self.hits.entry(id).or_default() += 1;
    }
}

// Locations and obligations identify failures; input values, loop iterations
// and positions in a generated sequence can change during shrinking.
#[derive(PartialEq)]
enum FailureId {
    Expectation(usize, ExpectationFailure),
    Claim(String, ClaimId),
    ViewEffects(String),
    Differential(Box<explore::Difference>),
    TraceLength,
}

struct Failure {
    id: Option<FailureId>,
    message: String,
}

type CheckResult<T> = std::result::Result<T, Failure>;

impl Failure {
    fn new(id: FailureId, message: String) -> Self {
        Self {
            id: Some(id),
            message,
        }
    }

    fn accept<T>(&mut self, check: impl FnOnce() -> CheckResult<T>) -> bool {
        if self.id.is_some()
            && let Err(candidate) = check()
            && self.id == candidate.id
        {
            // The same failure can move to an earlier step in a shorter trace.
            *self = candidate;
            return true;
        }
        false
    }
}

// Setup and evaluator errors have no stable identity. Keep their original inputs.
impl From<String> for Failure {
    fn from(message: String) -> Self {
        Self { id: None, message }
    }
}

fn digest(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}
fn hex_hash(hash: &[u8; 32]) -> String {
    hash.iter().map(|b| format!("{b:02x}")).collect()
}

fn example(
    p: &Program,
    root: &Path,
    protocol: u32,
    input: &syntax::SuiteSource,
    case: &syntax::TestCase,
    e: &mut Evidence,
) -> Result<()> {
    let property = !case.params.is_empty();
    let count = if property {
        if e.cases == 0 { TEST_CASES } else { e.cases }
    } else {
        1
    };
    let mut passed = 0;
    let title = &case.name;
    let run = |args: &[ScVal], e: &mut Evidence| -> CheckResult<bool> {
        let mut t = Test::new(&p.wasm, &p.schema, root, protocol)?;
        e.hash = digest(&p.wasm);
        for ((param, _), value) in case.params.iter().zip(args) {
            if reserved_var(param) || p.schema.constants.contains_key(param) {
                return Err(format!("reserved test parameter {param}").into());
            }
            t.vars.insert(param.clone(), value.clone());
        }
        for step in &case.checks {
            let result = t.step(step);
            if t.discarded {
                return Ok(false);
            }
            if let Err(msg) = result {
                e.expectation_failed = t.expectation_failed.is_some();
                return Err(Failure {
                    id: t
                        .expectation_failed
                        .map(|kind| FailureId::Expectation(t.site, kind)),
                    message: input.diagnostic((t.site, msg)),
                });
            }
        }
        if let Err(message) = t.verify_mocks() {
            e.expectation_failed = true;
            return Err(Failure {
                id: t
                    .expectation_failed
                    .map(|kind| FailureId::Expectation(t.site, kind)),
                message: input.diagnostic((t.site, message)),
            });
        }
        observe(p, &t.calls, e)?;
        for call in t
            .calls
            .iter()
            .filter(|x| {
                x.success
                    && (x.deployment || x.implementation.as_ref().is_some_and(|h| h.0 == e.hash))
            })
            .take(32)
        {
            if e.witnesses.len() < 256 {
                e.witnesses.push((call.name.clone(), call.args.clone()));
            }
        }
        Ok(true)
    };
    let seed = e.seed;
    let inputs = |row| Seed::new(seed, row, "property").args(&p.schema, &case.params, protocol);
    for row in 0..count {
        let mut args = inputs(row)?;
        match run(&args, e) {
            Ok(false) if property => e.discarded += 1,
            Ok(false) => return Err(format!("{title}: assume requires a parameterized test")),
            Ok(true) => {
                passed += 1;
                if property {
                    e.properties += 1
                } else {
                    e.examples += 1
                }
            }
            Err(mut failure) => {
                if !property {
                    return Err(format!("{title} {}", failure.message));
                }
                for i in 0..args.len() {
                    for simple in 0..2 {
                        let mut candidate = args.clone();
                        candidate[i] = inputs(simple)?[i].clone();
                        if failure.accept(|| run(&candidate, &mut Evidence::default())) {
                            args = candidate;
                            break;
                        }
                    }
                }
                let bindings = case
                    .params
                    .iter()
                    .zip(&args)
                    .map(|((n, _), a)| format!("    let {n} = {}\n", values::literal(a, protocol)))
                    .collect::<String>();
                let start = case.checks[0].at;
                let src = &input.text;
                let mut depth = 1;
                let mut assumptions = vec![];
                for (tok, at) in syntax::lex(&src[start..]).map_err(err)? {
                    if tok == "assume" {
                        assumptions.push(at);
                    }
                    match tok {
                        "{" => depth += 1,
                        "}" => depth -= 1,
                        _ => (),
                    }
                    if depth == 0 {
                        let fixture = case
                            .fixture
                            .as_ref()
                            .map(|n| format!(" with {n}"))
                            .unwrap_or_default();
                        let mut body = src[start..start + at].to_owned();
                        for pos in assumptions.into_iter().rev() {
                            body.replace_range(pos..pos + 6, "assert");
                        }
                        e.replay = Some(format!(
                            "test \"regression: {}\"{fixture} {{\n{bindings}    {}\n}}\n",
                            title.trim_matches('"'),
                            body.trim()
                        ));
                        break;
                    }
                }
                return Err(format!(
                    "{title} seed {} case {row}: {}\n{bindings}",
                    e.seed, failure.message
                ));
            }
        }
    }
    if passed == 0 {
        return Err(format!("{title}: all {count} cases discarded by assume"));
    }
    Ok(())
}

impl Suite<'_> {
    pub(super) fn run_case(
        &self,
        case: &syntax::TestCase,
        p: &Program,
        e: &mut Evidence,
    ) -> Result<()> {
        example(p, self.root, self.protocol, self.input, case, e)
    }
    fn examples(&self, e: &mut Evidence, mutant: Option<&Program>) -> Result<()> {
        for selected in self.cases(mutant) {
            let (case, program) = selected?;
            if case.fixture.is_some() {
                let mut local = Evidence {
                    cases: e.cases,
                    seed: e.seed,
                    ..Default::default()
                };
                let result = self.run_case(case, program, &mut local);
                e.examples += local.examples;
                e.properties += local.properties;
                e.discarded += local.discarded;
                if result.is_err() {
                    e.replay = local.replay;
                }
                result?;
            } else {
                self.run_case(case, program, e)?;
            }
        }
        Ok(())
    }
}

#[derive(Serialize)]
struct Artifacts {
    sha256: String,
    wasm: &'static str,
    artifact: &'static str,
    deployment: DeploymentStatus,
    semantic_equivalence: &'static str,
}

#[derive(Serialize)]
enum DeploymentStatus {
    #[serde(rename = "not supplied")]
    NotSupplied,
    #[serde(untagged)]
    Matched {
        contract: String,
        status: &'static str,
        last_modified: u32,
    },
}

fn validate_artifacts(p: &Program, o: &Options, hash: [u8; 32]) -> Result<Artifacts> {
    wasmparser::Validator::new()
        .validate_all(&p.wasm)
        .map_err(err)?;
    if let Some(file) = &o.artifact
        && fs::read(file).map_err(err)? != p.wasm
    {
        return Err(format!("{} differs from compiled WASM", file.display()));
    }
    let deployment = if let Some(snapshot) = &o.deployment {
        let entry = LedgerEntry::from_xdr(
            fs::read(&snapshot.path).map_err(err)?,
            Limits {
                depth: 64,
                len: 16 * 1024 * 1024,
            },
        )
        .map_err(err)?;
        let LedgerEntryData::ContractData(data) = entry.data else {
            return Err("expected contract data ledger entry".into());
        };
        if data.contract != ScAddress::Contract(snapshot.contract_id.clone())
            || data.key != ScVal::LedgerKeyContractInstance
            || data.durability != ContractDataDurability::Persistent
        {
            return Err("deployment contract identity mismatch".into());
        }
        if !matches!(data.val,ScVal::ContractInstance(x) if x.executable==ContractExecutable::Wasm(Hash(hash)))
        {
            return Err("deployment executable hash mismatch".into());
        }
        DeploymentStatus::Matched {
            contract: snapshot.contract_id.to_string(),
            status: "snapshot matches",
            last_modified: entry.last_modified_ledger_seq,
        }
    } else {
        DeploymentStatus::NotSupplied
    };
    Ok(Artifacts {
        sha256: hex_hash(&hash),
        wasm: "validated",
        artifact: if o.artifact.is_some() {
            "byte-identical"
        } else {
            "not supplied"
        },
        deployment,
        semantic_equivalence: "not established",
    })
}

fn run_prover(bundle: &certora::Bundle, accept_bounded_i128: bool) -> Result<certora::ProveReport> {
    certora::prove_bundle(
        bundle,
        &certora::ProveOptions {
            accept_bounded_i128,
            ..Default::default()
        },
    )
}

fn spec_lock(protocol: u32, guarantees: &Guarantees, report: &certora::ProveReport) -> String {
    guarantees.render_lock_with_coverage(
        certora::lock_metadata(protocol),
        &report.checked_claims,
        &report.partial_claims,
    )
}

/// Prove the contract's extracted guarantees with Certora Prover and return the
/// coverage-annotated `.spec.lock` baseline (writing it adjacent to `path` when `write_lock` is true).
/// Refuses to succeed or write a lock if zero safety rules were generated or any
/// required specification or policy claim was unmet.
pub fn infer_lock(
    path: &Path,
    protocol: Option<u32>,
    write_lock: bool,
    accept_bounded_i128: bool,
) -> Result<String> {
    if let Some(protocol) = protocol {
        crate::validate_protocol(protocol)?;
    }
    let path = &suite_path(path)?;
    let input = read_suite(path)?;
    let protocol = protocol.unwrap_or(input.protocol);
    let root = path.parent().unwrap_or(Path::new("."));
    let source = Source::new(input.contract(), root);
    let (guarantees, bundle) = source.process(|ir| {
        let guarantees = crate::guarantees::extract(ir);
        let wasm = crate::backend::emit(ir, protocol)?;
        let bundle = crate::certora::build_bundle(&ir.contract, &guarantees, &wasm)
            .map_err(|msg| (0, msg))?;
        Ok((guarantees, bundle))
    })?;
    let report = run_prover(&bundle, accept_bounded_i128)?;
    let lock_text = spec_lock(protocol, &guarantees, &report);
    if write_lock {
        let lock_path = path.with_extension("spec.lock");
        crate::output::publish(&lock_path, lock_text.as_bytes())?;
    }
    Ok(lock_text)
}

#[derive(Default, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
enum HostStatus {
    #[default]
    #[serde(rename = "not run")]
    NotRun,
    Incomplete,
    Completed,
}

#[derive(Default)]
enum Reference {
    #[default]
    NotSupplied,
    Incomplete,
    Validated(String),
}

#[derive(Default)]
struct HostRun {
    evidence: Evidence,
    artifacts: Option<Artifacts>,
    reference: Reference,
    status: HostStatus,
    mutations: Option<mutation::Run>,
}

impl HostRun {
    fn new(suite: &Suite, o: &Options) -> Self {
        Self {
            reference: if o.reference.is_some() {
                Reference::Incomplete
            } else {
                Reference::NotSupplied
            },
            evidence: Evidence {
                seed: o.seed,
                cases: o.cases.unwrap_or_else(|| o.mode.default_cases()),
                hash: digest(&suite.program.wasm),
                ..Default::default()
            },
            ..Default::default()
        }
    }

    fn run(&mut self, suite: &Suite, text: &str, o: &Options) -> Result<()> {
        let p = &suite.program;
        let artifacts = self
            .artifacts
            .insert(validate_artifacts(p, o, self.evidence.hash)?);
        if suite.protocol == 30
            && let Some(valid) = translation::validate(text, &p.wasm)
        {
            if !valid {
                return Err("arithmetic translation validation failed".into());
            }
            artifacts.semantic_equivalence = "exact arithmetic template checked";
        }
        let reference = if let Some(file) = &o.reference {
            let wasm = read_reference(file)?;
            self.reference = Reference::Validated(hex_hash(&digest(&wasm)));
            Some(Program {
                wasm,
                schema: p.schema.clone(),
                checks: Default::default(),
            })
        } else {
            None
        };
        self.status = HostStatus::Incomplete;
        suite.examples(&mut self.evidence, None)?;
        let corpus = explore::run(suite, o.mode, reference.as_ref(), &mut self.evidence)?;
        self.status = HostStatus::Completed;
        if o.mode == Mode::Deep {
            self.mutations = Some(mutation::run(suite, &corpus, &self.evidence)?);
        }
        Ok(())
    }
}

fn read_reference(file: &Path) -> Result<Vec<u8>> {
    let wasm = fs::read(file).map_err(err)?;
    wasmparser::Validator::new()
        .validate_all(&wasm)
        .map_err(err)?;
    Ok(wasm)
}

enum Proof {
    NotRun,
    EmissionFailed(String),
    Incomplete(certora::Bundle),
    Proven(certora::ProveReport),
}

fn prove(
    suite: &Suite,
    text: &str,
    guarantees: &Guarantees,
    o: &Options,
    errors: &mut Vec<String>,
) -> Proof {
    if o.mode == Mode::Quick {
        return Proof::NotRun;
    }
    let p = &suite.program;
    let bundle = certora::build_bundle(&p.schema, guarantees, &p.wasm)
        .map_err(|msg| crate::format_error(text, 0, msg));
    let bundle = match bundle {
        Ok(bundle) => bundle,
        Err(msg) => {
            errors.push(format!("verification incomplete: {msg}"));
            return Proof::EmissionFailed(msg);
        }
    };
    match run_prover(&bundle, o.accept_bounded_i128) {
        Ok(report) => Proof::Proven(report),
        Err(msg) => {
            errors.push(msg);
            Proof::Incomplete(bundle)
        }
    }
}

#[derive(Clone, Copy, Serialize)]
#[serde(rename_all = "lowercase")]
enum LockStatus {
    #[serde(rename = "not checked")]
    NotChecked,
    Matched,
    Changed,
    Absent,
}

fn read_lock(path: &Path) -> Result<Option<String>> {
    match fs::symlink_metadata(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("{}: {e}", path.display())),
        Ok(m) if !m.is_file() => Err(format!("{}: expected a regular lock file", path.display())),
        Ok(_) => fs::read_to_string(path)
            .map(Some)
            .map_err(|e| format!("{}: {e}", path.display())),
    }
}

enum Lock {
    Audit,
    Spec,
}

impl Lock {
    fn check(self, path: &Path, baseline: &str, errors: &mut Vec<String>) -> LockStatus {
        let old = match read_lock(path) {
            Ok(None) => return LockStatus::Absent,
            Ok(Some(old)) if old == baseline => return LockStatus::Matched,
            Ok(Some(old)) => old,
            Err(e) => {
                errors.push(e);
                return LockStatus::NotChecked;
            }
        };
        let path = path.display();
        let common = old
            .lines()
            .zip(baseline.lines())
            .take_while(|(a, b)| a == b)
            .count();
        errors.push(match self {
            _ if old.lines().eq(baseline.lines()) => format!("{path}: lock line endings changed"),
            Lock::Audit if common == 0 => format!(
                "{path}: unsupported audit lock format; run soro audit --lock on the previously reviewed sources"
            ),
            Lock::Audit => format!(
                "{path}:{}: static effects changed; review before audit --lock\n- {}\n+ {}",
                common + 1,
                old.lines().nth(common).unwrap_or("<end>"),
                baseline.lines().nth(common).unwrap_or("<end>")
            ),
            Lock::Spec => {
                let mut out = format!(
                    "{path}:{}: inferred guarantees changed; review before verify --lock\n",
                    common + 1
                );
                append_spec_changes(&mut out, &old, baseline, common);
                out
            }
        });
        LockStatus::Changed
    }
}

fn append_spec_changes(out: &mut String, old: &str, new: &str, common: usize) {
    // Remove the prefix first so a repeated guarantee can't count at both ends.
    let [mut before, mut after] =
        [old, new].map(|text| text.lines().skip(common).collect::<Vec<_>>());
    // The digest covers the whole body, so a single changed line normally
    // changes the trailer too. Compare it separately from the body suffix.
    let [old_digest, new_digest] = [&mut before, &mut after]
        .map(|lines| lines.pop_if(|line| line.starts_with("// obligations: sha256:")));
    let suffix = before
        .iter()
        .rev()
        .zip(after.iter().rev())
        .take_while(|(a, b)| a == b)
        .count();
    let mut emit = |prefix, line: &str| {
        out.push(prefix);
        out.push_str(line);
        out.push('\n');
    };
    for (prefix, lines) in [('-', before), ('+', after)] {
        for line in &lines[..lines.len() - suffix] {
            emit(prefix, line);
        }
    }
    if old_digest != new_digest {
        for (prefix, digest) in [('-', old_digest), ('+', new_digest)] {
            if let Some(line) = digest {
                emit(prefix, line);
            }
        }
    }
}

#[test]
fn spec_changes_preserve_order_and_duplicate_lines() {
    for (old, new, want) in [
        ("a\na\nb", "a\nb", "-a\n"),
        ("a\nb", "a\na\nb", "+a\n"),
        ("a\nb\nc\nd", "a\nc\nb\nd", "-b\n-c\n+c\n+b\n"),
    ] {
        let mut out = String::new();
        append_spec_changes(&mut out, old, new, 1);
        assert_eq!(out, want);
    }
}

#[test]
fn spec_changes_report_the_digest_separately() {
    let old = include_str!("../../examples/soroban-examples/mint_lock/mint_lock.spec.lock");
    let digest = old.lines().last().unwrap();
    let changed = format!("// obligations: sha256:{}", "a".repeat(64));
    let new = old
        .replacen("MintLock", "Other", 1)
        .replace(digest, &changed);
    let mut out = String::new();
    append_spec_changes(&mut out, old, &new, 1);
    assert_eq!(
        out,
        format!("-guarantees MintLock {{\n+guarantees Other {{\n-{digest}\n+{changed}\n")
    );
}

/// Compare a generated audit baseline against an optional `.audit.lock` file.
pub fn check_audit_lock(path: &Path, baseline: &str) -> Result<()> {
    let mut errors = Vec::new();
    Lock::Audit.check(path, baseline, &mut errors);
    errors.pop().map_or(Ok(()), Err)
}

fn check_spec_lock(
    path: &Path,
    protocol: u32,
    guarantees: &Guarantees,
    proof: &Proof,
    errors: &mut Vec<String>,
) -> LockStatus {
    let Proof::Proven(report) = proof else {
        return LockStatus::NotChecked;
    };
    let locked_text = spec_lock(protocol, guarantees, report);
    Lock::Spec.check(&path.with_extension("spec.lock"), &locked_text, errors)
}

/// Execute local host checks before invoking Certora Prover on the compiled WASM.
/// Rejects invalid budgets and unsupported protocol overrides before opening
/// the suite or changing reports.
pub fn verify(path: &Path, o: &Options) -> Result<()> {
    o.validate()?;
    let path = &suite_path(path)?;
    let source = path
        .to_str()
        .ok_or("verification reports require a UTF-8 source path")?;
    let _source_lock = destination::lock_source(path)?;
    // The companion can point at the previous replay. Capture it before
    // cleanup, but invalidate stale evidence even if the read failed.
    let input = read_suite(path);
    destination::invalidate(path)
        .map_err(|e| format!("cannot invalidate prior verification output: {e}"))?;
    let input = input?;
    let root = path.parent().unwrap_or(Path::new("."));
    let ast = input.parse(root)?;
    let protocol = o.protocol.unwrap_or(input.protocol);
    let output = destination::Destination::for_contract(&ast.contract.name)?;
    let text = input.contract();
    let (suite, guarantees, (audit, baseline)) = Suite::compile(
        root,
        &input,
        ast,
        protocol,
        o.mode == Mode::Deep,
        crate::audit::report,
    )?;
    // A different source may have published this name. Only replace its
    // evidence once the new contract compiles.
    output.clear()?;
    let suite_hash = hex_hash(&digest(input.text.as_bytes()));
    let mut errors = vec![];
    let audit_lock = Lock::Audit.check(&path.with_extension("audit.lock"), &baseline, &mut errors);
    let mut host = HostRun::new(&suite, o);
    if let Err(mut msg) = host.run(&suite, text, o) {
        let companion = path.with_extension("test.soro");
        if companion.is_symlink() && !companion.exists() {
            msg += &format!(
                "\n{}: companion symlink lost its target after input capture; restore the original companion before rerunning.",
                companion.display()
            );
        }
        if host.evidence.reference_history.is_some()
            && let Some(reference) = &o.reference
        {
            let quote = |s: &str| format!("'{}'", s.replace('\'', "'\\''"));
            let profile = match o.mode {
                Mode::Quick => " --quick",
                Mode::Default => "",
                Mode::Deep => " --deep",
            };
            msg += &format!(
                "\nSee reference_history in report.json. Reproduce with:\nsoro verify {}{profile} --protocol {protocol} --seed {} --cases {} --reference {}",
                quote(source),
                o.seed,
                host.evidence.cases,
                quote(&reference.to_string_lossy())
            );
        }
        errors.push(msg);
    }
    // Keep independent proof evidence even if local checks failed.
    let proof = prove(&suite, text, &guarantees, o, &mut errors);
    let spec_lock = check_spec_lock(path, protocol, &guarantees, &proof, &mut errors);
    if let Proof::Proven(report) = &proof
        && let Some(id) = &host.evidence.refuted
        && report.checked_claims.contains(id)
    {
        errors.push("Host observation conflicts with a checked Certora claim; compare inputs, assumptions, evaluator and WASM".into());
    }
    report::Report {
        suite: &suite,
        source,
        suite_sha256: suite_hash,
        mode: o.mode,
        audit,
        audit_lock,
        spec_lock,
        host,
        proof,
        guarantees: &guarantees,
        errors: &errors,
    }
    .save(&output.dir)?;
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors.join("\n"))
    }
}
