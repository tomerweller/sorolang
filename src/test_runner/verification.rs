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
Proofs use full-width i128 by default. --bounded-i128 limits symbolic inputs
and storage reads to [-2^48, 2^48]. The selected domain is recorded in locks.
For proofs, install Java 21, z3, cvc5 and rustfilt. Set SORO_CERTORA_JAR to
the Certora Prover 8.22.0-soro.3 JAR or put certora-prover-8.22.0-soro.3.jar in target/.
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
    /// Explicitly accept Certora proofs bounded to small i128 inputs/state.
    pub accept_bounded_i128: bool,
}

impl Options {
    fn validate(&self) -> Result<()> {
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
enum ExampleFailure {
    Expectation,
    Evaluation,
}

#[derive(Default)]
struct MutationEvidence {
    example: Option<ExampleFailure>,
    inferred: Option<Failure>,
}

#[derive(Default)]
struct Evidence {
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
    mutation: Option<MutationEvidence>,
    unsupported: BTreeMap<String, String>,
    replay: Option<String>,
    reference_history: Option<String>,
    witnesses: BTreeMap<String, Vec<ScVal>>,
}
impl Evidence {
    fn local(&self, call: &trace::Call) -> bool {
        call.implementation
            .as_ref()
            .is_some_and(|h| h.0 == self.hash)
    }

    fn hit(&mut self, id: ClaimId) {
        *self.hits.entry(id).or_default() += 1;
    }

    fn inferred_failure(&self) -> Option<&Failure> {
        self.mutation.as_ref()?.inferred.as_ref()
    }
}

// Locations and obligations identify failures; input values, loop iterations
// and positions in a generated sequence can change during shrinking.
#[derive(PartialEq)]
enum FailureId {
    Expectation(usize, ExpectationFailure, Option<Box<FailureId>>),
    Claim(String, ClaimId),
    ViewEffects(String),
    Differential(Box<explore::Difference>),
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

fn property_replay(input: &syntax::SuiteSource, case: &syntax::TestCase, bindings: &str) -> String {
    let mut body = input.text[case.body.clone()].to_owned();
    // A concrete replay must check the assumptions instead of discarding inputs.
    for step in &case.checks {
        if !matches!(step.kind, syntax::ExprKind::Assume(_)) {
            break;
        }
        let pos = step.at - case.body.start;
        body.replace_range(pos..pos + "assume".len(), "assert");
    }
    let fixture = case
        .fixture
        .as_ref()
        .map(|n| format!(" with {n}"))
        .unwrap_or_default();
    format!(
        "test \"regression: {}\"{fixture} {{\n{bindings}    {}\n}}\n",
        case.label(),
        body.trim_end()
    )
}

fn example(
    p: &Program,
    root: &Path,
    input: &syntax::SuiteSource,
    case: &syntax::TestCase,
    e: &mut Evidence,
) -> Result<()> {
    let title = &case.name;
    for (param, ty) in &case.params {
        if syntax::TestCase::reserved(param) || p.schema.constants.contains_key(param) {
            return Err(format!("{title}: reserved test parameter {param}"));
        }
        if !ty.valid(&p.schema) {
            return Err(format!(
                "{title}: invalid type for test parameter {param}: {ty}"
            ));
        }
    }
    let property = !case.params.is_empty();
    let count = if property { e.cases } else { 1 };
    let mut passed = 0;
    let hash = digest(&p.wasm);
    let run = |args: &[ScVal], e: &mut Evidence| -> CheckResult<bool> {
        let mut t = Test::new(&p.wasm, &p.schema, root)?;
        e.hash = hash;
        for ((param, ty), value) in case.params.iter().zip(args) {
            t.vars
                .insert(param.clone(), Binding::typed(value.clone(), ty));
        }
        let result = case.checks.iter().try_for_each(|step| t.step(step));
        if t.discarded {
            return Ok(false);
        }
        let result = result.and_then(|()| t.verify_mocks());
        // Shrinking must preserve both the expectation and any observation
        // failure, including which method violated an invariant.
        let observations = observe(p, &t.calls, e);
        if let Err(message) = result {
            if let Some(mutation) = &mut e.mutation {
                mutation.example = Some(if t.expectation_failed.is_some() {
                    ExampleFailure::Expectation
                } else {
                    ExampleFailure::Evaluation
                });
            }
            let mut message = input.diagnostic((t.site, message));
            let observed = match observations {
                Ok(()) => None,
                Err(failure) => {
                    message.push('\n');
                    message.push_str(&failure.message);
                    // An evaluator error cannot be matched reliably on replay.
                    let Some(id) = failure.id else {
                        return Err(message.into());
                    };
                    Some(Box::new(id))
                }
            };
            return Err(Failure {
                id: t
                    .expectation_failed
                    .map(|kind| FailureId::Expectation(t.site, kind, observed)),
                message,
            });
        }
        observations?;
        if e.mutation.is_some() {
            return Ok(true);
        }
        for call in t.calls {
            if e.witnesses.len() >= 256 {
                break;
            }
            if call.success && e.local(&call) {
                e.witnesses.entry(call.name).or_insert(call.args);
            }
        }
        Ok(true)
    };
    let seed = e.seed;
    let inputs = |row| {
        Seed::new(seed, row, "property")
            .args(&p.schema, &case.params)
            .map_err(|error| format!("{title}: {error}"))
    };
    for row in 0..count {
        let mut args = inputs(row)?;
        let prior = e.inferred_failure().is_some();
        let result = run(&args, e);
        if !prior && let Some(f) = e.mutation.as_mut().and_then(|m| m.inferred.as_mut()) {
            f.message = format!("{title} case {row}: {}", f.message);
        }
        match result {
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
                if e.mutation.is_some() {
                    return Err(format!(
                        "{title} seed {} case {row}: {}",
                        e.seed, failure.message
                    ));
                }
                // A different variant may contain a type the sampler cannot
                // generate. Keep the failing row even when a shrink fails.
                let minimal = Seed::simplest_args(&p.schema, &case.params).ok();
                let one = if row > 1 { inputs(1).ok() } else { None };
                for i in 0..args.len() {
                    for simple in minimal.iter().chain(&one) {
                        if simple[i] == args[i] {
                            break;
                        }
                        if !values::no_larger(&simple[i], &args[i]) {
                            continue;
                        }
                        let mut candidate = args.clone();
                        candidate[i] = simple[i].clone();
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
                    .map(|((n, ty), a)| format!("    let {n}: {ty} = {}\n", values::literal(a)))
                    .collect::<String>();
                e.replay = Some(property_replay(input, case, &bindings));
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
    // Ordinary tests collect every error. Verification and mutation checks
    // stop at the first failure, preserving its evidence and replay.
    pub(super) fn test(&self) -> Result<Vec<String>> {
        if self.tests.is_empty() {
            return Err("no test blocks found".into());
        }
        let mut evidence = Evidence {
            cases: TEST_CASES,
            ..Default::default()
        };
        let mut names = vec![];
        let mut errors = vec![];
        for result in self.case_results(&mut evidence, None) {
            match result {
                Ok(name) => names.push(name.to_owned()),
                Err(error) => errors.push(error),
            }
        }
        if errors.is_empty() {
            Ok(names)
        } else {
            Err(errors.join("\n"))
        }
    }

    fn examples(&self, e: &mut Evidence, mutant: Option<&Program>) -> Result<()> {
        self.case_results(e, mutant).try_for_each(|r| r.map(drop))
    }

    fn case_results<'s>(
        &'s self,
        e: &'s mut Evidence,
        mutant: Option<&'s Program>,
    ) -> impl Iterator<Item = Result<&'s str>> {
        self.tests
            .iter()
            .filter(move |case| mutant.is_none() || case.fixture.is_none())
            .map(move |case| {
                if let Some(key) = &case.fixture {
                    let program = self
                        .fixtures
                        .get(key)
                        .ok_or_else(|| format!("unknown fixture {key}"))?;
                    // A fixture contributes attempts, never release claims or witnesses.
                    let mut local = Evidence {
                        cases: e.cases,
                        seed: e.seed,
                        ..Default::default()
                    };
                    let result = example(program, self.root, self.input, case, &mut local);
                    e.examples += local.examples;
                    e.properties += local.properties;
                    e.discarded += local.discarded;
                    if result.is_err() {
                        e.replay = local.replay;
                    }
                    result?;
                } else {
                    example(
                        mutant.unwrap_or(&self.program),
                        self.root,
                        self.input,
                        case,
                        e,
                    )?;
                }
                Ok(case.label())
            })
    }
}

#[derive(Serialize)]
struct Artifacts {
    sha256: String,
    wasm: &'static str,
    artifact: &'static str,
    deployment: DeploymentStatus,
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
        && read_file(file)? != p.wasm
    {
        return Err(format!("{} differs from compiled WASM", file.display()));
    }
    let deployment = if let Some(snapshot) = &o.deployment {
        let entry = LedgerEntry::from_xdr(
            read_file(&snapshot.path)?,
            Limits {
                depth: 64,
                len: 16 * 1024 * 1024,
            },
        )
        .map_err(|e| format!("{}: {e}", snapshot.path.display()))?;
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
        sha256: hex::encode(hash),
        wasm: "validated",
        artifact: if o.artifact.is_some() {
            "byte-identical"
        } else {
            "not supplied"
        },
        deployment,
    })
}

fn run_prover(bundle: &certora::Bundle, accept_bounded_i128: bool) -> Result<certora::ProveReport> {
    // Long root queries help inductive token proofs, but delay the useful
    // early splits on exchange rules that include variable division.
    let inductive = bundle
        .rules()
        .iter()
        .any(|rule| matches!(rule.kind, certora::RuleKind::Invariant));
    certora::prove_bundle(
        bundle,
        &certora::ProveOptions {
            accept_bounded_i128,
            timeout_secs: if inductive && bundle.full_width_i128() {
                150
            } else {
                45
            },
            ..Default::default()
        },
    )
    .map_err(|error| error.to_string())
}

fn spec_lock(guarantees: &Guarantees, report: &certora::ProveReport) -> String {
    guarantees.render_lock_with_coverage(
        report.bundle.lock_metadata(),
        &report.checked_claims,
        &report.partial_claims,
    )
}

/// Prove the contract's extracted guarantees with Certora Prover and return the
/// coverage-annotated `.spec.lock` baseline (writing it adjacent to `path` when `write_lock` is true).
/// Refuses to succeed or write a lock if zero safety rules were generated or any
/// required specification or policy claim was unmet.
pub fn infer_lock(path: &Path, write_lock: bool, accept_bounded_i128: bool) -> Result<String> {
    let path = &suite_path(path)?;
    let (contract, _) = read_contract(path)?;
    let root = path.parent().unwrap_or(Path::new("."));
    let (bundle, guarantees) = Source::new(&contract, root).certora_domain(accept_bounded_i128)?;
    let report = run_prover(&bundle, accept_bounded_i128)?;
    let lock_text = spec_lock(&guarantees, &report);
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

    fn run(&mut self, suite: &Suite, o: &Options) -> Result<()> {
        let p = &suite.program;
        self.artifacts = Some(validate_artifacts(p, o, self.evidence.hash)?);
        let reference = if let Some(file) = &o.reference {
            let wasm = read_reference(file)?;
            self.reference = Reference::Validated(hex::encode(digest(&wasm)));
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

fn read_file(path: &Path) -> Result<Vec<u8>> {
    fs::read(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn read_reference(file: &Path) -> Result<Vec<u8>> {
    let wasm = read_file(file)?;
    wasmparser::Validator::new()
        .validate_all(&wasm)
        .map_err(|e| format!("{}: {e}", file.display()))?;
    Ok(wasm)
}

enum Proof {
    NotRun,
    EmissionFailed(String),
    Incomplete(certora::Bundle),
    Proven(certora::ProveReport),
}

fn prove(bundle: Option<Result<certora::Bundle>>, o: &Options, errors: &mut Vec<String>) -> Proof {
    let Some(bundle) = bundle else {
        return Proof::NotRun;
    };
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
    guarantees: &Guarantees,
    proof: &Proof,
    errors: &mut Vec<String>,
) -> LockStatus {
    let Proof::Proven(report) = proof else {
        return LockStatus::NotChecked;
    };
    let locked_text = spec_lock(guarantees, report);
    Lock::Spec.check(&path.with_extension("spec.lock"), &locked_text, errors)
}

/// Execute local host checks before invoking Certora Prover on the compiled WASM.
/// Rejects invalid budgets before opening the suite or changing reports.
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
    let output = destination::Destination::for_contract(&ast.contract.name)?;
    let (suite, guarantees, ((audit, baseline), bundle)) =
        Suite::compile(root, &input, ast, o, |release, sources| {
            let bundle = (o.mode != Mode::Quick)
                .then(|| release.bundle().map_err(|msg| input.diagnostic((0, msg))));
            (crate::audit::report(release.ir(), sources), bundle)
        })?;
    // A different source may have published this name. Only replace its
    // evidence once the new contract compiles.
    output.clear()?;
    let suite_hash = hex::encode(digest(input.text.as_bytes()));
    let mut errors = vec![];
    let audit_lock = Lock::Audit.check(&path.with_extension("audit.lock"), &baseline, &mut errors);
    let mut host = HostRun::new(&suite, o);
    if let Err(mut msg) = host.run(&suite, o) {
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
                "\nSee reference_history in report.json. Reproduce with:\nsoro verify {}{profile} --seed {} --cases {} --reference {}",
                quote(source),
                o.seed,
                host.evidence.cases,
                quote(&reference.to_string_lossy())
            );
        }
        errors.push(msg);
    }
    // Keep independent proof evidence even if local checks failed.
    let proof = prove(bundle, o, &mut errors);
    let spec_lock = check_spec_lock(path, &guarantees, &proof, &mut errors);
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
