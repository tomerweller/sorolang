//! One host runner and one evidence model for examples and generated calls.
use super::*;
use crate::guarantees::ClaimId;
use serde_json::{Value as Json, json};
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

/// Largest case budget accepted by the CLI and [`verify`].
pub const MAX_CASES: usize = 10_000;
const TEST_CASES: usize = 32;
const BOUNDARIES: usize = 6;
const DEFAULT_CASES: usize = 24;
const DEEP_CASES: usize = 128;
const DEFAULT_STEPS: usize = 5;
const DEEP_STEPS: usize = 12;

/// Profile defaults and evidence vocabulary for `soro --help verify`.
pub fn help() -> String {
    format!(
        "Command\tAttempts\tSequences\tRandom steps\tMutations\tAudit\tProver
soro test\t{TEST_CASES}\t0\t0\t0\tno\tno
soro verify --quick\t{BOUNDARIES}\t{BOUNDARIES}\t0\t0\tyes\tno
soro verify\t{DEFAULT_CASES}\t{DEFAULT_CASES}\t{DEFAULT_STEPS}\t0\tyes\tyes
soro verify --deep\t{DEEP_CASES}\t{DEEP_CASES}\t{DEEP_STEPS}\t{}\tyes\tyes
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
the Certora Prover 8.22.0 JAR or put certora-prover-8.22.0.jar in target/.
See soro --help model for symbolic coverage limits.

Host verdicts: {}, {}, {}
Proof verdicts: {CHECKED}, {PARTIAL}, {}, {}, {NOT_RUN}, {INCOMPLETE}",
        mutation::LIMIT,
        report::TESTED,
        report::REFUTED,
        report::NOT_OBSERVED,
        report::UNMODELED,
        report::OUTSIDE_PROOF,
    )
}

/// Host exploration, proof and comparison settings for [`verify`].
#[derive(Default)]
pub struct Options {
    /// Run boundary sequences without invoking Certora Prover.
    pub quick: bool,
    /// Explore longer histories and replay them on contract mutations.
    pub deep: bool,
    /// Deterministic input stream identifier.
    pub seed: u64,
    /// Override attempts per property and the sequence budget.
    pub cases: Option<usize>,
    /// WASM to execute independently on the generated histories.
    pub reference: Option<PathBuf>,
    /// WASM that must match the compiled bytes exactly.
    pub artifact: Option<PathBuf>,
    /// Binary XDR ledger entry for the deployed contract instance.
    pub deployment: Option<PathBuf>,
    /// Expected Stellar contract address for the deployment snapshot.
    pub contract_id: Option<String>,
    /// Compiler protocol override; defaults to the suite's target.
    pub protocol: Option<u32>,
    /// Explicitly accept Certora proofs bounded to small i128 inputs/state.
    pub accept_bounded_i128: bool,
}

impl Options {
    fn validate(&self) -> Result<Option<ContractId>> {
        if let Some(protocol) = self.protocol {
            crate::validate_protocol(protocol)?;
        }
        if self.quick && self.deep {
            return Err("quick and deep verification are mutually exclusive".into());
        }
        if self.cases.is_some_and(|n| !(1..=MAX_CASES).contains(&n)) {
            return Err(format!("cases must be 1..{MAX_CASES}"));
        }
        if self.deployment.is_some() != self.contract_id.is_some() {
            return Err("--deployment and --contract-id must be supplied together".into());
        }
        self.contract_id
            .as_deref()
            .map(str::parse)
            .transpose()
            .map_err(|e| format!("invalid contract ID: {e:?}"))
    }
}
#[derive(Default)]
struct Coverage {
    success: usize,
    failures: BTreeMap<String, usize>,
    cpu: i64,
    memory: i64,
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
    Expectation(Option<usize>, ExpectationFailure),
    Claim(String, ClaimId),
    ViewEffects(String),
    Differential(String, &'static str),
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
            self.message = candidate.message;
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

pub(super) fn example(
    p: &Program,
    root: &Path,
    protocol: u32,
    src: &str,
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
                let line = src[..t.step_at].bytes().filter(|b| *b == b'\n').count() + 1;
                return Err(Failure {
                    id: t
                        .expectation_failed
                        .map(|kind| FailureId::Expectation(Some(t.step_at), kind)),
                    message: format!("line {line}: {msg}"),
                });
            }
        }
        if let Err(message) = t.verify_mocks() {
            e.expectation_failed = true;
            return Err(Failure {
                id: t
                    .expectation_failed
                    .map(|kind| FailureId::Expectation(None, kind)),
                message,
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
    for row in 0..count {
        let mut args = values::args(&p.schema, &case.params, e.seed, row)?;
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
                        candidate[i] =
                            values::args(&p.schema, &case.params, e.seed, simple)?[i].clone();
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
                    .map(|((n, _), a)| format!("    let {n} = {}\n", values::literal(a)))
                    .collect::<String>();
                let start = case.checks[0].at;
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

struct Suite<'a> {
    program: Program,
    fixtures: BTreeMap<String, Program>,
    tests: Vec<syntax::TestCase>,
    root: &'a Path,
    src: String,
    protocol: u32,
}
impl Suite<'_> {
    fn examples(&self, p: &Program, e: &mut Evidence, mutant: bool) -> Result<()> {
        for case in &self.tests {
            if let Some(key) = &case.fixture {
                if mutant {
                    continue;
                }
                let fixture = self
                    .fixtures
                    .get(key)
                    .ok_or_else(|| format!("unknown fixture {key}"))?;
                let mut local = Evidence {
                    cases: e.cases,
                    seed: e.seed,
                    ..Default::default()
                };
                let result = example(
                    fixture,
                    self.root,
                    self.protocol,
                    &self.src,
                    case,
                    &mut local,
                );
                e.examples += local.examples;
                e.properties += local.properties;
                e.discarded += local.discarded;
                if result.is_err() {
                    e.replay = local.replay;
                }
                result?;
            } else {
                example(p, self.root, self.protocol, &self.src, case, e)?;
            }
        }
        Ok(())
    }
}

fn validate_artifacts(p: &Program, o: &Options, contract_id: Option<ContractId>) -> Result<Json> {
    wasmparser::Validator::new()
        .validate_all(&p.wasm)
        .map_err(err)?;
    let hash = digest(&p.wasm);
    let mut result = json!({"sha256":hex_hash(&hash),"wasm":"validated","artifact":"not supplied","deployment":"not supplied","semantic_equivalence":"not established"});
    if let Some(file) = &o.artifact {
        if fs::read(file).map_err(err)? != p.wasm {
            return Err(format!("{} differs from compiled WASM", file.display()));
        }
        result["artifact"] = json!("byte-identical");
    }
    if let (Some(file), Some(expected)) = (&o.deployment, contract_id) {
        let entry = LedgerEntry::from_xdr(
            fs::read(file).map_err(err)?,
            Limits {
                depth: 64,
                len: 16 * 1024 * 1024,
            },
        )
        .map_err(err)?;
        let LedgerEntryData::ContractData(data) = entry.data else {
            return Err("expected contract data ledger entry".into());
        };
        if data.contract != ScAddress::Contract(expected)
            || data.key != ScVal::LedgerKeyContractInstance
            || data.durability != ContractDataDurability::Persistent
        {
            return Err("deployment contract identity mismatch".into());
        }
        if !matches!(data.val,ScVal::ContractInstance(x) if x.executable==ContractExecutable::Wasm(Hash(hash)))
        {
            return Err("deployment executable hash mismatch".into());
        }
        result["deployment"] = json!({"contract":o.contract_id,"status":"snapshot matches","last_modified":entry.last_modified_ledger_seq});
    }
    Ok(result)
}

fn lock_diff(lock_path: &Path, old: &str, new: &str) -> String {
    let old_lines: Vec<&str> = old.lines().collect();
    let new_lines: Vec<&str> = new.lines().collect();
    let mut out = format!(
        "{}: inferred guarantees changed; review before verify --lock\n",
        lock_path.display()
    );
    for line in &old_lines {
        if !new_lines.contains(line) {
            out.push('-');
            out.push_str(line);
            out.push('\n');
        }
    }
    for line in &new_lines {
        if !old_lines.contains(line) {
            out.push('+');
            out.push_str(line);
            out.push('\n');
        }
    }
    out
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
    let input = read_suite(path)?;
    let protocol = protocol.unwrap_or(input.protocol);
    let root = path.parent().unwrap_or(Path::new("."));
    let source = Source::new(&input.text[..input.contract_len], root);
    let (guarantees, bundle) = source.process(|ir| {
        let guarantees = crate::guarantees::extract(ir);
        let wasm = crate::backend::emit(ir, protocol)?;
        let bundle = crate::certora::build_bundle(&ir.contract, &guarantees, &wasm)
            .map_err(|msg| (0, msg))?;
        Ok((guarantees, bundle))
    })?;
    let report = crate::certora::prove_bundle(
        &bundle,
        &crate::certora::ProveOptions {
            accept_bounded_i128,
            ..Default::default()
        },
    )?;
    let lock_text = guarantees.render_lock_with_coverage(
        crate::certora::lock_metadata(protocol),
        &report.checked_claims,
        &report.partial_claims,
    );
    if write_lock {
        let lock_path = path.with_extension("spec.lock");
        crate::output::publish(&lock_path, lock_text.as_bytes())?;
    }
    Ok(lock_text)
}

/// Execute local host checks before invoking Certora Prover on the compiled WASM.
/// Rejects conflicting modes, invalid budgets, unsupported protocol overrides
/// and unpaired deployment inputs before opening the suite or changing reports.
pub fn verify(path: &Path, o: &Options) -> Result<()> {
    let contract_id = o.validate()?;
    let input = read_suite(path).map_err(|e| destination::input_error(path, e))?;
    let root = path.parent().unwrap_or(Path::new("."));
    let syntax::SuiteAst {
        contract: c,
        fixtures,
        tests,
        protocol,
        standalone,
    } = input.parse(root).map_err(|(at, msg)| {
        destination::input_error(path, crate::format_error(&input.text, at, msg))
    })?;
    let protocol = o.protocol.unwrap_or(protocol);
    let contract_len = input.contract_len;
    let src = input.text;
    let output = destination::Destination::begin(&c.name)?;
    standalone.map_err(|(at, msg)| crate::format_error(&src[..contract_len], at, msg))?;
    let suite_hash = hex_hash(&digest(src.as_bytes()));
    let ir = check_contract(c)?;
    let guarantees = crate::guarantees::extract(&ir);
    let (audit, baseline) = crate::audit::report(&ir, &src[..contract_len]);
    let suite = Suite {
        program: release(ir, protocol, &guarantees)?,
        fixtures: fixtures
            .into_iter()
            .map(|(key, c)| Ok((key, compile_contract(c, protocol)?)))
            .collect::<Result<_>>()?,
        root,
        src,
        protocol,
        tests,
    };
    let p = &suite.program;
    let text = &suite.src[..contract_len];
    let cases = o.cases.unwrap_or(if o.quick {
        BOUNDARIES
    } else if o.deep {
        DEEP_CASES
    } else {
        DEFAULT_CASES
    });
    let mut e = Evidence {
        seed: o.seed,
        cases,
        hash: digest(&p.wasm),
        ..Default::default()
    };
    let compiled_hex = hex_hash(&e.hash);
    let mut errors = vec![];
    let mut data = json!({"contract":p.schema.name,"source":path,"protocol":protocol,"seed":o.seed,"cases":cases,
        "suite_sha256":suite_hash,
        "compiled_sha256":compiled_hex,"host":NOT_RUN,"reference":"not supplied",
        "mode":if o.quick{"quick"}else if o.deep{"deep"}else{"default"},
        "audit":audit,"assumptions":if o.quick{"Certora Prover skipped (--quick)"}else{"pending"},
        "certora":{"release_sha256":compiled_hex,"rules":{},"skipped":[]},
        "mutations":[],"mutation_status":NOT_RUN,"proof":NOT_RUN,"spec_lock":"not checked",
        "host_auth":"recording",
        "host_observation_scope":"Host observations use recording authorization to record requested principals and argument shapes; they do not prove signature, nonce, or credential rejection."});
    let lock = path.with_extension("audit.lock");
    match fs::read_to_string(lock) {
        Ok(old) if old == baseline => data["audit_lock"] = json!("matched"),
        Ok(_) => {
            data["audit_lock"] = json!("changed");
            errors.push("static effects changed; review with soro audit".into())
        }
        Err(io) if io.kind() == std::io::ErrorKind::NotFound => {
            data["audit_lock"] = json!("absent")
        }
        Err(io) => errors.push(io.to_string()),
    }
    let result: Result<()> = (|| {
        data["artifacts"] = validate_artifacts(p, o, contract_id)?;
        if protocol == 30
            && let Some(valid) = translation::validate(text, &p.wasm)
        {
            if !valid {
                return Err("arithmetic translation validation failed".into());
            }
            data["artifacts"]["semantic_equivalence"] = json!("exact arithmetic template checked");
        }
        let reference = if let Some(file) = &o.reference {
            data["reference"] = json!(INCOMPLETE);
            let wasm = fs::read(file).map_err(err)?;
            wasmparser::Validator::new()
                .validate_all(&wasm)
                .map_err(err)?;
            data["reference_sha256"] = json!(hex_hash(&digest(&wasm)));
            Some(Program {
                wasm,
                schema: p.schema.clone(),
                checks: Default::default(),
            })
        } else {
            None
        };
        data["host"] = json!(INCOMPLETE);
        suite.examples(p, &mut e, false)?;
        let corpus = explore::run(&suite, o, reference.as_ref(), &mut e)?;
        data["host"] = json!("completed");
        if reference.is_some() {
            data["reference"] = json!("matched on generated traces");
        }
        if o.deep {
            data["mutations"] = json!(mutation::run(&suite, &corpus, &e)?);
            data["mutation_status"] = json!("completed");
        }
        Ok(())
    })();
    if let Err(msg) = result {
        errors.push(msg)
    }
    let mut checked_claims = std::collections::BTreeSet::new();
    let mut partial_claims = std::collections::BTreeSet::new();
    let mut skipped_reasons: BTreeMap<ClaimId, String> = BTreeMap::new();
    if !o.quick {
        let bundle = crate::certora::build_bundle(&p.schema, &guarantees, &p.wasm)
            .map_err(|msg| crate::format_error(text, 0, msg));
        match bundle {
            Err(msg) => {
                data["proof"] = json!(INCOMPLETE);
                data["assumptions"] = json!(format!("Certora bundle emission failed: {msg}"));
                errors.push(format!("verification incomplete: {msg}"));
            }
            Ok(bundle) => {
                let skipped_json: Vec<Json> = bundle
                    .skipped
                    .iter()
                    .map(|s| json!({"method": s.id.method, "claim": s.id.statement(), "reason": s.reason, "required": s.required}))
                    .collect();
                data["assumptions"] = json!(crate::certora::assumptions(&bundle));
                data["certora"] = json!({"release_sha256": bundle.release_sha256, "rules": {}, "skipped": skipped_json});
                let mut entries = BTreeMap::new();
                for (name, method) in &guarantees.methods {
                    let rules = bundle
                        .rules
                        .iter()
                        .filter(|rule| rule.method == *name)
                        .collect::<Vec<_>>();
                    let postconditions = rules
                        .iter()
                        .filter(|r| r.kind == crate::certora::RuleKind::Method)
                        .map(|r| &r.name)
                        .collect::<Vec<_>>();
                    let witnesses = rules
                        .iter()
                        .filter(|r| r.kind == crate::certora::RuleKind::Reachability)
                        .map(|r| &r.name)
                        .collect::<Vec<_>>();
                    entries.insert(name, json!({"inference_partial":method.partial,"postconditions":postconditions,"witnesses":witnesses}));
                }
                data["certora"]["entries"] = json!(entries);
                data["certora"]["instrumented_sha256"] = json!(hex_hash(&digest(&bundle.wasm)));
                for s in &bundle.skipped {
                    skipped_reasons.insert(s.id.clone(), s.reason.clone());
                }
                match crate::certora::prove_bundle(
                    &bundle,
                    &crate::certora::ProveOptions {
                        accept_bounded_i128: o.accept_bounded_i128,
                        ..Default::default()
                    },
                ) {
                    Ok(prove_report) => {
                        data["proof"] = json!(prove_report.status.as_str());
                        data["certora"]["rules"] = json!(prove_report.results);
                        checked_claims = prove_report.checked_claims;
                        partial_claims = prove_report.partial_claims;
                        let locked_text = guarantees.render_lock_with_coverage(
                            crate::certora::lock_metadata(protocol),
                            &checked_claims,
                            &partial_claims,
                        );
                        let spec_lock = path.with_extension("spec.lock");
                        match fs::read_to_string(&spec_lock) {
                            Ok(old) if old == locked_text => data["spec_lock"] = json!("matched"),
                            Ok(old) => {
                                data["spec_lock"] = json!("changed");
                                errors.push(lock_diff(&spec_lock, &old, &locked_text));
                            }
                            Err(io) if io.kind() == std::io::ErrorKind::NotFound => {
                                data["spec_lock"] = json!("absent");
                            }
                            Err(io) => errors.push(format!("{}: {io}", spec_lock.display())),
                        }
                    }
                    Err(msg) => {
                        data["proof"] = json!(INCOMPLETE);
                        errors.push(msg);
                    }
                }
            }
        }
    }
    if (data["proof"] == CHECKED || data["proof"] == PARTIAL)
        && let Some(id) = &e.refuted
        && checked_claims.contains(id)
    {
        errors.push("Host observation conflicts with a checked Certora claim; compare inputs, assumptions, evaluator and WASM".into());
    }
    report::save(
        &suite,
        &output.dir,
        &e,
        &guarantees,
        &checked_claims,
        &partial_claims,
        &skipped_reasons,
        data,
        &errors,
    )?;
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors.join("\n"))
    }
}
