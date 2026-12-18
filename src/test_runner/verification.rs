//! One host runner and one evidence model for examples and generated calls.
use super::*;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{fs, path::PathBuf};
mod explore;
mod mutation;
pub(super) mod observe;
mod report;
mod translation;
mod values;
use observe::observe;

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
    hits: BTreeMap<(String, String), usize>,
    refuted: Option<(String, String)>,
    expectation_failed: bool,
    unsupported: BTreeMap<String, String>,
    replay: Option<String>,
    witnesses: Vec<(String, Vec<ScVal>)>,
}
impl Evidence {
    fn violation(&mut self, method: &str, claim: &str) -> String {
        self.refuted = Some((method.into(), claim.into()));
        format!("{method}: violated {claim}")
    }
    fn hit(&mut self, method: &str, claim: &str) {
        *self.hits.entry((method.into(), claim.into())).or_default() += 1;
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
        if e.cases == 0 { 32 } else { e.cases }
    } else {
        1
    };
    let mut passed = 0;
    let title = &case.name;
    let run = |args: &[ScVal], e: &mut Evidence| -> Result<bool> {
        let mut t = Test::new(&p.wasm, &p.schema, root, protocol)?;
        e.hash = digest(&p.wasm);
        for ((param, _), value) in case.params.iter().zip(args) {
            if reserved_var(param) || p.schema.constants.contains_key(param) {
                return Err(format!("reserved test parameter {param}"));
            }
            t.vars.insert(param.clone(), value.clone());
        }
        for step in &case.checks {
            let result = t.step(step);
            if t.discarded {
                return Ok(false);
            }
            if let Err(msg) = result {
                e.expectation_failed = t.expectation_failed;
                return Err(format!(
                    "line {}: {msg}",
                    src[..step.at].bytes().filter(|b| *b == b'\n').count() + 1
                ));
            }
        }
        t.verify_mocks()
            .inspect_err(|_| e.expectation_failed = true)?;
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
            Err(failure) => {
                if !property {
                    return Err(format!("{title} {failure}"));
                }
                for i in 0..args.len() {
                    for simple in 0..2 {
                        let mut candidate = args.clone();
                        candidate[i] =
                            values::args(&p.schema, &case.params, e.seed, simple)?[i].clone();
                        if run(&candidate, &mut Evidence::default())
                            .is_err_and(|msg| msg.split(':').next() == failure.split(':').next())
                        {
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
                    "{title} seed {} case {row}: {failure}\n{bindings}",
                    e.seed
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

fn validate_artifacts(p: &Program, o: &Options) -> Result<Json> {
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
    if let Some(file) = &o.deployment {
        let expected = o
            .contract_id
            .as_ref()
            .ok_or("--deployment needs --contract-id")?
            .parse::<ContractId>()
            .map_err(err)?;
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
pub fn infer_lock(path: &Path, protocol: Option<u32>, write_lock: bool) -> Result<String> {
    let input = read_suite(path)?;
    let protocol = protocol.unwrap_or(input.protocol);
    if !matches!(protocol, 28 | 30) {
        return Err("supported target protocols: 28, 30".into());
    }
    let root = path.parent().unwrap_or(Path::new("."));
    let source = Source::new(&input.text[..input.contract_len], root);
    let (guarantees, bundle) = source.process(|ir| {
        let guarantees = crate::guarantees::extract(ir);
        let wasm = crate::backend::emit(ir, protocol)?;
        let bundle = crate::certora::build_bundle(&ir.contract, &guarantees, &wasm)
            .map_err(|msg| (0, msg))?;
        Ok((guarantees, bundle))
    })?;
    let report = crate::certora::prove_bundle(&bundle, &crate::certora::ProveOptions::default())?;
    let lock_text = guarantees.render_lock_with_coverage(
        protocol,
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
pub fn verify(path: &Path, o: &Options) -> Result<()> {
    let input = read_suite(path)?;
    let root = path.parent().unwrap_or(Path::new("."));
    let syntax::SuiteAst {
        contract: c,
        fixtures,
        tests,
        protocol,
        standalone,
    } = input
        .parse(root)
        .map_err(|(at, msg)| crate::format_error(&input.text, at, msg))?;
    let protocol = o.protocol.unwrap_or(protocol);
    let contract_len = input.contract_len;
    let src = input.text;
    // Reports are keyed by contract name, even for different source paths.
    // Own that destination through publication, including compilation failures.
    let out = Path::new("target/verification").join(&c.name);
    fs::create_dir_all(&out).map_err(err)?;
    let writer = fs::File::options()
        .write(true)
        .create(true)
        .truncate(false)
        .open(out.join(".writer"))
        .map_err(err)?;
    writer
        .try_lock()
        .map_err(|e| format!("cannot lock verification output {}: {e}", out.display()))?;
    for name in ["report.json", "report.html", "counterexample.test.soro"] {
        match fs::remove_file(out.join(name)) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e.to_string()),
            _ => {}
        }
    }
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
        6
    } else if o.deep {
        128
    } else {
        24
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
        "compiled_sha256":compiled_hex,"host":"not run","reference":"not supplied",
        "mode":if o.quick{"quick"}else if o.deep{"deep"}else{"default"},
        "audit":audit,"assumptions":if o.quick{"Certora Prover skipped (--quick)"}else{"pending"},
        "certora":{"release_sha256":compiled_hex,"rules":{},"skipped":[]},
        "mutations":[],"mutation_status":"not run","proof":"not run","spec_lock":"not checked"});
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
        data["artifacts"] = validate_artifacts(p, o)?;
        if protocol == 30
            && let Some(valid) = translation::validate(text, &p.wasm)
        {
            if !valid {
                return Err("arithmetic translation validation failed".into());
            }
            data["artifacts"]["semantic_equivalence"] = json!("exact arithmetic template checked");
        }
        let reference = if let Some(file) = &o.reference {
            data["reference"] = json!("incomplete");
            let wasm = fs::read(file).map_err(err)?;
            wasmparser::Validator::new()
                .validate_all(&wasm)
                .map_err(err)?;
            data["reference_sha256"] = json!(hex_hash(&digest(&wasm)));
            Some(Program {
                wasm,
                schema: p.schema.clone(),
                spec: Default::default(),
                observations: Default::default(),
            })
        } else {
            None
        };
        data["host"] = json!("incomplete");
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
    let mut skipped_reasons: BTreeMap<(String, String), String> = BTreeMap::new();
    if !o.quick {
        let bundle = if matches!(protocol, 28 | 30) {
            crate::certora::build_bundle(&p.schema, &guarantees, &p.wasm)
                .map_err(|msg| crate::format_error(text, 0, msg))
        } else {
            Err("supported target protocols: 28, 30".into())
        };
        match bundle {
            Err(msg) => {
                data["proof"] = json!("incomplete");
                data["assumptions"] = json!(format!("Certora bundle emission failed: {msg}"));
                errors.push(format!("verification incomplete: {msg}"));
            }
            Ok(bundle) => {
                let skipped_json: Vec<Json> = bundle
                    .skipped
                    .iter()
                    .map(|s| json!({"method": s.method, "claim": s.claim, "reason": s.reason, "required": s.required}))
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
                    skipped_reasons.insert((s.method.clone(), s.claim.clone()), s.reason.clone());
                }
                match crate::certora::prove_bundle(
                    &bundle,
                    &crate::certora::ProveOptions::default(),
                ) {
                    Ok(prove_report) => {
                        data["proof"] = json!(prove_report.status.as_str());
                        data["certora"]["rules"] = json!(prove_report.results);
                        checked_claims = prove_report.checked_claims;
                        partial_claims = prove_report.partial_claims;
                        let locked_text = guarantees.render_lock_with_coverage(
                            protocol,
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
                        data["proof"] = json!("incomplete");
                        errors.push(msg);
                    }
                }
            }
        }
    }
    if (data["proof"] == "checked" || data["proof"] == "partial")
        && let Some((ref method, ref claim)) = e.refuted
        && checked_claims.contains(&(method.clone(), claim.clone()))
    {
        errors.push("Host observation conflicts with a checked Certora claim; compare inputs, assumptions, evaluator and WASM".into());
    }
    report::save(
        &suite,
        &out,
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
