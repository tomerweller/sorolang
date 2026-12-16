//! One host runner and one evidence model for examples and generated calls.
use super::*;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{fs, path::PathBuf};
mod explore;
mod interface;
mod mutation;
mod observe;
mod report;
mod translation;
mod values;
pub use interface::check_interface;
use observe::observe;

/// Host exploration, proof and comparison settings for [`verify`].
#[derive(Default)]
pub struct Options {
    /// Run boundary sequences without invoking Lean.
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
            if reserved_var(param) {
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
                return Err(format!(
                    "line {}: {msg}",
                    src[..step.at].bytes().filter(|b| *b == b'\n').count() + 1
                ));
            }
        }
        t.verify_mocks()?;
        observe(p, &t.calls, e)?;
        for call in t
            .calls
            .iter()
            .filter(|x| {
                x.success
                    && (x.name == "__constructor"
                        || x.implementation.as_ref().is_some_and(|h| h.0 == e.hash))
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
    let mut result = json!({"sha256":hex_hash(&hash),"wasm":"validated","artifact":"not supplied","deployment":"not supplied",
        "structural_replay":"not run","logical_model_agreement":"not established",
        "decoded_execution_preservation":"not assessed","checked_ir_correspondence":"not assessed"});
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

/// Return the exact bytes and replayable proof only after Lean has checked
/// translation. No contract-specific postconditions are required here.
pub fn compile_certified(source: &Source<'_>, protocol: u32) -> Result<(Vec<u8>, String)> {
    if !matches!(protocol, 28 | 30) {
        return Err("unsupported translation protocol".into());
    }
    source.process(|ir| {
        let wasm = crate::backend::emit(ir, protocol)?;
        wasmparser::Validator::new()
            .validate_all(&wasm)
            .map_err(|e| (0, e.to_string()))?;
        let proof = translation::certificate(ir, protocol, &wasm, source.text, None)
            .map_err(|e| (0, e))?
            .ok_or_else(|| (0, "program outside translation proof coverage".into()))?;
        Ok((wasm, proof))
    })
}

/// Check a supplied artifact and certificate without running
/// WASM lowering or serialization. The source is parsed and checked afresh.
pub fn check_translation(
    source: &Source<'_>,
    protocol: u32,
    wasm: &[u8],
    certificate: &str,
) -> Result<()> {
    wasmparser::Validator::new()
        .validate_all(wasm)
        .map_err(err)?;
    source.process(|ir| {
        translation::certificate(ir, protocol, wasm, source.text, Some(certificate))
            .map_err(|e| (0, e))?
            .ok_or_else(|| (0, "program outside translation proof coverage".into()))?;
        Ok(())
    })
}

/// Execute local host checks before invoking the caller's proof checker.
pub fn verify(path: &Path, o: &Options, prove: impl FnOnce() -> Result<String>) -> Result<()> {
    let (src, default_protocol) = suite_source(path)?;
    let protocol = o.protocol.unwrap_or(default_protocol);
    let root = path.parent().unwrap_or(Path::new("."));
    let (mut c, fixtures) =
        syntax::parse_suite(&src, root).map_err(|(at, msg)| crate::format_error(&src, at, msg))?;
    let tests = std::mem::take(&mut c.tests);
    let suite = Suite {
        program: compile_contract(c, protocol)?,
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
    let text = fs::read_to_string(path).map_err(err)?;
    let source = Source::new(&text, root);
    let (audit, baseline) = source.audit_with_baseline()?;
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
    let out = Path::new("target/verification").join(&p.schema.name);
    fs::create_dir_all(&out).map_err(err)?;
    let mut errors = vec![];
    let mut data = json!({"contract":p.schema.name,"source":path,"protocol":protocol,"seed":o.seed,"cases":cases,
        "compiled_sha256":hex_hash(&e.hash),"host":"not run","reference":"not supplied",
        "mode":if o.quick{"quick"}else if o.deep{"deep"}else{"default"},
        "audit":audit,"assumptions":source.lean_assumptions()?,"mutations":[],"mutation_status":"not run","proof":"not run","spec_lock":"not checked"});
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
    let check_translation = |data: &mut Json, e: &Evidence| -> Result<()> {
        if protocol == 30 {
            let template = translation::validate(&text, &p.wasm)?;
            if let Some(op) = template {
                data["artifacts"]["template"] = json!(op);
            }
        }
        if !o.quick
            && let Some(proof) = source.process(|ir| {
                translation::certificate(ir, protocol, &p.wasm, &text, None).map_err(|e| (0, e))
            })?
        {
            let file = format!("calc-{}.lean", hex_hash(&e.hash));
            fs::write(out.join(&file), &proof).map_err(err)?;
            data["artifacts"]["certificate_sha256"] = json!(hex_hash(&digest(proof.as_bytes())));
            data["artifacts"]["source_sha256"] = json!(hex_hash(&digest(text.as_bytes())));
            data["artifacts"]["structural_replay"] = json!("generated certificate checked");
            data["artifacts"]["logical_model_agreement"] = json!("fragment theorem");
            data["artifacts"]["certificate"] = json!(file);
        }
        Ok(())
    };
    let result: Result<()> = (|| {
        data["artifacts"] = validate_artifacts(p, o)?;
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
        check_translation(&mut data, &e)?;
        if o.deep {
            data["mutations"] = json!(mutation::run(&suite, &corpus, &e)?);
            data["mutation_status"] = json!("completed");
        }
        Ok(())
    })();
    if let Err(msg) = result {
        errors.push(msg)
    }
    let mut claims = source
        .emit_proofs()?
        .lines()
        .filter_map(|line| line.strip_prefix("-- lock "))
        .collect::<Vec<_>>()
        .join("\n");
    if !o.quick {
        match prove() {
            Ok(checked) => {
                data["proof"] = json!("checked");
                data["spec_lock"] = json!(if path.with_extension("spec.lock").exists() {
                    "matched"
                } else {
                    "absent"
                });
                claims = checked;
            }
            Err(msg) if msg.ends_with("proof=checked spec_lock=changed\n") => {
                data["proof"] = json!("checked");
                data["spec_lock"] = json!("changed");
                errors.push(msg);
            }
            Err(msg) => {
                data["proof"] = json!("incomplete");
                errors.push(msg);
            }
        }
    }
    if data["proof"] == "checked" && e.refuted.is_some() {
        errors.push("Host observation conflicts with a checked model claim; compare inputs, assumptions, evaluator and WASM".into());
    }
    report::save(&suite, &out, &e, &claims, data, &errors)?;
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors.join("\n"))
    }
}
