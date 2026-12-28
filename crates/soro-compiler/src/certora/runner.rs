//! Run the pinned prover and turn validated verdicts into coverage.
use super::{Bundle, ClaimId, ProofStatus, Rule, RuleKind, wasm::parse_module};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

// A serde_json::Value silently keeps the last verdict for a repeated key.
// Require unique names while the deserializer can still see every entry.
fn verdicts(raw: &str) -> serde_json::Result<BTreeMap<String, String>> {
    use serde::de::{Deserializer, Error, MapAccess, Visitor};

    #[derive(serde::Deserialize)]
    struct Report {
        #[serde(deserialize_with = "unique_rules")]
        rules: BTreeMap<String, String>,
    }

    fn unique_rules<'de, D: Deserializer<'de>>(
        de: D,
    ) -> std::result::Result<BTreeMap<String, String>, D::Error> {
        struct Rules;
        impl<'de> Visitor<'de> for Rules {
            type Value = BTreeMap<String, String>;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a map of unique rule names to verdicts")
            }

            fn visit_map<M: MapAccess<'de>>(
                self,
                mut map: M,
            ) -> std::result::Result<Self::Value, M::Error> {
                let mut rules = BTreeMap::new();
                while let Some((name, status)) = map.next_entry::<String, String>()? {
                    if rules.insert(name.clone(), status).is_some() {
                        return Err(M::Error::custom(format!("duplicate rule verdict: {name}")));
                    }
                }
                Ok(rules)
            }
        }
        de.deserialize_map(Rules)
    }

    // serde also accepts positional arrays for derived structs.
    if !raw.trim_start().starts_with('{') {
        return Err(serde_json::Error::custom("expected a report object"));
    }
    Ok(serde_json::from_str::<Report>(raw)?.rules)
}

#[test]
fn ambiguous_verdicts_are_not_proof() {
    for raw in [
        r#"{"rules":{"f":"FAIL","f":"SUCCESS"}}"#,
        r#"{"rules":{"f":"FAIL","\u0066":"SUCCESS"}}"#,
        r#"{"rules":{"f":"FAIL"},"rules":{"f":"SUCCESS"}}"#,
        r#"[{"f":"SUCCESS"}]"#,
        r#"{"rules":{"f":null}}"#,
        r#"{"rules":[]}"#,
        "{}",
    ] {
        assert!(verdicts(raw).is_err(), "{raw}");
    }
    let report = r#"{"metadata":{},"rules":{"f":"SUCCESS","witness":"FAIL"}}"#;
    let rules = verdicts(report).unwrap();
    assert_eq!(rules["f"], "SUCCESS");
    assert_eq!(rules["witness"], "FAIL");
}

/// Configuration for running Certora Prover on a compiled [`Bundle`].
#[derive(Clone, Debug)]
pub struct ProveOptions {
    /// Explicit path to `certora-prover-8.22.0-soro.1.jar`; overrides `SORO_CERTORA_JAR` and defaults.
    pub jar: Option<PathBuf>,
    /// Per-problem SMT solver timeout in seconds (passed as `-t`).
    pub timeout_secs: u64,
    /// Explicitly accept proofs whose symbolic i128 inputs/storage are bounded to [-2^48, 2^48].
    pub accept_bounded_i128: bool,
}

impl Default for ProveOptions {
    fn default() -> Self {
        Self {
            jar: None,
            timeout_secs: 45,
            accept_bounded_i128: false,
        }
    }
}

/// Verified Certora Prover execution results for a [`Bundle`].
#[derive(Clone, Debug)]
pub struct ProveReport {
    /// Compiled verification bundle that was checked.
    pub bundle: Bundle,
    /// Overall proof status (`Checked` with zero omissions, or `Partial` when
    /// some non-required claims remain unmodeled in Certora 8.22.0).
    pub status: ProofStatus,
    /// Per-rule verdict reported by Certora (`"SUCCESS"`, `"FAIL"`, etc.).
    pub results: BTreeMap<String, String>,
    /// `(method, claim)` pairs fully discharged by Certora (`"*"` for policies and invariants).
    pub checked_claims: BTreeSet<ClaimId>,
    /// `(method, claim)` pairs with partial Certora coverage (e.g. invariant proven
    /// on some entries while other entries were unsupported).
    pub partial_claims: BTreeSet<ClaimId>,
    /// Human-readable summary of verification assumptions and skipped claims.
    pub assumptions: String,
}

static RUN_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> std::result::Result<Self, String> {
        let root = std::env::temp_dir()
            .canonicalize()
            .map_err(|e| format!("prover temp directory: {e}"))?;
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
        loop {
            let id = RUN_COUNTER.fetch_add(1, Ordering::Relaxed);
            let path = root.join(format!("{prefix}-{}-{id}", std::process::id()));
            match builder.create(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(format!("{}: {e}", path.display())),
            }
        }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        if std::env::var_os("SORO_KEEP_CERTORA").as_deref() == Some("1".as_ref()) {
            eprintln!("Retained Certora run: {}", self.0.display());
        } else {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
}

// The solver timeout is per query. Bound the whole JVM independently,
// including startup and report generation. File-backed output prevents
// children holding inherited pipes from delaying the timeout.
fn run_java(
    command: &mut Command,
    dir: &Path,
) -> std::result::Result<(std::process::ExitStatus, String), String> {
    use std::time::{Duration, Instant};
    let limit = match std::env::var_os("SORO_CERTORA_WALL_SECS") {
        None => 3600,
        Some(raw) => raw
            .to_str()
            .and_then(|s| s.parse::<u64>().ok())
            .filter(|n| *n > 0)
            .ok_or("SORO_CERTORA_WALL_SECS must be a positive integer")?,
    };
    let path = dir.join("prover.log");
    let log = std::fs::File::create(&path).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    std::os::unix::process::CommandExt::process_group(command, 0);
    let mut child = command
        .stdin(std::process::Stdio::null())
        .stderr(log.try_clone().map_err(|e| e.to_string())?)
        .stdout(log)
        .spawn().map_err(|e| format!(
            "cannot run java for Certora Prover 8.22.0-soro.1 ({e}); install Java 21, z3, cvc5 and rustfilt on PATH or pass --quick"
        ))?;
    let start = Instant::now();
    loop {
        if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
            let bytes = std::fs::read(path).map_err(|e| e.to_string())?;
            return Ok((status, String::from_utf8_lossy(&bytes).into_owned()));
        }
        if start.elapsed().as_secs() >= limit {
            #[cfg(unix)]
            let _ = Command::new("kill")
                .args(["-KILL", "--", &format!("-{}", child.id())])
                .status();
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!(
                "verification incomplete: Certora exceeded {limit}s wall time"
            ));
        }
        std::thread::sleep(Duration::from_millis(100));
    }
}

const PROVER_JAR: &str = "certora-prover-8.22.0-soro.1.jar";

fn installed_jar(dirs: &[PathBuf]) -> Option<PathBuf> {
    dirs.iter()
        .map(|dir| dir.join(PROVER_JAR))
        .find(|p| p.is_file())
}

/// Locate the Certora Prover 8.22.0-soro.1 JAR from an explicit path, `SORO_CERTORA_JAR`,
/// or standard local locations.
pub fn find_jar(explicit: Option<&Path>) -> std::result::Result<PathBuf, String> {
    if let Some(p) = explicit {
        return if p.is_file() {
            Ok(p.to_path_buf())
        } else {
            Err(format!(
                "Certora Prover 8.22.0-soro.1 JAR not found at {}; pass --quick to run host checks without proofs",
                p.display()
            ))
        };
    }
    if let Ok(val) = std::env::var("SORO_CERTORA_JAR") {
        let trimmed = val.trim();
        if !trimmed.is_empty() {
            let p = PathBuf::from(trimmed);
            return if p.is_file() {
                Ok(p)
            } else {
                Err(format!(
                    "SORO_CERTORA_JAR points to missing file {}; set it to {PROVER_JAR} or pass --quick",
                    p.display()
                ))
            };
        }
    }
    let mut dirs = vec![PathBuf::from("target")];
    if let Ok(exe) = std::env::current_exe()
        && let Some(dir) = exe.parent()
    {
        dirs.push(dir.to_owned());
    }
    if let Ok(home) = std::env::var("HOME") {
        dirs.push(PathBuf::from(home).join(".local/share/soro"));
    }
    installed_jar(&dirs).ok_or_else(|| format!(
        "Certora Prover 8.22.0-soro.1 JAR not found; set SORO_CERTORA_JAR to {PROVER_JAR} (with Java 21, z3, cvc5 and rustfilt on PATH) or pass --quick to run host checks without proofs"
    ))
}

/// Render a human-readable summary of Certora verification assumptions and
/// explicitly unmodeled claims for a [`Bundle`].
pub fn assumptions(bundle: &Bundle) -> String {
    let mut out = String::new();
    let safety = bundle
        .rules
        .iter()
        .filter(|r| r.kind != RuleKind::Reachability)
        .count();
    let witnesses = bundle
        .rules
        .iter()
        .filter(|r| r.kind == RuleKind::Reachability)
        .count();
    writeln!(
        out,
        "engine: Certora Prover 8.22.0-soro.1 (Sunbeam Soroban WASM backend, -smt_useBV)"
    )
    .unwrap();
    writeln!(out, "release_wasm_sha256: {}", bundle.release_sha256).unwrap();
    writeln!(out, "object_domain: tag constraints alone do not establish live handles or fixed byte lengths; witnesses show model feasibility only").unwrap();
    if let Ok(module) = parse_module(&bundle.wasm) {
        let imports = module
            .imports
            .iter()
            .filter(|(m, _, _)| m != "env")
            .map(|(m, n, _)| {
                format!(
                    "{m}.{n}:{}",
                    crate::abi::host_name(m, n).unwrap_or("unknown")
                )
            })
            .collect::<Vec<_>>();
        writeln!(
            out,
            "instrumented_host_imports (presence does not imply modeled semantics): {}",
            imports.join(", ")
        )
        .unwrap();
    }
    writeln!(
        out,
        "auth: successful-return permission only; no request count, ordering or invocation trace"
    )
    .unwrap();
    writeln!(
        out,
        "instrumented_wasm_sha256: {:x}",
        Sha256::digest(&bundle.wasm)
    )
    .unwrap();
    for rule in bundle
        .rules
        .iter()
        .filter(|r| r.name.starts_with("__certora_rule_"))
    {
        writeln!(
            out,
            "scenario: {}",
            rule.claims
                .iter()
                .map(ClaimId::statement)
                .collect::<Vec<_>>()
                .join("; ")
        )
        .unwrap();
    }
    writeln!(
        out,
        "preservation: unmodified release imports, exports, data, globals, and function bodies verified"
    )
    .unwrap();
    writeln!(
        out,
        "rules: {safety} safety rules, {witnesses} reachability witnesses, {} skipped claims",
        bundle.skipped.len()
    )
    .unwrap();
    writeln!(
        out,
        "i128_domain: rule parameters and pre-state i128 storage reads bounded to [-2^48, 2^48] (I128Small tag 11) because Certora 8.22.0 obj_cmp models equality only on I128Object; spec arithmetic asserts magnitude <= 2^128 - 1 at every operation and validates post-state Val tags"
    )
    .unwrap();
    writeln!(
        out,
        "policy_errors: policy rules verify violating-precondition reachability and non-return on guard failure; Certora 8.22.0 models fail_with_error as an untyped trap, so named error identity is never counted as proven and relies on static policy lowering and host tests"
    )
    .unwrap();
    writeln!(out, "separate_requirements:").unwrap();
    for r in bundle.requirements() {
        writeln!(
            out,
            "  {} {}: {}",
            r.channel.label(),
            r.id.method,
            r.id.statement()
        )
        .unwrap();
        if let Some(why) = r.reason {
            writeln!(out, "    {why}").unwrap();
        }
    }
    if !bundle.skipped.is_empty() {
        writeln!(out, "unmodeled_claims:").unwrap();
        for s in &bundle.skipped {
            let tag = if s.required { "required" } else { "optional" };
            writeln!(
                out,
                "  - [{}|{}] {}: {}",
                s.id.method,
                tag,
                s.id.statement(),
                s.reason
            )
            .unwrap();
        }
    }
    out
}

/// Run custom assertion exports without assigning Soro claims, coverage,
/// release identity or a lock verdict to caller-provided WASM.
pub fn prove_harness(
    wasm: &[u8],
    exports: &[&str],
    opts: &ProveOptions,
) -> std::result::Result<BTreeMap<String, String>, String> {
    let rules = exports
        .iter()
        .map(|name| Rule {
            name: (*name).into(),
            kind: RuleKind::Method,
            method: (*name).into(),
            claims: vec![],
            expect_violation: false,
        })
        .collect::<Vec<_>>();
    run_prover(wasm, &rules, opts, "")
}

/// Run Certora Prover on a compiled [`Bundle`] and check that every safety rule
/// verifies and every reachability witness has its expected polarity (native
/// satisfy: SUCCESS; deliberate assertion violation: FAIL).
/// Fails closed if there are zero safety rules or any required claim was skipped.
pub fn prove_bundle(
    bundle: &Bundle,
    opts: &ProveOptions,
) -> std::result::Result<ProveReport, String> {
    let assumptions = assumptions(bundle);

    let unmet_required: Vec<String> = bundle
        .skipped
        .iter()
        .filter(|s| s.required)
        .map(|s| format!("[{}] {}: {}", s.id.method, s.id.statement(), s.reason))
        .collect();
    if !unmet_required.is_empty() {
        return Err(format!(
            "verification incomplete: required specification claims are not supported by Certora:\n  {}",
            unmet_required.join("\n  ")
        ));
    }

    let hint = if bundle.compares_64 {
        "\nThis contract compares i64 or u64 values. Certora 8.22.0 can disagree with the host on obj_cmp for these objects. Check the comparison with a host test or `soro verify --quick`."
    } else {
        ""
    };
    let results = run_prover(&bundle.wasm, &bundle.rules, opts, hint)?;
    Ok(coverage(
        bundle,
        results,
        assumptions,
        opts.accept_bounded_i128,
    ))
}

fn run_prover(
    wasm: &[u8],
    rules: &[Rule],
    opts: &ProveOptions,
    hint: &str,
) -> std::result::Result<BTreeMap<String, String>, String> {
    let safety_count = rules
        .iter()
        .filter(|r| r.kind != RuleKind::Reachability)
        .count();
    if safety_count == 0 {
        return Err(format!(
            "verification incomplete: zero Certora safety rules generated for this contract{hint}"
        ));
    }

    // Resolve relative overrides before changing the Java working directory.
    let jar = find_jar(opts.jar.as_deref())?
        .canonicalize()
        .map_err(|e| e.to_string())?;
    let mut hash = Sha256::new();
    let mut file = std::fs::File::open(&jar).map_err(|e| e.to_string())?;
    std::io::copy(&mut file, &mut hash).map_err(|e| e.to_string())?;
    if format!("{:x}", hash.finalize())
        != "1cb37e94b3e04347b9bf3612a77b46b704c09366c99b3437c16d406355a47653"
    {
        return Err(
            "verification incomplete: Certora Prover JAR SHA-256 does not match version 8.22.0-soro.1"
                .into(),
        );
    }
    let dir = TempDir::new("soro-certora-prove")?;
    let wasm_path = dir.0.join("check.wasm");
    std::fs::write(&wasm_path, wasm).map_err(|e| format!("{}: {e}", wasm_path.display()))?;
    let rule_names = rules
        .iter()
        .map(|r| r.name.as_str())
        .collect::<Vec<_>>()
        .join(",");
    let timeout = opts.timeout_secs.to_string();
    let (status, combined) = run_java(
        Command::new("java")
            .args([
                "-Dcvt.soroban.wholeQuery=true",
                "-jar",
                jar.to_str().ok_or("non-UTF-8 Certora JAR path")?,
                wasm_path.to_str().ok_or("non-UTF-8 temp WASM path")?,
                "-smt_useBV",
                "-multiAssertCheck",
                // Checked i128 multiplication and division process four
                // radix-2^32 digits. Keep unwinding assertions enabled.
                "-loopIter",
                "4",
                "-t",
                &timeout,
                "-rule",
                &rule_names,
            ])
            .env_remove("NO_PROXY")
            .env_remove("no_proxy")
            .env("TMPDIR", &dir.0)
            .current_dir(&dir.0),
        &dir.0,
    )?;
    let expected_code = if rules.iter().any(|r| r.expect_violation) {
        100
    } else {
        0
    };
    let report_paths: Vec<PathBuf> = std::fs::read_dir(&dir.0)
        .map_err(|e| e.to_string())?
        .filter_map(|e| e.ok().map(|e| e.path().join("Reports/output.json")))
        .filter(|p| p.exists())
        .collect();
    if report_paths.len() != 1 {
        return Err(format!(
            "verification incomplete: expected 1 Certora Reports/output.json, found {} (exit {:?})\n{}",
            report_paths.len(),
            status.code(),
            combined.trim()
        ));
    }
    let raw = std::fs::read_to_string(&report_paths[0]).map_err(|e| e.to_string())?;
    let rules_map = verdicts(&raw)
        .map_err(|e| format!("verification incomplete: invalid Certora output.json: {e}"))?;

    let expected_names: BTreeSet<&str> = rules.iter().map(|r| r.name.as_str()).collect();
    if expected_names.len() != rules.len() {
        return Err("verification incomplete: duplicate rule identity".into());
    }
    let actual_names: BTreeSet<&str> = rules_map.keys().map(String::as_str).collect();
    let unexpected: Vec<&str> = actual_names.difference(&expected_names).copied().collect();

    let mut results = BTreeMap::new();
    let mut failures = vec![];
    for rule in rules {
        let want = if rule.expect_violation {
            "FAIL"
        } else {
            "SUCCESS"
        };
        let got = rules_map
            .get(&rule.name)
            .map(String::as_str)
            .unwrap_or("MISSING")
            .to_owned();
        results.insert(rule.name.clone(), got.clone());
        if got != want {
            let detail = if rule.expect_violation && got == "SUCCESS" {
                format!(
                    "{} ({}) is vacuous/unreachable (expected FAIL, got SUCCESS)",
                    rule.name, rule.method
                )
            } else {
                format!(
                    "{} ({}) failed: expected {want}, got {got} [{}]",
                    rule.name,
                    rule.method,
                    rule.claims
                        .iter()
                        .map(ClaimId::statement)
                        .collect::<Vec<_>>()
                        .join("; ")
                )
            };
            failures.push(detail);
        }
    }
    if !unexpected.is_empty() {
        failures.push(format!(
            "unexpected rules in Certora output.json: {}",
            unexpected.join(", ")
        ));
    }
    if status.code() != Some(expected_code) {
        failures.push(format!(
            "unexpected Certora process exit code: expected {expected_code}, got {:?}",
            status.code()
        ));
    }
    if !failures.is_empty() {
        let mut msg = format!(
            "verification incomplete: Certora Prover reported rule failures:\n  {}{hint}",
            failures.join("\n  ")
        );
        if failures.iter().any(|f| {
            f.contains("got FAIL") && [" + ", " - ", " * "].iter().any(|op| f.contains(op))
        }) {
            msg.push_str("\nArithmetic failures include definedness checks: check each evaluated intermediate magnitude against 2^128 - 1, including in rule premises. Replay with a host test for unbounded specification arithmetic.");
        }
        if failures
            .iter()
            .any(|f| f.contains("got MISSING") || f.contains("exit code"))
            && !combined.trim().is_empty()
        {
            let tail: Vec<&str> = combined.lines().take(12).collect();
            msg.push_str("\nCertora output:\n");
            msg.push_str(&tail.join("\n"));
        }
        return Err(msg);
    }

    Ok(results)
}

fn coverage(
    bundle: &Bundle,
    results: BTreeMap<String, String>,
    assumptions: String,
    accept_bounded_i128: bool,
) -> ProveReport {
    let skipped_pairs: BTreeSet<ClaimId> = bundle.skipped.iter().map(|s| s.id.clone()).collect();
    let bounded = bundle.bounded_i128 && !accept_bounded_i128;
    let mut checked_claims = BTreeSet::new();
    let mut partial_claims = BTreeSet::new();
    for rule in &bundle.rules {
        if rule.expect_violation {
            continue;
        }
        for id in &rule.claims {
            match rule.kind {
                RuleKind::Reachability => continue,
                RuleKind::Invariant if skipped_pairs.contains(id) => {
                    partial_claims.insert(id.clone());
                }
                RuleKind::Method | RuleKind::Invariant | RuleKind::Policy if bounded => {
                    partial_claims.insert(id.clone());
                }
                RuleKind::Method | RuleKind::Invariant | RuleKind::Policy => {
                    checked_claims.insert(id.clone());
                }
            }
        }
    }

    let status = if bundle.skipped.is_empty() && partial_claims.is_empty() {
        ProofStatus::Checked
    } else {
        ProofStatus::Partial
    };

    ProveReport {
        bundle: bundle.clone(),
        status,
        results,
        checked_claims,
        partial_claims,
        assumptions,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn automatic_lookup_ignores_unversioned_jars() {
        let tmp = TempDir::new("soro-jar").unwrap();
        let dirs = [tmp.0.join("target"), tmp.0.join("bin")];
        for dir in &dirs {
            std::fs::create_dir(dir).unwrap();
        }
        std::fs::write(dirs[0].join("certora-prover.jar"), b"stale").unwrap();
        assert_eq!(installed_jar(&dirs), None);
        let jar = dirs[1].join(PROVER_JAR);
        std::fs::write(&jar, b"versioned").unwrap();
        assert_eq!(installed_jar(&dirs), Some(jar));
    }

    #[test]
    fn rule_only_i128_inputs_require_opt_in_for_checked_coverage_and_locks() {
        for (params, binding) in [("x: i128", ""), ("", "let x = symbolic<i128>();")] {
            let text = format!(
                "contract Inputs {{
                    pub fn ping() -> u32 {{ return 1 }}
                    spec {{ rule bound({params}) {{
                        {binding}
                        call ping()
                        assert x <= 281474976710656
                    }} }}
                }}"
            );
            let source = crate::Source::new(&text, std::path::Path::new("."));
            let (bundle, guarantees) = source.emit_certora_with_guarantees().unwrap();
            assert!(bundle.bounded_i128());
            assert!(bundle.skipped().is_empty());
            let ordinary = crate::emit_certora(&text.replace("i128", "u64")).unwrap();
            assert!(!ordinary.bounded_i128());
            let claim = &bundle
                .rules
                .iter()
                .find(|r| r.name == "__certora_rule_bound")
                .unwrap()
                .claims[0];
            let lock = |report: &ProveReport| {
                guarantees.render_lock_with_coverage(
                    crate::certora::lock_metadata(),
                    &report.checked_claims,
                    &report.partial_claims,
                )
            };
            // Test classification after successful rule execution, independently
            // of the prover. The assertion depends on the input restriction.
            let default = coverage(
                &bundle,
                BTreeMap::new(),
                String::new(),
                ProveOptions::default().accept_bounded_i128,
            );
            assert_eq!(default.status, ProofStatus::Partial);
            assert!(default.partial_claims.contains(claim));
            assert!(!default.checked_claims.contains(claim));
            assert!(
                lock(&default).contains(&format!("{} // explicit; partial\n", claim.statement()))
            );

            let accepted = coverage(&bundle, BTreeMap::new(), String::new(), true);
            assert_eq!(accepted.status, ProofStatus::Checked);
            assert!(accepted.checked_claims.contains(claim));
            assert!(!accepted.partial_claims.contains(claim));
            assert!(lock(&accepted).contains(&format!("{} // explicit\n", claim.statement())));
        }
    }

    #[test]
    fn bounded_i128_applies_to_the_whole_bundle() {
        for declaration in [
            "",
            "struct Unused { amount: i128 }",
            "interface Other { fn amount() -> i128 }",
            "pub fn echo(y: i128) -> i128 { return y }",
        ] {
            let text = format!(
                "contract Inputs {{
                    {declaration}
                    pub fn f(x: u32) -> u32 {{ return x }}
                    spec {{ f(x) {{ ensures result == x }} }}
                }}"
            );
            let source = crate::Source::new(&text, std::path::Path::new("."));
            let (bundle, guarantees) = source.emit_certora_with_guarantees().unwrap();
            assert_eq!(bundle.bounded_i128(), !declaration.is_empty());
            let id = guarantees.methods["f"].claims[0].id("f");
            assert_eq!(id.statement(), "ensures result == x");
            for accept in [false, true] {
                let report = coverage(&bundle, BTreeMap::new(), String::new(), accept);
                let partial = !declaration.is_empty() && !accept;
                assert_eq!(report.status == ProofStatus::Partial, partial);
                assert_eq!(report.partial_claims.contains(&id), partial);
                assert_eq!(report.checked_claims.contains(&id), !partial);
                let lock = guarantees.render_lock_with_coverage(
                    crate::certora::lock_metadata(),
                    &report.checked_claims,
                    &report.partial_claims,
                );
                assert_eq!(
                    lock.contains("ensures result == x // explicit; partial\n"),
                    partial
                );
            }
        }
    }
}
