//! Present the evidence collected by the independent verification stages.
use super::*;
use crate::certora::{ProofStatus, RuleKind};
use crate::guarantees::{Channel, ReportClaim};
use serde_json::{Value, json};

pub(super) const CHECKED: &str = ProofStatus::Checked.as_str();
pub(super) const PARTIAL: &str = ProofStatus::Partial.as_str();
pub(super) const NOT_RUN: &str = "not run";
pub(super) const INCOMPLETE: &str = "incomplete";
pub(super) const TESTED: &str = "tested";
pub(super) const REFUTED: &str = "refuted";
pub(super) const NOT_OBSERVED: &str = "not observed";
pub(super) const OUTSIDE_PROOF: &str = "not applicable";
pub(super) const UNMODELED: &str = "unmodeled";
const HOST_SCOPE: &str = "Host observations use recording authorization to record requested principals and argument shapes; they do not prove signature, nonce, or credential rejection.";

pub(super) struct Report<'a> {
    pub suite: &'a Suite<'a>,
    pub source: &'a str,
    pub suite_sha256: String,
    pub mode: Mode,
    pub audit: String,
    pub audit_lock: LockStatus,
    pub spec_lock: LockStatus,
    pub host: HostRun,
    pub proof: Proof,
    pub guarantees: &'a Guarantees,
    pub errors: &'a [String],
}

impl Proof {
    fn status(&self) -> &'static str {
        match self {
            Self::NotRun => NOT_RUN,
            Self::EmissionFailed(_) | Self::Incomplete(_) => INCOMPLETE,
            Self::Proven(report) => report.status.as_str(),
        }
    }

    fn assumptions(&self) -> String {
        match self {
            Self::NotRun => "Certora Prover skipped (--quick)".into(),
            Self::EmissionFailed(msg) => format!("Certora bundle emission failed: {msg}"),
            Self::Incomplete(bundle) => certora::assumptions(bundle),
            Self::Proven(report) => report.assumptions.clone(),
        }
    }

    fn claim<'a>(
        &self,
        row: &ReportClaim,
        reason: Option<&'a str>,
    ) -> (&'static str, Option<&'a str>) {
        if row.channel != Channel::Formal {
            return (OUTSIDE_PROOF, row.reason);
        }
        let Self::Proven(report) = self else {
            return (self.status(), None);
        };
        if report.checked_claims.contains(&row.id) {
            return (CHECKED, None);
        }
        if report.partial_claims.contains(&row.id) {
            (PARTIAL, reason.or(Some("bounded i128 domain [-2^48, 2^48]; rerun with --bounded-i128 to accept this assumption")))
        } else {
            (UNMODELED, reason)
        }
    }

    fn certora_json(&self, guarantees: &Guarantees, compiled: &str) -> Value {
        let empty = BTreeMap::new();
        let (bundle, rules) = match self {
            Self::NotRun | Self::EmissionFailed(_) => {
                return json!({"release_sha256": compiled, "rules": {}, "skipped": []});
            }
            Self::Incomplete(bundle) => (bundle, &empty),
            Self::Proven(report) => (&report.bundle, &report.results),
        };
        let skipped: Vec<_> = bundle
            .skipped()
            .iter()
            .map(|s| {
                json!({
                    "method": s.id.method, "claim": s.id.statement(),
                    "reason": s.reason, "required": s.required,
                })
            })
            .collect();
        let mut entries = BTreeMap::new();
        for (name, method) in &guarantees.methods {
            let names = |kind| {
                bundle
                    .rules()
                    .iter()
                    .filter(|r| r.method == *name && r.kind == kind)
                    .map(|r| &r.name)
                    .collect::<Vec<_>>()
            };
            entries.insert(
                name,
                json!({
                    "inference_partial": method.partial,
                    "postconditions": names(RuleKind::Method),
                    "witnesses": names(RuleKind::Reachability),
                }),
            );
        }
        json!({
            "release_sha256": bundle.release_sha256(),
            "instrumented_sha256": hex_hash(&digest(bundle.wasm())),
            "rules": rules, "entries": entries, "skipped": skipped,
        })
    }
}

#[derive(Serialize)]
struct Claim<'a> {
    channel: &'static str,
    method: String,
    claim: String,
    source: &'static str,
    scope: &'static str,
    host: &'static str,
    observations: usize,
    proof: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    proof_note: Option<&'a str>,
}

#[derive(Default, Serialize)]
struct ClaimSummary {
    formal: usize,
    proven: usize,
    runtime: usize,
    tested: usize,
    audit: usize,
}

impl Report<'_> {
    fn claims(&self) -> (Vec<Claim<'_>>, ClaimSummary) {
        let mut summary = ClaimSummary::default();
        let mut rows = vec![];
        let e = &self.host.evidence;
        let mut skipped = BTreeMap::new();
        if let Proof::Proven(report) = &self.proof {
            for s in report.bundle.skipped() {
                skipped.insert(&s.id, s.reason.as_str());
            }
        }
        for row in self.guarantees.report_claims() {
            let observations = e.hits.get(&row.id).copied().unwrap_or_default();
            let refuted = e.refuted.as_ref() == Some(&row.id);
            let tested = !refuted && observations > 0;
            let (proof, proof_note) = self.proof.claim(&row, skipped.get(&row.id).copied());
            match row.channel {
                Channel::Formal => {
                    summary.formal += 1;
                    summary.proven += usize::from(proof == CHECKED);
                }
                Channel::Runtime => {
                    summary.runtime += 1;
                    summary.tested += usize::from(tested);
                }
                Channel::Audit => summary.audit += 1,
            }
            rows.push(Claim {
                channel: row.channel.label(),
                claim: row.id.statement(),
                scope: row.id.scope(),
                method: row.id.method,
                source: row.origin,
                host: if refuted {
                    REFUTED
                } else if tested {
                    TESTED
                } else {
                    NOT_OBSERVED
                },
                observations,
                proof,
                proof_note,
            });
        }
        (rows, summary)
    }
}

#[derive(Serialize)]
struct MutationSummary<'a> {
    eligible: usize,
    attempted: usize,
    limit: usize,
    truncated: bool,
    scopes: &'a BTreeMap<&'static str, mutation::Counts>,
    test: usize,
    spec: usize,
    inferred: usize,
    survived: usize,
    inconclusive: usize,
    spec_lock: LockStatus,
    selection: &'static str,
    exclusions: &'static str,
    interpretation: &'static str,
}

impl<'a> MutationSummary<'a> {
    fn new(run: &'a mutation::Run, spec_lock: LockStatus) -> Self {
        use mutation::{LIMIT, Outcome};
        let eligible = run.scopes.values().map(|c| c.eligible).sum();
        let mut summary = Self {
            eligible,
            attempted: run.rows.len(),
            limit: LIMIT,
            truncated: eligible > LIMIT,
            scopes: &run.scopes,
            test: 0,
            spec: 0,
            inferred: 0,
            survived: 0,
            inconclusive: 0,
            spec_lock,
            selection: "Round-robin across expanded root, imported and policy guard sites. Remove auth/emit/check/write/delete/extend, otherwise replace +, -, <, >, == or != on the first argument only.",
            exclusions: "No nested expression search, fixture tests or external contract mutations.",
            interpretation: "Authored tests and native specs take precedence. Inferred-only observations are not authored detections, even with a matched specification lock.",
        };
        for row in &run.rows {
            match row.outcome {
                Outcome::Test => summary.test += 1,
                Outcome::Spec => summary.spec += 1,
                Outcome::Inferred => summary.inferred += 1,
                Outcome::Survived => summary.survived += 1,
                Outcome::Inconclusive => summary.inconclusive += 1,
            }
        }
        summary
    }

    fn print(&self) -> Result<()> {
        println!(
            "Contract mutants: {}/{} attempted (limit {}, truncated: {})",
            self.attempted, self.eligible, self.limit, self.truncated
        );
        for (scope, counts) in self.scopes {
            println!(
                "  {}: {}/{}",
                scope.replace('_', " "),
                counts.attempted,
                counts.eligible
            );
        }
        println!("{}\n{}", self.selection, self.exclusions);
        println!(
            "Detected by authored tests: {} · native spec: {} · inferred only: {} (spec lock: {}) · survived: {} · inconclusive: {}",
            self.test,
            self.spec,
            self.inferred,
            serde_json::to_string(&self.spec_lock).map_err(err)?,
            self.survived,
            self.inconclusive
        );
        println!("{}", self.interpretation);
        Ok(())
    }
}

#[derive(Serialize)]
struct Summary<'a> {
    claims: Vec<Claim<'a>>,
    claim_summary: ClaimSummary,
    partial: Vec<&'a str>,
    coverage: BTreeMap<&'a str, Coverage>,
    no_success_observed: Vec<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    mutation_summary: Option<MutationSummary<'a>>,
}

impl Report<'_> {
    fn summary(&self) -> Summary<'_> {
        let (claims, claim_summary) = self.claims();
        let partial = self
            .guarantees
            .methods
            .iter()
            .filter(|(_, m)| m.partial)
            .map(|(name, _)| name.as_str())
            .collect();
        let mut coverage = BTreeMap::new();
        let mut no_success_observed = vec![];
        for f in self
            .suite
            .program
            .schema
            .functions
            .iter()
            .filter(|f| f.public)
        {
            let c = self
                .host
                .evidence
                .coverage
                .get(&f.name)
                .cloned()
                .unwrap_or_default();
            if c.success == 0 {
                no_success_observed.push(f.name.as_str());
            }
            coverage.insert(f.name.as_str(), c);
        }
        Summary {
            claims,
            claim_summary,
            partial,
            coverage,
            no_success_observed,
            mutation_summary: self
                .host
                .mutations
                .as_ref()
                .map(|run| MutationSummary::new(run, self.spec_lock)),
        }
    }

    fn json(&self, summary: &Summary, counterexample: Option<&Path>) -> Result<Value> {
        #[derive(Serialize)]
        struct Output<'a> {
            #[serde(flatten)]
            summary: &'a Summary<'a>,
            #[serde(flatten)]
            details: Value,
            source: &'a str,
            #[serde(skip_serializing_if = "Option::is_none")]
            artifacts: Option<&'a Artifacts>,
            #[serde(skip_serializing_if = "Option::is_none")]
            reference_sha256: Option<&'a str>,
            #[serde(skip_serializing_if = "Option::is_none")]
            counterexample: Option<&'a Path>,
            #[serde(skip_serializing_if = "Option::is_none")]
            reference_history: Option<&'a str>,
        }
        let e = &self.host.evidence;
        let compiled = hex_hash(&e.hash);
        let (reference, reference_sha256) = match &self.host.reference {
            Reference::NotSupplied => ("not supplied", None),
            Reference::Incomplete => (INCOMPLETE, None),
            Reference::Validated(hash) => {
                let status = if self.host.status == HostStatus::Completed {
                    "matched on generated traces"
                } else {
                    INCOMPLETE
                };
                (status, Some(hash.as_str()))
            }
        };
        let mutations = self.host.mutations.as_ref();
        let details = json!({
            "contract": self.suite.program.schema.name, "protocol": self.suite.protocol,
            "seed": e.seed, "cases": e.cases, "mode": self.mode,
            "suite_sha256": self.suite_sha256, "compiled_sha256": compiled,
            "audit": self.audit, "audit_lock": self.audit_lock, "spec_lock": self.spec_lock, "errors": self.errors,
            "host": self.host.status, "host_auth": "recording", "host_observation_scope": HOST_SCOPE,
            "reference": reference, "unsupported": e.unsupported,
            "exploration": {"reused_prefixes": e.feedback_rows, "sequences_with_adversaries": e.adversaries},
            "runs": {
                "examples": e.examples, "property_cases": e.properties, "discarded": e.discarded,
                "sequences": e.sequences, "generated_calls": e.generated,
                "foreign_calls_skipped": e.foreign, "differential_calls": e.comparisons,
            },
            "mutations": mutations.map_or(&[][..], |run| &run.rows),
            "mutation_status": if mutations.is_some() { "completed" } else { NOT_RUN },
            "proof": self.proof.status(), "assumptions": self.proof.assumptions(),
            "certora": self.proof.certora_json(self.guarantees, &compiled),
        });
        serde_json::to_value(Output {
            summary,
            details,
            source: self.source,
            artifacts: self.host.artifacts.as_ref(),
            reference_sha256,
            counterexample,
            reference_history: e.reference_history.as_deref(),
        })
        .map_err(err)
    }

    pub(super) fn save(mut self, out: &Path) -> Result<()> {
        let counterexample = if let Some(replay) = &mut self.host.evidence.replay {
            if self.suite.protocol != crate::DEFAULT_PROTOCOL {
                replay.insert_str(0, &format!("protocol {}\n", self.suite.protocol));
            }
            let path = out.join("counterexample.test.soro");
            crate::output::publish(&path, replay.as_bytes())?;
            eprintln!("Counterexample: {}", path.display());
            Some(path)
        } else {
            None
        };
        let summary = self.summary();
        let data = self.json(&summary, counterexample.as_deref())?;
        crate::output::publish(
            &out.join("report.json"),
            &serde_json::to_vec_pretty(&data).map_err(err)?,
        )?;
        let html = self.html(&summary, &data)?;
        crate::output::publish(&out.join("report.html"), html.as_bytes())?;
        self.print(&summary)?;
        println!("Report: {}", out.join("report.html").display());
        Ok(())
    }

    fn html(&self, summary: &Summary, data: &Value) -> Result<String> {
        let ClaimSummary {
            proven,
            formal,
            tested,
            runtime,
            audit,
        } = summary.claim_summary;
        let e = &self.host.evidence;
        let mut html = format!(
            "<!doctype html><meta charset=utf-8><title>Soro verification</title><style>body{{max-width:78rem;margin:3rem auto;font:16px system-ui;padding:1rem}}td,th{{text-align:left;padding:.6rem;border-bottom:1px solid #bbb}}pre,code{{overflow-wrap:anywhere;white-space:pre-wrap}}</style><h1>{} · {}</h1><p>Protocol {} · Seed {} · {} examples · {} property cases · {} generated calls</p><p>{proven}/{formal} formal claims proven · {tested}/{runtime} runtime requirements tested · {audit} static requirements</p><p>Proofs use a symbolic Soroban host. {HOST_SCOPE} Check the assumptions and uncovered methods below. Static requirements need separate review.</p>",
            escape(&self.suite.program.schema.name),
            if self.errors.is_empty() {
                "Completed"
            } else {
                "Failed"
            },
            self.suite.protocol,
            e.seed,
            e.examples,
            e.properties,
            e.generated
        );
        for (channel, heading) in [
            (Channel::Formal, "Formal claims"),
            (Channel::Runtime, "Runtime requirements"),
            (Channel::Audit, "Static review requirements"),
        ] {
            html += &format!(
                "<h2>{heading}</h2><table><tr><th>Entry<th>Requirement<th>Source<th>Host<th>Certora<th>Observations<th>Scope notes"
            );
            for row in summary
                .claims
                .iter()
                .filter(|r| r.channel == channel.label())
            {
                html += "<tr>";
                for field in [&row.method, &row.claim, row.source, row.host, row.proof] {
                    html += &format!("<td><code>{}</code>", escape(field));
                }
                html += &format!(
                    "<td>{}<td>{}",
                    row.observations,
                    escape(row.proof_note.unwrap_or_default())
                );
            }
            html += "</table>";
        }
        for key in [
            "errors",
            "no_success_observed",
            "partial",
            "unsupported",
            "coverage",
            "exploration",
            "runs",
            "host",
            "proof",
            "spec_lock",
            "audit_lock",
            "artifacts",
            "reference",
            "certora",
            "mutation_status",
            "mutation_summary",
            "mutations",
            "audit",
            "assumptions",
        ] {
            if key == "mutation_summary" && summary.mutation_summary.is_none() {
                continue;
            }
            let text = serde_json::to_string_pretty(&data[key]).map_err(err)?;
            html += &format!(
                "<h2>{}</h2><pre>{}</pre>",
                key.replace('_', " "),
                escape(data[key].as_str().unwrap_or(&text))
            );
        }
        Ok(html)
    }

    fn print(&self, summary: &Summary) -> Result<()> {
        let ClaimSummary {
            proven,
            formal,
            tested,
            runtime,
            audit,
        } = summary.claim_summary;
        let e = &self.host.evidence;
        let missing = &summary.no_success_observed;
        println!(
            "{} · protocol {} · seed {}\n{} examples, {} property cases ({} discarded), {} sequences, {} generated calls\nCertora: {} · {proven}/{formal} formal claims proven · {tested}/{runtime} runtime requirements tested · {audit} static requirements · {} partial methods · {} without observed success",
            self.suite.program.schema.name,
            self.suite.protocol,
            e.seed,
            e.examples,
            e.properties,
            e.discarded,
            e.sequences,
            e.generated,
            self.proof.status(),
            summary.partial.len(),
            missing.len()
        );
        if !missing.is_empty() {
            println!("No success observed: {missing:?}")
        }
        if !e.unsupported.is_empty() {
            println!("Unsupported generation: {:?}", e.unsupported)
        }
        println!(
            "Static review: {} advisory lines · audit lock: {} · specification lock: {}",
            self.audit
                .lines()
                .filter(|l| l.trim_start().starts_with("review "))
                .count(),
            serde_json::to_string(&self.audit_lock).map_err(err)?,
            serde_json::to_string(&self.spec_lock).map_err(err)?
        );
        if let Some(m) = &summary.mutation_summary {
            m.print()?;
        }
        Ok(())
    }
}

fn escape(text: &str) -> String {
    text.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
}
