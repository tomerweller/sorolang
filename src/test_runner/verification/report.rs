use super::*;
use crate::certora::ProofStatus;

pub(super) const CHECKED: &str = ProofStatus::Checked.as_str();
pub(super) const PARTIAL: &str = ProofStatus::Partial.as_str();
pub(super) const NOT_RUN: &str = "not run";
pub(super) const INCOMPLETE: &str = "incomplete";
pub(super) const TESTED: &str = "tested";
pub(super) const REFUTED: &str = "refuted";
pub(super) const NOT_OBSERVED: &str = "not observed";
pub(super) const OUTSIDE_PROOF: &str = "not applicable";
pub(super) const UNMODELED: &str = "unmodeled";

fn escape(text: &str) -> String {
    text.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
}

#[allow(clippy::too_many_arguments)]
pub(super) fn save(
    s: &Suite,
    out: &Path,
    e: &Evidence,
    guarantees: &crate::guarantees::Guarantees,
    checked_claims: &std::collections::BTreeSet<ClaimId>,
    partial_claims: &std::collections::BTreeSet<ClaimId>,
    skipped_reasons: &BTreeMap<ClaimId, String>,
    mut data: Json,
    errors: &[String],
) -> Result<()> {
    let mut rows = vec![];
    let partial: Vec<_> = guarantees
        .methods
        .iter()
        .filter(|(_, m)| m.partial)
        .map(|(name, _)| name)
        .collect();
    for row in guarantees.report_claims() {
        let key = row.id;
        let method = &key.method;
        let claim = key.statement();
        let origin = row.origin;
        let hits = e.hits.get(&key).copied().unwrap_or_default();
        let status = if e.refuted.as_ref() == Some(&key) {
            REFUTED
        } else if hits > 0 {
            TESTED
        } else {
            NOT_OBSERVED
        };
        let scope = key.scope();
        let proof_ran = data["proof"] == CHECKED || data["proof"] == PARTIAL;
        let (proof_status, proof_note) = if row.channel != crate::guarantees::Channel::Formal {
            (OUTSIDE_PROOF, row.reason.map(str::to_owned))
        } else if proof_ran {
            if checked_claims.contains(&key) {
                (CHECKED, None)
            } else if partial_claims.contains(&key) {
                (
                    PARTIAL,
                    skipped_reasons.get(&key).cloned().or_else(|| {
                        Some("bounded i128 domain [-2^48, 2^48]; rerun with --bounded-i128 to accept this assumption".into())
                    }),
                )
            } else {
                (UNMODELED, skipped_reasons.get(&key).cloned())
            }
        } else {
            (data["proof"].as_str().unwrap_or(NOT_RUN), None)
        };
        let mut row = json!({"channel":row.channel.label(),"method":method,"claim":claim,"source":origin,"scope":scope,"host":status,"observations":hits,"proof":proof_status});
        if let Some(note) = proof_note {
            row["proof_note"] = json!(note);
        }
        rows.push(row);
    }
    let mut coverage = BTreeMap::new();
    let mut missing = vec![];
    for f in s.program.schema.functions.iter().filter(|f| f.public) {
        let empty = Coverage::default();
        let c = e.coverage.get(&f.name).unwrap_or(&empty);
        if c.success == 0 {
            missing.push(&f.name)
        }
        coverage.insert(&f.name,json!({"success":c.success,"rejections":c.failures,"max_cpu":c.cpu,"max_memory":c.memory,"max_ledger":c.ledger}));
    }
    let proven = rows.iter().filter(|r| r["proof"] == CHECKED).count();
    let formal = rows.iter().filter(|r| r["channel"] == "formal").count();
    let runtime = rows.iter().filter(|r| r["channel"] == "runtime").count();
    let tested = rows
        .iter()
        .filter(|r| r["channel"] == "runtime" && r["host"] == TESTED)
        .count();
    let audit = rows.len() - formal - runtime;
    data["claim_summary"] =
        json!({"formal":formal,"proven":proven,"runtime":runtime,"tested":tested,"audit":audit});
    data["claims"] = json!(rows);
    if data["mutation_status"] == "completed" {
        let mut run = data["mutations"].take();
        let mut summary = run["summary"].take();
        let mutants = run["rows"].as_array().unwrap();
        for key in ["test", "spec", "inferred", "survived", "inconclusive"] {
            summary[key] = json!(
                mutants
                    .iter()
                    .filter(|m| m["source"] == key || m["status"] == key)
                    .count()
            );
        }
        summary["spec_lock"] = data["spec_lock"].clone();
        summary["interpretation"] = json!(
            "Authored tests and native specs take precedence. Inferred-only observations are not authored detections, even with a matched specification lock."
        );
        data["mutation_summary"] = summary;
        data["mutations"] = run["rows"].take();
    }
    data["coverage"] = json!(coverage);
    data["partial"] = json!(partial);
    data["no_success_observed"] = json!(missing);
    data["errors"] = json!(errors);
    data["unsupported"] = json!(e.unsupported);
    data["exploration"] =
        json!({"reused_prefixes":e.feedback_rows,"sequences_with_adversaries":e.adversaries});
    data["runs"] = json!({"examples":e.examples,"property_cases":e.properties,"discarded":e.discarded,"sequences":e.sequences,"generated_calls":e.generated,"foreign_calls_skipped":e.foreign,"differential_calls":e.comparisons});
    let path = out.join("counterexample.test.soro");
    if let Some(replay) = &e.replay {
        crate::output::publish(&path, replay.as_bytes())?;
        data["counterexample"] = json!(path);
        eprintln!("Counterexample: {}", path.display());
    }
    crate::output::publish(
        &out.join("report.json"),
        &serde_json::to_vec_pretty(&data).map_err(err)?,
    )?;
    let mut html = format!(
        "<!doctype html><meta charset=utf-8><title>Soro verification</title><style>body{{max-width:78rem;margin:3rem auto;font:16px system-ui;padding:1rem}}td,th{{text-align:left;padding:.6rem;border-bottom:1px solid #bbb}}pre,code{{overflow-wrap:anywhere;white-space:pre-wrap}}</style><h1>{} · {}</h1><p>Protocol {} · Seed {} · {} examples · {} property cases · {} generated calls</p><p>{proven}/{formal} formal claims proven · {tested}/{runtime} runtime requirements tested · {audit} static requirements</p><p>Proofs use a symbolic Soroban host. Host observations use recording authorization to record requested principals and argument shapes; they do not prove signature, nonce, or credential rejection. Check the assumptions and uncovered methods below. Static requirements need separate review.</p>",
        escape(&s.program.schema.name),
        if errors.is_empty() {
            "Completed"
        } else {
            "Failed"
        },
        s.protocol,
        e.seed,
        e.examples,
        e.properties,
        e.generated
    );
    for (channel, heading) in [
        ("formal", "Formal claims"),
        ("runtime", "Runtime requirements"),
        ("audit", "Static review requirements"),
    ] {
        html += &format!(
            "<h2>{heading}</h2><table><tr><th>Entry<th>Requirement<th>Source<th>Host<th>Certora<th>Observations<th>Scope notes"
        );
        for row in rows.iter().filter(|r| r["channel"] == channel) {
            html += "<tr>";
            for k in ["method", "claim", "source", "host", "proof"] {
                html += &format!("<td><code>{}</code>", escape(row[k].as_str().unwrap()));
            }
            html += &format!(
                "<td>{}<td>{}",
                row["observations"],
                escape(row["proof_note"].as_str().unwrap_or_default())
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
        if key == "mutation_summary" && data.get(key).is_none() {
            continue;
        }
        let text = serde_json::to_string_pretty(&data[key]).map_err(err)?;
        html += &format!(
            "<h2>{}</h2><pre>{}</pre>",
            key.replace('_', " "),
            escape(data[key].as_str().unwrap_or(&text))
        );
    }
    crate::output::publish(&out.join("report.html"), html.as_bytes())?;
    println!(
        "{} · protocol {} · seed {}\n{} examples, {} property cases ({} discarded), {} sequences, {} generated calls\nCertora: {} · {proven}/{formal} formal claims proven · {tested}/{runtime} runtime requirements tested · {audit} static requirements · {} partial methods · {} without observed success",
        s.program.schema.name,
        s.protocol,
        e.seed,
        e.examples,
        e.properties,
        e.discarded,
        e.sequences,
        e.generated,
        data["proof"].as_str().unwrap(),
        partial.len(),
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
        data["audit"]
            .as_str()
            .unwrap()
            .lines()
            .filter(|l| l.trim_start().starts_with("review "))
            .count(),
        data["audit_lock"],
        data["spec_lock"]
    );
    if let Some(m) = data.get("mutation_summary") {
        println!(
            "Contract mutants: {}/{} attempted (limit {}, truncated: {})",
            m["attempted"], m["eligible"], m["limit"], m["truncated"]
        );
        for (scope, counts) in m["scopes"].as_object().unwrap() {
            println!(
                "  {}: {}/{}",
                scope.replace('_', " "),
                counts["attempted"],
                counts["eligible"]
            );
        }
        println!(
            "{}\n{}",
            m["selection"].as_str().unwrap(),
            m["exclusions"].as_str().unwrap()
        );
        println!(
            "Detected by authored tests: {} · native spec: {} · inferred only: {} (spec lock: {}) · survived: {} · inconclusive: {}",
            m["test"], m["spec"], m["inferred"], m["spec_lock"], m["survived"], m["inconclusive"]
        );
        println!("{}", m["interpretation"].as_str().unwrap());
    }
    println!("Report: {}", out.join("report.html").display());
    Ok(())
}
