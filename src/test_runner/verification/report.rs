use super::*;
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
    claims: &str,
    checked_claims: &std::collections::BTreeSet<(String, String)>,
    partial_claims: &std::collections::BTreeSet<(String, String)>,
    skipped_reasons: &BTreeMap<(String, String), String>,
    mut data: Json,
    errors: &[String],
) -> Result<()> {
    let mut rows = vec![];
    let mut method = "*";
    let mut partial = vec![];
    for raw in claims.lines() {
        let line = raw.trim();
        if line.ends_with('{') && line.contains('(') {
            method = line.split('(').next().unwrap();
            if method == "init" {
                method = "__constructor"
            }
        } else if line == "}" {
            method = "*"
        } else if line.starts_with("partial") {
            partial.push(method)
        } else if [
            "rule ",
            "ensures ",
            "invariant ",
            "on_failure ",
            "rejects ",
            "policy ",
        ]
        .iter()
        .any(|prefix| line.starts_with(prefix))
        {
            let (claim, origin) = line.split_once(" // ").unwrap_or((
                line,
                if line.starts_with("policy ") {
                    "policy"
                } else if line.starts_with("on_failure ") {
                    "Core_v1"
                } else {
                    "inferred"
                },
            ));
            let key = (method.into(), claim.into());
            let hits = e.hits.get(&key).copied().unwrap_or_default();
            let status = if e.refuted.as_ref() == Some(&key) {
                "refuted"
            } else if hits > 0 {
                "tested"
            } else {
                "not observed"
            };
            let scope = claim.split_whitespace().next().unwrap();
            let proof_ran = data["proof"] == "checked" || data["proof"] == "partial";
            // A named-error policy is reported as two claims so the prover is
            // credited for non-return only, never for the identity of the error.
            if proof_ran && let Some(non_return) = crate::guarantees::policy_non_return_claim(claim)
            {
                let proven = checked_claims.contains(&(method.into(), non_return.clone()));
                rows.push(json!({"method":method,"claim":non_return,"source":origin,"scope":scope,"host":status,"observations":hits,"proof":if proven { "checked" } else { "unmodeled" }}));
            }
            let (proof_status, proof_note) = if proof_ran {
                if checked_claims.contains(&key) {
                    ("checked", None)
                } else if partial_claims.contains(&key) {
                    ("partial", skipped_reasons.get(&key).cloned())
                } else if claim == "on_failure rollback" && hits > 0 {
                    ("host-checked", None)
                } else {
                    ("unmodeled", skipped_reasons.get(&key).cloned())
                }
            } else {
                (data["proof"].as_str().unwrap_or("not run"), None)
            };
            let mut row = json!({"method":method,"claim":claim,"source":origin,"scope":scope,"host":status,"observations":hits,"proof":proof_status});
            if let Some(note) = proof_note {
                row["proof_note"] = json!(note);
            }
            rows.push(row);
        }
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
        fs::write(&path, replay).map_err(err)?;
        data["counterexample"] = json!(path);
        eprintln!("Counterexample: {}", path.display());
    } else if path.exists() {
        fs::remove_file(&path).map_err(err)?
    }
    fs::write(
        out.join("report.json"),
        serde_json::to_vec_pretty(&data).map_err(err)?,
    )
    .map_err(err)?;
    let mut html = format!(
        "<!doctype html><meta charset=utf-8><title>Soro verification</title><style>body{{max-width:78rem;margin:3rem auto;font:16px system-ui;padding:1rem}}td,th{{text-align:left;padding:.6rem;border-bottom:1px solid #bbb}}pre,code{{overflow-wrap:anywhere;white-space:pre-wrap}}</style><h1>{} · {}</h1><p>Protocol {} · Seed {} · {} examples · {} property cases · {} generated calls</p><p>Successful executions are witnesses, not a guarantee of reachability in production. Certora rules verify the unmodified compiled Soroban WASM directly.</p><h2>Claims</h2><table><tr><th>Entry<th>Requirement<th>Source<th>Host<th>Certora",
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
    for row in &rows {
        html += "<tr>";
        for k in ["method", "claim", "source", "host", "proof"] {
            html += &format!("<td><code>{}</code>", escape(row[k].as_str().unwrap()));
        }
    }
    html += "</table>";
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
    fs::write(out.join("report.html"), html).map_err(err)?;
    let proven = rows.iter().filter(|r| r["proof"] == "checked").count();
    let unmodeled = rows
        .iter()
        .filter(|r| r["proof"] == "unmodeled" || r["proof"] == "partial")
        .count();
    println!(
        "{} · protocol {} · seed {}\n{} examples, {} property cases ({} discarded), {} sequences, {} generated calls\nCertora: {} · {} claims ({} proven, {} unmodeled) · {} partial methods · {} without observed success",
        s.program.schema.name,
        s.protocol,
        e.seed,
        e.examples,
        e.properties,
        e.discarded,
        e.sequences,
        e.generated,
        data["proof"].as_str().unwrap(),
        rows.len(),
        proven,
        unmodeled,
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
