use super::*;
fn escape(text: &str) -> String {
    text.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
}

pub(super) fn save(
    s: &Suite,
    out: &Path,
    e: &Evidence,
    claims: &str,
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
            rows.push(json!({"method":method,"claim":claim,"source":origin,"scope":scope,"host":status,"observations":hits,"proof":data["proof"]}));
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
        "<!doctype html><meta charset=utf-8><title>Soro verification</title><style>body{{max-width:78rem;margin:3rem auto;font:16px system-ui;padding:1rem}}td,th{{text-align:left;padding:.6rem;border-bottom:1px solid #bbb}}pre,code{{overflow-wrap:anywhere;white-space:pre-wrap}}</style><h1>{} · {}</h1><p>Protocol {} · Seed {} · {} examples · {} property cases · {} generated calls</p><p>Successful executions are witnesses, not a guarantee of reachability in production. Proofs concern the standalone model.</p><h2>Claims</h2><table><tr><th>Entry<th>Requirement<th>Source<th>Host<th>Lean",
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
        "mutation_status",
        "mutations",
        "audit",
        "assumptions",
    ] {
        let text = serde_json::to_string_pretty(&data[key]).map_err(err)?;
        html += &format!(
            "<h2>{}</h2><pre>{}</pre>",
            key.replace('_', " "),
            escape(data[key].as_str().unwrap_or(&text))
        );
    }
    fs::write(out.join("report.html"), html).map_err(err)?;
    println!(
        "{} · protocol {} · seed {}\n{} examples, {} property cases ({} discarded), {} sequences, {} generated calls\nLean: {} · {} claims · {} partial methods · {} without observed success",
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
    if let Some(ms) = data["mutations"].as_array().filter(|m| !m.is_empty()) {
        for status in ["detected", "survived", "inconclusive"] {
            println!(
                "Mutants {status}: {}",
                ms.iter().filter(|m| m["status"] == status).count()
            )
        }
    }
    println!("Report: {}", out.join("report.html").display());
    Ok(())
}
