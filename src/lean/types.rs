use super::*;
use crate::ir::{byte_length, element, map_types};
use std::collections::BTreeSet;

pub(super) fn ty(c: &Contract, t: &str) -> Result<String> {
    Ok(match t {
        "Unit" | "void" => "Unit".into(),
        "u32" | "i32" | "u64" | "i64" | "u128" | "i128" | "u256" | "i256" => "Int".into(),
        "Address" | "Val" | "Bytes" => t.into(),
        "bool" => "Bool".into(),
        "Symbol" => "String".into(),
        "String" => "Bytes".into(),
        "MuxedAddress" => "Muxed".into(),
        "OptionalId" => "(Option Nat)".into(),
        "Pair" => "(Int × Int)".into(),
        "AddressAmount" => "(Address × Int)".into(),
        "Outcome" if c.enums.contains_key(t) => "Receipt".into(),
        _ if byte_length(t).is_some() => "Bytes".into(),
        _ if let Some(inner) = element(t) => format!("(List {})", ty(c, inner)?),
        _ if let Some(inner) = t.strip_prefix("Option<").and_then(|s| s.strip_suffix('>')) => {
            format!("(Option {})", ty(c, inner)?)
        }
        _ if let Some((k, v)) = map_types(t) => format!("(List ({} × {}))", ty(c, k)?, ty(c, v)?),
        _ if let Some(parts) = t.strip_prefix("Tuple<").and_then(|s| s.strip_suffix('>')) => {
            // Inferred tuples may themselves hold tuples or typed maps.
            let mut depth = 0;
            let fields = parts
                .split(|ch| match ch {
                    '<' => {
                        depth += 1;
                        false
                    }
                    '>' => {
                        depth -= 1;
                        false
                    }
                    ',' => depth == 0,
                    _ => false,
                })
                .filter(|p| !p.is_empty())
                .map(|p| ty(c, p))
                .collect::<Result<Vec<_>>>()?;
            format!(
                "({})",
                if fields.is_empty() {
                    "Unit".into()
                } else {
                    fields.join(" × ")
                }
            )
        }
        _ if c.records.contains_key(t) || c.enums.contains_key(t) || c.schemas.contains_key(t) => {
            format!("R_{}", id(t))
        }
        _ => return Err((0, format!("unsupported Lean model type {t}"))),
    })
}

// The source permits forward references, whereas Lean elaborates in order.
pub(super) fn declarations(c: &Contract, out: &mut String) -> Result<()> {
    out.push_str("\ninductive ContractError where\n");
    if c.errors.is_empty() {
        out.push_str("  | noDeclaredErrors\n");
    }
    for name in c.errors.keys() {
        writeln!(out, "  | err_{}", id(name)).unwrap();
    }
    out.push_str("  deriving Repr, DecidableEq\n\ndef errorCode : ContractError → Nat\n");
    if c.errors.is_empty() {
        out.push_str("  | .noDeclaredErrors => 0\n");
    }
    for (name, code) in &c.errors {
        writeln!(out, "  | .err_{} => {code}", id(name)).unwrap();
    }
    let mut pending = c
        .records
        .keys()
        .chain(c.schemas.keys())
        .chain(c.enums.keys())
        .map(String::as_str)
        .filter(|k| *k != "Outcome")
        .collect::<BTreeSet<_>>();
    let mut mutual = false;
    let mut recursive_types = vec![];
    while !pending.is_empty() {
        let ready = pending.iter().copied().find(|n| {
            let fields = if let Some(fields) = c.records.get(*n) {
                fields.iter().map(|p| p.1.as_str()).collect()
            } else {
                c.schemas.get(*n).map(Schema::types).unwrap_or_default()
            };
            fields
                .iter()
                .all(|t| t.split(['<', '>', ',']).all(|p| !pending.contains(p)))
        });
        // If no declaration is ready, the remaining schemas include cycles.
        // Nested recursion through List supports structural BEq in Lean, but
        // not automatic DecidableEq. Keep DecidableEq for ordinary records.
        let n = ready.unwrap_or_else(|| {
            if !mutual {
                out.push_str("\nmutual\n");
                mutual = true;
            }
            pending.first().copied().unwrap()
        });
        pending.remove(n);
        let name = id(n);
        if let Some(fields) = c.records.get(n) {
            writeln!(out, "\nstructure R_{name} where").unwrap();
            for (key, t) in fields {
                writeln!(out, "  f_{} : {}", id(key), ty(c, t)?).unwrap();
            }
        } else if let Some(Schema::Tuple(fields)) = c.schemas.get(n) {
            writeln!(out, "\nstructure R_{name} where").unwrap();
            for (i, t) in fields.iter().enumerate() {
                writeln!(out, "  f_{i} : {}", ty(c, t)?).unwrap();
            }
        } else {
            writeln!(out, "\ninductive R_{name} where").unwrap();
            match c.schemas.get(n) {
                Some(Schema::Union(cases)) => {
                    for (case, ts) in cases {
                        write!(out, "  | c_{}", id(case)).unwrap();
                        for (i, t) in ts.iter().enumerate() {
                            write!(out, " (p{i} : {})", ty(c, t)?).unwrap();
                        }
                        out.push('\n');
                    }
                }
                Some(Schema::Numeric(cases)) => {
                    for (case, _) in cases {
                        writeln!(out, "  | c_{}", id(case)).unwrap();
                    }
                }
                _ => {
                    for case in &c.enums[n] {
                        writeln!(out, "  | c_{}", id(case)).unwrap();
                    }
                }
            }
        }
        if mutual {
            out.push_str("  deriving Repr, BEq\n");
            recursive_types.push(n);
        } else {
            out.push_str("  deriving Repr, DecidableEq\n");
            codec::encoder(c, n, out);
        }
        if let Some(Schema::Numeric(cases)) = c.schemas.get(n) {
            writeln!(out, "def R_{name}.number : R_{name} → Int").unwrap();
            for (case, v) in cases {
                writeln!(out, "  | .c_{} => {v}", id(case)).unwrap();
            }
        }
    }
    if mutual {
        out.push_str("end\n");
        for n in recursive_types {
            let name = id(n);
            writeln!(
                out,
                "def R_{name}.toVal (x : R_{name}) : Val := observe {} x",
                quoted(n)
            )
            .unwrap();
        }
    }
    Ok(())
}
