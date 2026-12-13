//! Structured observations for contract data, independent of XDR byte layout.
use super::*;
use crate::ir::{byte_length, element, map_types};

fn cases(c: &Contract, n: &str) -> Vec<(String, Vec<String>)> {
    match c.schemas.get(n) {
        Some(Schema::Union(variants)) => variants.clone(),
        _ => c.enums[n].iter().map(|v| (v.clone(), vec![])).collect(),
    }
}

pub(super) fn encoder(c: &Contract, n: &str, out: &mut String) {
    let name = id(n);
    writeln!(out, "def R_{name}.toVal (x : R_{name}) : Val :=").unwrap();
    if let Some(fields) = c.records.get(n) {
        let mut fields = fields.iter().collect::<Vec<_>>();
        fields.sort_by_key(|(key, _)| key);
        let pairs = fields
            .into_iter()
            .map(|(key, t)| {
                let value = observe(c, t, &format!("x.f_{}", id(key)));
                format!("(Val.text \"Symbol\" {}, {value})", quoted(key))
            })
            .collect::<Vec<_>>();
        if n.starts_with("$event_") {
            writeln!(
                out,
                "  Val.dict ([{}].filter (fun p => match p.2 with | .unit => false | _ => true))",
                pairs.join(", ")
            )
            .unwrap();
        } else {
            writeln!(out, "  Val.dict [{}]", pairs.join(", ")).unwrap();
        }
    } else if let Some(Schema::Tuple(fields)) = c.schemas.get(n) {
        let xs = fields
            .iter()
            .enumerate()
            .map(|(i, t)| observe(c, t, &format!("x.f_{i}")))
            .collect::<Vec<_>>();
        writeln!(out, "  Val.vector [{}]", xs.join(", ")).unwrap();
    } else if let Some(Schema::Numeric(variants)) = c.schemas.get(n) {
        out.push_str("  match x with\n");
        for (v, num) in variants {
            writeln!(out, "  | .c_{} => .number \"u32\" {num}", id(v)).unwrap();
        }
    } else {
        out.push_str("  match x with\n");
        for (v, ts) in cases(c, n) {
            let mut xs = vec![format!("Val.text \"Symbol\" {}", quoted(&v))];
            let mut vars = vec![];
            for (i, t) in ts.iter().enumerate() {
                let var = format!("p{i}");
                xs.push(observe(c, t, &var));
                vars.push(var);
            }
            writeln!(
                out,
                "  | .c_{} {} => Val.vector [{}]",
                id(&v),
                vars.join(" "),
                xs.join(", ")
            )
            .unwrap();
        }
    }
}

// Generate only the decoders actually used by the contract. For recursive
// schemas the user supplies a terminating decoder via the typed host hook.
pub(super) fn decoder(c: &Contract, t: &str, x: &str, path: &mut Vec<String>) -> Option<String> {
    if path.iter().any(|p| p == t) || path.len() >= 32 {
        return None;
    }
    path.push(t.into());
    let result = decode_inner(c, t, x, path);
    path.pop();
    // Shared schemas can appear at many fields of the same type. Bound the
    // expanded term as well as depth before duplicating it into its parent.
    result.filter(|term| term.len() <= 32_768)
}

fn decode_inner(c: &Contract, t: &str, x: &str, path: &mut Vec<String>) -> Option<String> {
    let name = id(t);
    let var = format!("raw{}", path.len());
    let pattern = |pat: &str| format!("(match {x} with | {pat} a => some a | _ => none)");
    Some(match t {
        "Val" => format!("some {x}"),
        _ if let Some(fields) = t.strip_prefix("Tuple<").and_then(|s| s.strip_suffix('>')) => {
            let mut patterns = vec![];
            let mut values = vec![];
            for (i, field) in fields.split(',').enumerate() {
                let v = format!("{var}_{i}");
                values.push(format!("(← {})", decoder(c, field, &v, path)?));
                patterns.push(v);
            }
            format!(
                "(match {x}.elements with | some [{}] => (do {{ return ({}) }}) | _ => none)",
                patterns.join(", "),
                values.join(", ")
            )
        }
        "MuxedAddress" => format!("Wire.asMuxed {x}"),
        "OptionalId" => format!(
            "(match {x} with | .unit => some none | .number \"u64\" i => some (some i.toNat) | _ => none)"
        ),
        "Pair" | "AddressAmount" => {
            let first = if t == "Pair" {
                ".number \"i128\""
            } else {
                ".text \"Address\""
            };
            format!(
                "(match {x}.elements with | some [{first} a, .number \"i128\" b] => some (a,b) | _ => none)"
            )
        }
        "Unit" => format!("(match {x} with | .unit => some () | _ => none)"),
        "u32" | "i32" | "u64" | "i64" | "u128" | "i128" | "u256" | "i256" => format!(
            "(match {x} with | .number \"{t}\" a => if inRange {} {} a then some a else none | _ => none)",
            &t[1..],
            t.starts_with('i')
        ),
        "bool" => pattern(".boolean"),
        "Symbol" | "Address" => pattern(&format!(".text \"{t}\"")),
        "String" | "Bytes" => pattern(&format!(".bytes \"{t}\"")),
        _ if let Some(len) = byte_length(t) => {
            format!("({x}.rawBytes.filter (fun bs => bs.length == {len}))")
        }
        _ if let Some(inner) = element(t) => {
            let body = decoder(c, inner, &var, path)?;
            format!("({x}.elements.bind (fun xs => xs.mapM (fun {var} => {body})))")
        }
        _ if let Some(inner) = t.strip_prefix("Option<").and_then(|s| s.strip_suffix('>')) => {
            let body = decoder(c, inner, &var, path)?;
            format!("({x}.option (fun {var} => {body}))")
        }
        _ if let Some((k, v)) = map_types(t) => {
            let key = decoder(c, k, &format!("{var}.1"), path)?;
            let value = decoder(c, v, &format!("{var}.2"), path)?;
            format!(
                "({x}.pairs.bind (fun ps => ps.mapM (fun {var} => do {{ return (← {key}, ← {value}) }})))"
            )
        }
        _ if let Some(fields) = c.records.get(t) => {
            let mut steps = vec![format!("let {var} ← {x}.fields")];
            let mut args = vec![];
            for (i, (key, field)) in fields.iter().enumerate() {
                let v = format!("{var}_{i}");
                steps.push(format!("let {v} ← List.lookup {} {var}", quoted(key)));
                args.push(format!("(← {})", decoder(c, field, &v, path)?));
            }
            format!(
                "(do {{ {}; return R_{name}.mk {} }})",
                steps.join("; "),
                args.join(" ")
            )
        }
        _ if let Some(Schema::Numeric(variants)) = c.schemas.get(t) => {
            let mut arms = String::new();
            for (tag, num) in variants {
                write!(
                    arms,
                    " | .number \"u32\" {num} => some R_{name}.c_{}",
                    id(tag)
                )
                .unwrap();
            }
            format!("(match {x} with{arms} | _ => none)")
        }
        _ if c.schemas.contains_key(t) || (c.enums.contains_key(t) && t != "Outcome") => {
            let variants = if let Some(Schema::Tuple(fields)) = c.schemas.get(t) {
                vec![(String::new(), fields.clone())]
            } else {
                cases(c, t)
            };
            let mut arms = String::new();
            for (tag, fields) in variants {
                let mut pats = vec![];
                let constructor = if tag.is_empty() {
                    "mk".into()
                } else {
                    pats.push(format!(".text \"Symbol\" {}", quoted(&tag)));
                    format!("c_{}", id(&tag))
                };
                let mut args = vec![];
                for (i, field) in fields.iter().enumerate() {
                    let v = format!("{var}_{i}");
                    args.push(format!("(← {})", decoder(c, field, &v, path)?));
                    pats.push(v);
                }
                write!(
                    arms,
                    " | some [{}] => (do {{ return R_{name}.{constructor} {} }})",
                    pats.join(", "),
                    args.join(" ")
                )
                .unwrap();
            }
            format!("(match {x}.elements with{arms} | _ => none)")
        }
        _ => return None,
    })
}
