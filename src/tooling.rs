use crate::{compile, syntax};
use soroban_env_host::{
    Env, EnvBase, Host, Symbol, TryFromVal, Val, testutils::generate_account_id,
};

/// Reindent without changing comments, literals, or the token sequence.
pub fn format_source(src: &str) -> Result<String, String> {
    let tokens = syntax::lex(src).map_err(|(_, e)| e)?;
    let mut iter = tokens.into_iter().peekable();
    let mut formatted = String::new();
    let (mut pos, mut depth) = (0usize, 0usize);
    for line in src.split_inclusive('\n') {
        let end = pos + line.len();
        let text = line.trim();
        let indent = depth.saturating_sub(usize::from(text.starts_with(['}', ')', ']'])));
        if !text.is_empty() {
            formatted += &"    ".repeat(indent);
            formatted += text;
        }
        formatted.push('\n');
        while let Some(&(tok, i)) = iter.peek() {
            if i >= end {
                break;
            }
            match tok {
                "{" | "(" | "[" => depth += 1,
                "}" | ")" | "]" => depth = depth.saturating_sub(1),
                _ => {}
            }
            iter.next();
        }
        pos = end;
    }
    if compile(src)? != compile(&formatted)? {
        return Err("formatting changed generated code".into());
    }
    Ok(formatted)
}

fn literal(host: &Host, expr: &syntax::Expr) -> Result<Val, String> {
    let text = expr.op.as_str();
    if let Some(n) = text
        .strip_suffix("i128")
        .and_then(|n| n.replace('_', "").parse::<i128>().ok())
    {
        return Val::try_from_val(host, &n).map_err(|e| format!("{e:?}"));
    }
    if let Ok(n) = text.replace('_', "").parse::<u32>() {
        return Ok(n.into());
    }
    if let Ok(b) = text.parse::<bool>() {
        return Ok(b.into());
    }
    Err(format!(
        "unsupported test literal `{text}`; use u32, i128 or bool"
    ))
}

pub fn run_tests(src: &str) -> Result<usize, String> {
    let wasm = compile(src)?;
    let contract = syntax::parse(src).map_err(|(_, e)| e)?;
    let count = contract.tests.len();
    if count == 0 {
        return Err("no test blocks found".into());
    }
    for (name, assertions) in contract.tests {
        let h = Host::test_host_with_recording_footprint();
        let id = h
            .register_test_contract_wasm_from_source_account(
                &wasm,
                generate_account_id(&h),
                [0; 32],
            )
            .map_err(|e| format!("{name}: {e:?}"))?;
        h.set_authorization_entries(vec![])
            .map_err(|e| format!("{e:?}"))?;
        for check in assertions {
            let call = &check.args[0];
            let sym = Symbol::try_from_val(&h, &&call.op[1..]).map_err(|e| format!("{e:?}"))?;
            let args = call
                .args
                .iter()
                .map(|e| literal(&h, e))
                .collect::<Result<Vec<_>, _>>()?;
            let expected = literal(&h, &check.args[1])?;
            let got = h
                .vec_new_from_slice(&args)
                .and_then(|vs| h.call(id, sym, vs))
                .map_err(|e| format!("{name}: {}: {e:?}", call.op))?;
            let same = if check.args[1].op.ends_with("i128") {
                i128::try_from_val(&h, &got).ok() == i128::try_from_val(&h, &expected).ok()
            } else {
                got.get_payload() == expected.get_payload()
            };
            if !same {
                return Err(format!(
                    "{name}: {} returned {got:?}, expected {expected:?}",
                    call.op
                ));
            }
        }
    }
    Ok(count)
}
