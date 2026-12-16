use super::{Expr, Kind, Stmt, Typed, quoted};

fn variable(e: &Expr) -> Option<String> {
    (e.kind() == Kind::Value && e.args.is_empty()).then(|| quoted(&e.op))
}

fn field(e: &Expr) -> Option<String> {
    let [v] = e.args.as_slice() else { return None };
    if e.kind() != Kind::Field {
        return None;
    }
    Some(format!(
        "{} {}",
        variable(v)?,
        quoted(e.op.strip_prefix('.')?)
    ))
}

fn word(e: &Expr) -> Option<String> {
    if e.ty().as_str() != "u32" {
        return None;
    }
    if e.kind() == Kind::Field {
        return Some(format!("(.field {})", field(e)?));
    }
    let name = variable(e)?;
    Some(match e.op.parse::<u32>() {
        Ok(n) => format!("(.lit {n})"),
        Err(_) => format!("(.word {name})"),
    })
}

fn arm(e: &Expr) -> Option<String> {
    let [v] = e.args.as_slice() else { return None };
    if e.kind() != Kind::Branch {
        return None;
    }
    Some(format!("{} {}", quoted(&e.op), word(v)?))
}

fn statement(ir: &Typed, s: &Stmt) -> Option<String> {
    let name = quoted(&s.name);
    let error = |n: &str| Some(format!("{} {}", quoted(n), ir.contract.errors.get(n)?));
    Some(match (s.op.as_str(), s.args.as_slice()) {
        ("check", [test]) if test.kind() == Kind::Compare && test.op == ">" => {
            let [x, y] = test.args.as_slice() else {
                return None;
            };
            format!(".greater {} {} {}", word(x)?, word(y)?, error(&s.name)?)
        }
        ("write", [i, v]) if v.kind() == Kind::Construct => {
            let [x, tag] = v.args.as_slice() else {
                return None;
            };
            let [ty] = tag.args.as_slice() else {
                return None;
            };
            if tag.kind() != Kind::Variant || variable(ty)? != quoted(tag.ty().as_str()) {
                return None;
            }
            format!(
                ".write {name} {} {} {} {} {}",
                word(i)?,
                quoted(v.ty().as_str()),
                word(x)?,
                quoted(tag.ty().as_str()),
                quoted(tag.op.strip_prefix('.')?)
            )
        }
        ("extend", [i, t, r]) => format!(".extend {name} {} {} {}", word(i)?, word(t)?, word(r)?),
        ("delete", [i]) => format!(".delete {name} {}", word(i)?),
        ("emit", [topic, i, x]) if s.name.is_empty() && topic.ty().as_str() == "Symbol" => {
            variable(topic)?;
            format!(
                ".emit {} {} {}",
                quoted(topic.op.strip_prefix('\'')?.strip_suffix('\'')?),
                word(i)?,
                word(x)?
            )
        }
        ("let", [req]) if req.kind() == Kind::Require => {
            let [slot] = req.args.as_slice() else {
                return None;
            };
            let [i] = slot.args.as_slice() else {
                return None;
            };
            if slot.kind() != Kind::Read {
                return None;
            }
            format!(
                ".require {name} {} {} {}",
                quoted(slot.op.strip_prefix('#')?),
                word(i)?,
                error(&req.op)?
            )
        }
        ("return", [m]) if m.kind() == Kind::Match => {
            let [tag, a, b] = m.args.as_slice() else {
                return None;
            };
            format!(".cases {} {} {}", field(tag)?, arm(a)?, arm(b)?)
        }
        _ => return None,
    })
}

pub(super) fn program(ir: &Typed) -> Option<String> {
    let c = &ir.contract;
    let (cell, st) = c.storage.first_key_value()?;
    if c.storage.len() != 1 || st.indices != ["u32"] {
        return None;
    }
    let [(a, t), (b, en)] = c.records.get(&st.ty)?.as_slice() else {
        return None;
    };
    if t != "u32" {
        return None;
    }
    let [left, right] = c.enums.get(en)?.as_slice() else {
        return None;
    };
    let mut entries = vec![];
    for f in &c.functions {
        if f.imported
            || !f.public
            || !matches!(f.output.as_str(), "void" | "u32")
            || f.params.iter().any(|(_, ty)| ty != "u32")
        {
            return None;
        }
        let args = f
            .params
            .iter()
            .map(|(n, _)| quoted(n))
            .collect::<Vec<_>>()
            .join(",");
        let body = f
            .body
            .iter()
            .map(|s| statement(ir, s))
            .collect::<Option<Vec<_>>>()?
            .join(",");
        entries.push(format!(
            "⟨{},{},[{args}],{},[{body}]⟩",
            quoted(&f.name),
            f.view,
            f.output == "u32"
        ));
    }
    Some(format!(
        "(⟨⟨{},{},{},{},{},{}⟩,{},{},{},[{}]⟩ : CheckedIndexedRecord.Program)",
        quoted(&st.ty),
        quoted(a),
        quoted(b),
        quoted(cell),
        st.class,
        quoted(&st.key),
        quoted(en),
        quoted(left),
        quoted(right),
        entries.join(",")
    ))
}
