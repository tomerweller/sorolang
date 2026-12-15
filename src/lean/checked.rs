//! Data-only projection of typed source nodes. No target witness or model
//! generator is consulted. The reviewed Lean tables fix the expected data.
use super::{Expr, Kind, Stmt, Typed, quoted};

fn read_slot(e: &Expr) -> Option<String> {
    (e.kind() == Kind::Read && e.args.is_empty()).then(|| quoted(e.op.trim_start_matches('#')))
}

fn expr(e: &Expr) -> Option<String> {
    if e.ty().as_str() != "u32" {
        return None;
    }
    Some(match (e.kind(), e.op.as_str(), e.args.as_slice()) {
        (Kind::Value, op, []) => match op.parse::<u32>() {
            Ok(n) => format!("(.lit {n})"),
            Err(_) => format!("(.localVar {})", quoted(op)),
        },
        (Kind::Default, "@read_or", [slot, fallback]) => {
            format!("(.readOr {} {})", read_slot(slot)?, expr(fallback)?)
        }
        (Kind::Require, "trap", [slot]) => format!("(.required {})", read_slot(slot)?),
        (Kind::Checked, "+", [a, b]) => format!("(.add {} {})", expr(a)?, expr(b)?),
        _ => return None,
    })
}

fn stmt(s: &Stmt) -> Option<String> {
    Some(match (s.op.as_str(), s.args.as_slice()) {
        ("let", [x]) => format!(".bind {} {}", quoted(&s.name), expr(x)?),
        ("write", [x]) => format!(".write {} {}", quoted(&s.name), expr(x)?),
        ("extend", [t, r]) if s.name == "instance" => format!(".renew {} {}", expr(t)?, expr(r)?),
        ("return", [x]) => format!(".ret {}", expr(x)?),
        _ => return None,
    })
}

fn table(ir: &Typed) -> Option<String> {
    let c = &ir.contract;
    let mut cells = vec![];
    for (name, cell) in &c.storage {
        if cell.ty != "u32" || !cell.indices.is_empty() || !(0..=2).contains(&cell.class) {
            return None;
        }
        cells.push(format!(
            "⟨{},{},{}⟩",
            quoted(name),
            cell.class,
            quoted(&cell.key)
        ));
    }
    let mut exports = vec![];
    for f in &c.functions {
        if !f.public
            || f.imported
            || !matches!(f.output.as_str(), "u32" | "void")
            || f.params.iter().any(|(_, ty)| ty != "u32")
        {
            return None;
        }
        let params = f
            .params
            .iter()
            .map(|(n, _)| quoted(n))
            .collect::<Vec<_>>()
            .join(",");
        let body = f
            .body
            .iter()
            .map(stmt)
            .collect::<Option<Vec<_>>>()?
            .join(",");
        exports.push(format!(
            "⟨{},{},[{params}],{},[{body}]⟩",
            quoted(&f.name),
            f.view,
            f.output == "u32"
        ));
    }
    Some(format!("⟨[{}],[{}]⟩", cells.join(","), exports.join(",")))
}

pub fn emit(ir: &Typed) -> crate::Result<String> {
    table(ir).ok_or_else(|| (0, "outside checked source evaluator subset".into()))
}
