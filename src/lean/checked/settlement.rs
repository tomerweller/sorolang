use super::{Expr, Kind, Stmt, Typed, quoted};
use crate::ir::Op;

fn arg(e: &Expr, ty: &str) -> Option<String> {
    (e.kind() == Kind::Value && e.ty().as_str() == ty && e.args.is_empty()).then(|| quoted(&e.op))
}
fn addr(e: &Expr) -> Option<String> {
    arg(e, "Address")
}
fn num(e: &Expr) -> Option<String> {
    arg(e, "i128")
}

fn statement(s: &Stmt) -> Option<String> {
    let args = |a: &Expr, b: &Expr, c: &Expr, x: &Expr, y: &Expr| {
        Some(format!(
            "{} {} {} {} {}",
            addr(a)?,
            addr(b)?,
            addr(c)?,
            num(x)?,
            num(y)?
        ))
    };
    Some(match (s.op.as_str(), s.args.as_slice()) {
        ("check", [test]) if test.kind() == Kind::Compare && test.op == ">=" => {
            let [x, y] = test.args.as_slice() else {
                return None;
            };
            format!(".minimum {} {} {}", num(x)?, num(y)?, quoted(&s.name))
        }
        ("auth", [who, a, b, x, y]) if s.name == "scoped" => {
            format!(".scope {}", args(who, a, b, x, y)?)
        }
        ("do", [e]) if e.kind() == Kind::LocalCall => {
            let [a, b, c, x, y] = e.args.as_slice() else {
                return None;
            };
            format!(
                ".invoke {} {}",
                quoted(e.op.strip_prefix('@')?),
                args(a, b, c, x, y)?
            )
        }
        _ => return None,
    })
}

fn transfer(ir: &Typed, s: &Stmt) -> Option<String> {
    let [e] = s.args.as_slice() else { return None };
    if s.op != "do" || e.kind() != Kind::Call || ir.contract.interfaces.get(&e.op)?.output != "void"
    {
        return None;
    }
    let [asset, from, to, value] = e.args.as_slice() else {
        return None;
    };
    let party = |v: &Expr| {
        Some(
            if v.kind() == Kind::Builtin(Op::SelfAddress) && v.args.is_empty() {
                ".current".to_owned()
            } else {
                format!("(.named {})", addr(v)?)
            },
        )
    };
    let amount = match (value.kind(), value.args.as_slice()) {
        (Kind::Checked, [x, y]) if value.op == "-" && value.ty().as_str() == "i128" => {
            format!(".sub {} {}", num(x)?, num(y)?)
        }
        _ => format!(".named {}", num(value)?),
    };
    Some(format!(
        "⟨{},{},{},{},{amount}⟩",
        quoted(&e.op),
        addr(asset)?,
        party(from)?,
        party(to)?
    ))
}

pub(super) fn program(ir: &Typed) -> Option<String> {
    let c = &ir.contract;
    if !c.storage.is_empty() || !c.events.is_empty() {
        return None;
    }
    let mut entries = vec![];
    let mut helpers = vec![];
    for f in &c.functions {
        if f.imported || f.view || f.output != "void" {
            return None;
        }
        let names = f
            .params
            .iter()
            .map(|(n, _)| quoted(n))
            .collect::<Vec<_>>()
            .join(",");
        let types = f.params.iter().map(|(_, t)| t.as_str());
        if f.public {
            if !types.eq([
                "Address", "Address", "Address", "Address", "i128", "i128", "i128", "i128",
            ]) {
                return None;
            }
            let body = f
                .body
                .iter()
                .map(statement)
                .collect::<Option<Vec<_>>>()?
                .join(",");
            entries.push(format!("⟨{},[{names}],[{body}]⟩", quoted(&f.name)));
        } else {
            if !types.eq(["Address", "Address", "Address", "i128", "i128"]) {
                return None;
            }
            let body = f
                .body
                .iter()
                .map(|s| transfer(ir, s))
                .collect::<Option<Vec<_>>>()?
                .join(",");
            helpers.push(format!("⟨{},[{names}],[{body}]⟩", quoted(&f.name)));
        }
    }
    let errors = c
        .errors
        .iter()
        .map(|(k, n)| format!("({},{n})", quoted(k)))
        .collect::<Vec<_>>()
        .join(",");
    Some(format!(
        "(⟨[{errors}],[{}],[{}]⟩ : CheckedSettlement.Program)",
        entries.join(","),
        helpers.join(",")
    ))
}
