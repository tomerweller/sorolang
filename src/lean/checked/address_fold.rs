use super::{Expr, Kind, Stmt, Typed, quoted};
use crate::ir::Op;

fn arg(e: &Expr, ty: &str) -> Option<String> {
    (e.kind() == Kind::Value && e.args.is_empty() && e.ty().as_str() == ty).then(|| quoted(&e.op))
}

fn unit(e: &Expr) -> bool {
    e.kind() == Kind::Builtin(Op::Unit) && e.args.is_empty()
}

fn effect(s: &Stmt) -> Option<String> {
    let name = quoted(&s.name);
    Some(match (s.op.as_str(), s.args.as_slice()) {
        ("write", [x, u]) if unit(u) => format!(".write {name} {}", arg(x, "Address")?),
        ("check", [e]) if e.kind() == Kind::Builtin(Op::Present) => {
            let [read] = e.args.as_slice() else {
                return None;
            };
            let [x] = read.args.as_slice() else {
                return None;
            };
            if read.kind() != Kind::Read {
                return None;
            }
            format!(
                ".member {} {} {name}",
                quoted(read.op.strip_prefix('#')?),
                arg(x, "Address")?
            )
        }
        ("do", [e]) if e.kind() == Kind::Builtin(Op::DelegateAuth) => {
            let [x] = e.args.as_slice() else { return None };
            format!(".grant {}", arg(x, "Address")?)
        }
        _ => return None,
    })
}

fn statement(s: &Stmt) -> Option<String> {
    let [e] = s.args.as_slice() else { return None };
    let name = quoted(&s.name);
    Some(match (s.op.as_str(), e.kind(), e.args.as_slice()) {
        ("let", Kind::Builtin(Op::DelegatedSigners), []) => format!(".fetch {name}"),
        ("check", Kind::Compare, [len, n])
            if e.op == ">" && len.kind() == Kind::Builtin(Op::Len) =>
        {
            let [xs] = len.args.as_slice() else {
                return None;
            };
            arg(n, "u32")?;
            format!(
                ".more {} {} {name}",
                arg(xs, "Vec<Address>")?,
                n.op.parse::<u32>().ok()?
            )
        }
        ("let" | "discard", Kind::Builtin(Op::Fold), [xs, seed, cb])
            if cb.kind() == Kind::LocalCall && cb.args.is_empty() =>
        {
            let init = if unit(seed) {
                "none".into()
            } else {
                format!("(some {})", arg(seed, "Unit")?)
            };
            let out = if s.op == "discard" {
                "none".into()
            } else {
                format!("(some {name})")
            };
            format!(
                ".walk {} {init} {} {out}",
                arg(xs, "Vec<Address>")?,
                quoted(&cb.op)
            )
        }
        _ => return None,
    })
}

pub(super) fn program(ir: &Typed) -> Option<String> {
    let c = &ir.contract;
    let (cell, st) = c.storage.first_key_value()?;
    if c.storage.len() != 1 || st.indices != ["Address"] || st.ty != "Unit" || !c.events.is_empty()
    {
        return None;
    }
    let mut entries = vec![];
    let mut callbacks = vec![];
    for f in &c.functions {
        if f.imported {
            return None;
        }
        let name = quoted(&f.name);
        if f.public {
            if f.output != "void" || f.view {
                return None;
            }
            let args = match f.params.as_slice() {
                [(xs, t)] if t == "Vec<Address>" => format!(".vector {}", quoted(xs)),
                [(p, t), (u, b), (ctx, v)] if t == "Bytes32" && b == "Unit" && v == "Vec<Val>" => {
                    format!(".auth {} {} {}", quoted(p), quoted(u), quoted(ctx))
                }
                _ => return None,
            };
            let body = f
                .body
                .iter()
                .map(statement)
                .collect::<Option<Vec<_>>>()?
                .join(",");
            entries.push(format!("⟨{name},{args},[{body}]⟩"));
        } else {
            let [(acc, a), (item, b), (index, i)] = f.params.as_slice() else {
                return None;
            };
            let [action, ret] = f.body.as_slice() else {
                return None;
            };
            let [result] = ret.args.as_slice() else {
                return None;
            };
            if a != "Unit"
                || b != "Address"
                || i != "u32"
                || f.output != "Unit"
                || ret.op != "return"
                || !unit(result)
            {
                return None;
            }
            callbacks.push(format!(
                "⟨{name},{},{},{},{},{}⟩",
                f.view,
                quoted(acc),
                quoted(item),
                quoted(index),
                effect(action)?
            ));
        }
    }
    let errors = c
        .errors
        .iter()
        .map(|(k, n)| format!("({},{n})", quoted(k)))
        .collect::<Vec<_>>()
        .join(",");
    Some(format!(
        "(⟨{},{},{},[{errors}],[{}],[{}]⟩ : CheckedAddressFold.Program)",
        quoted(cell),
        st.class,
        quoted(&st.key),
        callbacks.join(","),
        entries.join(",")
    ))
}
