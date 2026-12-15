use super::{Expr, Kind, Typed, byte_expr, byte_stmt, byte_type, quoted};
use crate::ir::Op;

fn variable(e: &Expr, ty: &str) -> Option<String> {
    (e.kind() == Kind::Value && e.args.is_empty() && e.ty().as_str() == ty).then(|| quoted(&e.op))
}

pub(super) fn program(ir: &Typed) -> Option<String> {
    let c = &ir.contract;
    if !c.storage.is_empty() {
        return None;
    }
    let mut entries = vec![];
    for f in &c.functions {
        let (ret, effects) = f.body.split_last()?;
        let [x] = ret.args.as_slice() else {
            return None;
        };
        if f.imported || !f.view || ret.op != "return" {
            return None;
        }
        let name = quoted(&f.name);
        let entry = match (
            f.output.as_str(),
            f.public,
            f.params.as_slice(),
            x.kind(),
            x.args.as_slice(),
        ) {
            ("bool", true, params, Kind::Value, [])
                if matches!(x.op.as_str(), "true" | "false") =>
            {
                let args = params
                    .iter()
                    .map(|(n, t)| Some(format!("({}, {})", quoted(n), byte_type(t)?)))
                    .collect::<Option<Vec<_>>>()?
                    .join(",");
                let body = effects
                    .iter()
                    .map(|s| byte_stmt(ir, s))
                    .collect::<Option<Vec<_>>>()?
                    .join(",");
                format!(".predicate ⟨{name},true,[{args}],[{body}]⟩ {}", x.op)
            }
            _ if !effects.is_empty() => return None,
            ("Bytes", true, [(arg, ty)], _, _) => {
                format!(
                    ".convert {name} {} ({}) {}",
                    quoted(arg),
                    byte_type(ty)?,
                    byte_expr(x)?
                )
            }
            (
                "Vec<Bytes>",
                false,
                [(acc, a), (item, b), (index, i)],
                Kind::Builtin(Op::Push),
                [out, call],
            ) if a == "Vec<Bytes>"
                && b == "Bytes32"
                && i == "u32"
                && call.kind() == Kind::LocalCall =>
            {
                let [key] = call.args.as_slice() else {
                    return None;
                };
                format!(
                    ".push {name} {} {} {} {} {} {}",
                    quoted(acc),
                    quoted(item),
                    quoted(index),
                    variable(out, a)?,
                    quoted(call.op.strip_prefix('@')?),
                    byte_expr(key)?
                )
            }
            ("Vec<Bytes>", true, [(arg, ty)], Kind::Builtin(Op::Fold), [input, init, step])
                if ty == "Vec<Bytes32>"
                    && init.kind() == Kind::Builtin(Op::EmptyVec)
                    && init.args.is_empty()
                    && step.args.is_empty() =>
            {
                format!(
                    ".foldEmpty {name} {} {} {}",
                    quoted(arg),
                    variable(input, ty)?,
                    quoted(&step.op)
                )
            }
            _ => return None,
        };
        entries.push(entry);
    }
    Some(format!(
        "([{}] : CheckedByteFold.Program)",
        entries.join(",")
    ))
}
