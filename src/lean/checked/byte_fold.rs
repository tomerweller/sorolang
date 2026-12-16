use super::{Expr, Kind, Typed, byte_expr, byte_stmt, byte_type, quoted};
use crate::ir::Op;

fn variable(e: &Expr, ty: &str) -> Option<String> {
    (e.kind() == Kind::Value && e.args.is_empty() && e.ty().as_str() == ty).then(|| quoted(&e.op))
}

pub(super) fn program(ir: &Typed) -> Option<String> {
    let c = &ir.contract;
    if !c.storage.is_empty() {
        return membership(ir);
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

fn reference(e: &Expr) -> Option<String> {
    match (e.kind(), e.args.as_slice()) {
        (Kind::Value, []) => Some(format!("(.arg {})", quoted(&e.op))),
        (Kind::Field, [base]) => Some(format!(
            "(.field {} {})",
            variable(base, base.ty().as_str())?,
            quoted(e.op.strip_prefix('.')?)
        )),
        _ => None,
    }
}

// Unit folds over fixed byte keys with indexed membership and a record argument.
fn membership(ir: &Typed) -> Option<String> {
    let c = &ir.contract;
    let [init, step, auth] = c.functions.as_slice() else {
        return None;
    };
    let [(input, t)] = init.params.as_slice() else {
        return None;
    };
    let [(acc, a), (item, b), (idx, i)] = step.params.as_slice() else {
        return None;
    };
    let [(payload, p), (sig, r), (ctx, v)] = auth.params.as_slice() else {
        return None;
    };
    let [(key, k), (raw, s)] = c.records.get(r)?.as_slice() else {
        return None;
    };
    let (cell, st) = c.storage.first_key_value()?;
    let (err, code) = c.errors.first_key_value()?;
    if c.storage.len() != 1
        || c.records.len() != 1
        || c.errors.len() != 1
        || !c.events.is_empty()
        || !init.public
        || step.public
        || !auth.public
        || c.functions.iter().any(|f| f.view || f.imported)
        || init.output != "void"
        || step.output != "Unit"
        || auth.output != "void"
        || t != "Vec<Bytes32>"
        || a != "Unit"
        || b != "Bytes32"
        || i != "u32"
        || p != "Bytes32"
        || v != "Vec<Val>"
        || k != "Bytes32"
        || s != "Bytes64"
        || st.indices != ["Bytes32"]
        || st.ty != "Unit"
    {
        return None;
    }
    let [discard] = init.body.as_slice() else {
        return None;
    };
    let [write, ret] = step.body.as_slice() else {
        return None;
    };
    let [check, verify] = auth.body.as_slice() else {
        return None;
    };
    let [fold] = discard.args.as_slice() else {
        return None;
    };
    let [xs, seed, callback] = fold.args.as_slice() else {
        return None;
    };
    let [index, value] = write.args.as_slice() else {
        return None;
    };
    let [result] = ret.args.as_slice() else {
        return None;
    };
    let [present] = check.args.as_slice() else {
        return None;
    };
    let [read] = present.args.as_slice() else {
        return None;
    };
    let [lookup] = read.args.as_slice() else {
        return None;
    };
    let [call] = verify.args.as_slice() else {
        return None;
    };
    let [pk, msg, signature] = call.args.as_slice() else {
        return None;
    };
    if discard.op != "discard"
        || fold.kind() != Kind::Builtin(Op::Fold)
        || callback.kind() != Kind::LocalCall
        || !callback.args.is_empty()
        || [seed, value, result]
            .iter()
            .any(|x| x.kind() != Kind::Builtin(Op::Unit) || !x.args.is_empty())
        || write.op != "write"
        || ret.op != "return"
        || check.op != "check"
        || verify.op != "do"
        || present.kind() != Kind::Builtin(Op::Present)
        || read.kind() != Kind::Read
        || call.kind() != Kind::Builtin(Op::VerifyEd25519)
    {
        return None;
    }
    let names = [
        cell,
        &st.key,
        r,
        key,
        raw,
        err,
        &init.name,
        input,
        &callback.op,
        &step.name,
        acc,
        item,
        idx,
        &write.name,
        &auth.name,
        payload,
        sig,
        ctx,
        &check.name,
    ]
    .map(|n| quoted(n));
    Some(format!(
        "(⟨⟨{}⟩,{},{},{},{},{},{},{},{},{}⟩ : CheckedMembership.Program)",
        names.join(","),
        st.class,
        code,
        variable(xs, t)?,
        reference(index)?,
        quoted(read.op.strip_prefix('#')?),
        reference(lookup)?,
        reference(pk)?,
        reference(msg)?,
        reference(signature)?
    ))
}
