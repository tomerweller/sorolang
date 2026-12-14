use super::{Contract, Kind};
use crate::ir::Op;

pub(super) fn witness(c: &Contract, wasm: &[u8]) -> Option<String> {
    let [verify, single, callback, batch] = c.functions.as_slice() else {
        return None;
    };
    if !verify.public
        || !single.public
        || callback.public
        || !batch.public
        || !c.docs.is_empty()
        || !c.storage.is_empty()
        || !c.events.is_empty()
        || !c.errors.is_empty()
        || !c.modules.is_empty()
        || !crate::syntax::valid_symbol(&c.name)
        || c.functions
            .iter()
            .any(|f| f.imported || !crate::syntax::valid_symbol(&f.name))
    {
        return None;
    }
    let [(p, pt), (k, kt), (s, st)] = verify.params.as_slice() else {
        return None;
    };
    let [(key, t)] = single.params.as_slice() else {
        return None;
    };
    let [(keys, ts)] = batch.params.as_slice() else {
        return None;
    };
    let [(acc, _), (item, _), _] = callback.params.as_slice() else {
        return None;
    };
    let [request, result] = verify.body.as_slice() else {
        return None;
    };
    let [call] = request.args.as_slice() else {
        return None;
    };
    let [a, b, d] = call.args.as_slice() else {
        return None;
    };
    let [flag] = result.args.as_slice() else {
        return None;
    };
    if pt != "Bytes"
        || kt != "Bytes32"
        || st != "Bytes64"
        || t != "Bytes32"
        || ts != "Vec<Bytes32>"
        || request.op != "do"
        || call.kind() != Kind::Builtin(Op::VerifyEd25519)
        || a.op != *k
        || b.op != *p
        || d.op != *s
        || result.op != "return"
        || flag.op != "true"
    {
        return None;
    }
    fn value(f: &super::Func) -> Option<&super::Expr> {
        let [stmt] = f.body.as_slice() else {
            return None;
        };
        let [e] = stmt.args.as_slice() else {
            return None;
        };
        (stmt.op == "return").then_some(e)
    }
    let bytes = value(single)?;
    let push = value(callback)?;
    let fold = value(batch)?;
    let [arg] = bytes.args.as_slice() else {
        return None;
    };
    let [out, convert] = push.args.as_slice() else {
        return None;
    };
    let [elem] = convert.args.as_slice() else {
        return None;
    };
    let [input, init, step] = fold.args.as_slice() else {
        return None;
    };
    if bytes.kind() != Kind::Builtin(Op::Bytes)
        || arg.op != *key
        || push.kind() != Kind::Builtin(Op::Push)
        || out.op != *acc
        || convert.kind() != Kind::LocalCall
        || convert.op.get(1..)? != single.name
        || elem.op != *item
        || fold.kind() != Kind::Builtin(Op::Fold)
        || input.op != *keys
        || init.kind() != Kind::Builtin(Op::EmptyVec)
        || step.op != callback.name
    {
        return None;
    }
    let names = [&verify.name, &single.name, &batch.name, p, k, s, key, keys]
        .map(|n| format!("{:?}", n.as_bytes()))
        .join(",");
    Some(
        include_str!("../../../../lean/KeyFoldCertificate.lean.in")
            .replace("@NAMES@", &names)
            .replace("@CONTRACT@", &c.name)
            .replace("@VERIFY@", &verify.name)
            .replace("@SINGLE@", &single.name)
            .replace("@BATCH@", &batch.name)
            .replace("@CALLBACK@", &callback.name)
            .replace("@BYTES@", &format!("{wasm:?}")),
    )
}
