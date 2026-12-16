use super::{Contract, Kind};
use crate::{ir::Op, syntax::valid_symbol};

pub(super) fn signers(c: &Contract, wasm: &[u8]) -> Option<String> {
    let [ctor, register, auth] = c.functions.as_slice() else {
        return None;
    };
    let [(signers, t)] = ctor.params.as_slice() else {
        return None;
    };
    let [(payload, p), (sig, record), (ctx, v)] = auth.params.as_slice() else {
        return None;
    };
    let [(key, k), (signature, s)] = c.records.get(record)?.as_slice() else {
        return None;
    };
    let (cell, st) = c.storage.first_key_value()?;
    let (error, code) = c.errors.first_key_value()?;
    if ctor.name != "__constructor"
        || auth.name != "__check_auth"
        || !ctor.public
        || !auth.public
        || register.public
        || c.functions.iter().any(|f| f.imported)
        || !c.modules.is_empty()
        || !c.docs.is_empty()
        || !c.events.is_empty()
        || c.records.len() != 1
        || c.errors.len() != 1
        || c.storage.len() != 1
        || st.ty != "Unit"
        || st.indices != ["Bytes32"]
        || t != "Vec<Bytes32>"
        || p != "Bytes32"
        || v != "Vec<Val>"
        || k != "Bytes32"
        || s != "Bytes64"
        || st.key.is_empty()
        || st.key.len() > 9
        || signature.len() > 9
        || key.len() <= 9
        || [&c.name, cell, &st.key, record, key, signature, error]
            .iter()
            .any(|n| !valid_symbol(n))
    {
        return None;
    }
    let [init] = ctor.body.as_slice() else {
        return None;
    };
    let [write, _] = register.body.as_slice() else {
        return None;
    };
    let [check, verify] = auth.body.as_slice() else {
        return None;
    };
    let fold = init.args.first()?;
    if fold.kind() != Kind::Builtin(Op::Fold)
        || fold.args.last()?.op != register.name
        || write.op != "write"
        || write.name != *cell
        || check.op != "check"
        || check.name != *error
        || verify.args.first()?.kind() != Kind::Builtin(Op::VerifyEd25519)
    {
        return None;
    }
    let params = [signers, payload, sig, ctx]
        .map(|p| format!("{:?}", p.as_bytes()))
        .join(",");
    Some(
        include_str!("../../../../lean/SignerCertificate.lean.in")
            .replace("@CONTRACT@", &c.name)
            .replace("@PARAMS@", &params)
            .replace("@KEY@", &st.key)
            .replace("@CELL@", cell)
            .replace("@CLASS@", &st.class.to_string())
            .replace("@TYPE@", record)
            .replace("@RECORD@", &format!("{:?}", record.as_bytes()))
            .replace("@PUBLIC@", key)
            .replace("@SIG@", signature)
            .replace("@ERROR@", &format!("{:?}", error.as_bytes()))
            .replace("@ERR@", error)
            .replace("@CODE@", &code.to_string())
            .replace("@BYTES@", &format!("{wasm:?}")),
    )
}

// Recover schema and error bindings from the checked declarations.
// The model equality checks the bodies of all three callbacks as well
// as the two entries, independently of this shape filter.
pub(super) fn witness(c: &Contract, wasm: &[u8]) -> Option<String> {
    let [ctor, register, verify, delegate, auth] = c.functions.as_slice() else {
        return None;
    };
    let [(signers, t)] = ctor.params.as_slice() else {
        return None;
    };
    let [(payload, p), (sigs, s), (ctx, v)] = auth.params.as_slice() else {
        return None;
    };
    let (cell, st) = c.storage.first_key_value()?;
    if ctor.name != "__constructor"
        || auth.name != "__check_auth"
        || !ctor.public
        || !auth.public
        || t != "Vec<Address>"
        || p != "Bytes32"
        || s != "Unit"
        || v != "Vec<Val>"
        || c.storage.len() != 1
        || st.indices != ["Address"]
        || st.ty != "Unit"
        || st.key.is_empty()
        || st.key.len() > 9
        || c.errors.len() != 2
        || !c.docs.is_empty()
        || !c.events.is_empty()
        || !c.modules.is_empty()
        || [&c.name, cell, &st.key].iter().any(|n| !valid_symbol(n))
        || [register, verify, delegate]
            .iter()
            .any(|f| f.public || f.params.len() != 3)
        || c.functions.iter().any(|f| f.imported)
    {
        return None;
    }
    let [init] = ctor.body.as_slice() else {
        return None;
    };
    let [write, _] = register.body.as_slice() else {
        return None;
    };
    let [present, _] = verify.body.as_slice() else {
        return None;
    };
    let [grant, _] = delegate.body.as_slice() else {
        return None;
    };
    let [fetch, nonempty, first, second] = auth.body.as_slice() else {
        return None;
    };
    if write.op != "write"
        || write.name != *cell
        || present.op != "check"
        || nonempty.op != "check"
        || grant.args.first()?.kind() != Kind::Builtin(Op::DelegateAuth)
        || fetch.args.first()?.kind() != Kind::Builtin(Op::DelegatedSigners)
        || present.name == nonempty.name
        || c.errors.keys().any(|k| !valid_symbol(k))
    {
        return None;
    }
    for (stmt, f) in [(init, register), (first, verify), (second, delegate)] {
        let fold = stmt.args.first()?;
        if fold.kind() != Kind::Builtin(Op::Fold) || fold.args.last()?.op != f.name {
            return None;
        }
    }
    let params = [signers, payload, sigs, ctx]
        .map(|p| format!("{:?}", p.as_bytes()))
        .join(",");
    let errors = c
        .errors
        .iter()
        .map(|(k, n)| format!("({:?},{n})", k.as_bytes()))
        .collect::<Vec<_>>()
        .join(",");
    Some(
        include_str!("../../../../lean/DelegateCertificate.lean.in")
            .replace("@CONTRACT@", &c.name)
            .replace("@PARAMS@", &params)
            .replace("@ERRORS@", &errors)
            .replace("@KEY@", &st.key)
            .replace("@CELL@", cell)
            .replace("@CLASS@", &st.class.to_string())
            .replace("@ABSENT@", &present.name)
            .replace("@EMPTY@", &nonempty.name)
            .replace("@ABSENT_ID@", &c.errors.get(&present.name)?.to_string())
            .replace("@EMPTY_ID@", &c.errors.get(&nonempty.name)?.to_string())
            .replace("@BYTES@", &format!("{wasm:?}")),
    )
}
