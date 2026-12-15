use super::{Contract, Kind};
use crate::syntax::valid_symbol;

pub(super) fn witness(c: &Contract, wasm: &[u8]) -> Option<String> {
    let [entry, settle] = c.functions.as_slice() else {
        return None;
    };
    if !entry.public
        || settle.public
        || entry.imported
        || settle.imported
        || !c.storage.is_empty()
        || !c.events.is_empty()
        || !c.docs.is_empty()
        || c.errors.len() != 2
        || c.errors.keys().any(|k| !valid_symbol(k))
        || [&c.name, &entry.name, &settle.name]
            .iter()
            .any(|n| !valid_symbol(n))
        || !entry.params.iter().map(|p| p.1.as_str()).eq([
            "Address", "Address", "Address", "Address", "i128", "i128", "i128", "i128",
        ])
        || !settle
            .params
            .iter()
            .map(|p| p.1.as_str())
            .eq(["Address", "Address", "Address", "i128", "i128"])
        || entry.output != "void"
        || settle.output != "void"
    {
        return None;
    }
    let [b, a, left, right, first, second] = entry.body.as_slice() else {
        return None;
    };
    if b.op != "check"
        || a.op != "check"
        || b.name == a.name
        || [left, right]
            .iter()
            .any(|s| s.op != "auth" || s.name != "scoped")
        || [first, second].iter().any(|s| {
            !s.args.first().is_some_and(|e| {
                e.kind() == Kind::LocalCall && e.op.get(1..) == Some(settle.name.as_str())
            })
        })
        || settle.body.len() != 3
    {
        return None;
    }
    let call = settle.body[0].args.first()?;
    let (interface, method) = call.op.split_once('.')?;
    if !valid_symbol(interface)
        || !valid_symbol(method)
        || method.len() > 9
        || c.interfaces.get(&call.op)?.output != "void"
        || settle.body.iter().any(|s| {
            !s.args
                .first()
                .is_some_and(|e| e.kind() == Kind::Call && e.op == call.op)
        })
    {
        return None;
    }
    let params = entry
        .params
        .iter()
        .map(|p| format!("{:?}", p.0.as_bytes()))
        .collect::<Vec<_>>()
        .join(",");
    let errors = c
        .errors
        .iter()
        .map(|(k, n)| format!("({:?},{n})", k.as_bytes()))
        .collect::<Vec<_>>()
        .join(",");
    Some(
        include_str!("../../../../lean/SettlementCertificate.lean.in")
            .replace("@CONTRACT@", &c.name)
            .replace("@NAME@", &format!("{:?}", entry.name.as_bytes()))
            .replace("@ENTRY@", &entry.name)
            .replace("@SETTLE@", &settle.name)
            .replace("@PARAMS@", &params)
            .replace("@ERRORS@", &errors)
            .replace("@A@", &c.errors.get(&a.name)?.to_string())
            .replace("@B@", &c.errors.get(&b.name)?.to_string())
            .replace("@LOW_A@", &a.name)
            .replace("@LOW_B@", &b.name)
            .replace("@INTERFACE@", interface)
            .replace("@METHOD@", method)
            .replace("@HOOK@", &call.op.replace('_', "ₘ").replace('.', "_"))
            .replace("@BYTES@", &format!("{wasm:?}")),
    )
}
