use super::{Contract, Kind};
use crate::syntax::valid_symbol;

// A public record getter and a checked update through a local getter call.
pub(super) fn witness(c: &Contract, wasm: &[u8]) -> Option<String> {
    let [get, set] = c.functions.as_slice() else {
        return None;
    };
    if !get.public
        || !set.public
        || get.imported
        || set.imported
        || !get.params.is_empty()
        || set.output != "u32"
        || c.storage.len() != 1
        || c.records.len() != 1
        || !c.docs.is_empty()
        || !c.errors.is_empty()
        || !c.events.is_empty()
        || !c.modules.is_empty()
    {
        return None;
    }
    let [(param, ty)] = set.params.as_slice() else {
        return None;
    };
    let (cell, st) = c.storage.first_key_value()?;
    let [(first, a), (second, b)] = c.records.get(&st.ty)?.as_slice() else {
        return None;
    };
    if ty != "u32"
        || get.output != st.ty
        || !st.indices.is_empty()
        || a != "u32"
        || b != "u32"
        || [first, second, &st.key]
            .iter()
            .any(|s| s.is_empty() || s.len() > 9)
        || [
            &c.name, &get.name, &set.name, &st.ty, cell, first, second, &st.key,
        ]
        .iter()
        .any(|s| !valid_symbol(s))
    {
        return None;
    }
    let [ret] = get.body.as_slice() else {
        return None;
    };
    let [read] = ret.args.as_slice() else {
        return None;
    };
    let [source, fallback] = read.args.as_slice() else {
        return None;
    };
    let [x, y] = fallback.args.as_slice() else {
        return None;
    };
    if ret.op != "return"
        || read.kind() != Kind::Default
        || source.op.trim_start_matches('#') != cell
        || fallback.kind() != Kind::Construct
    {
        return None;
    }
    let [bind, write, out] = set.body.as_slice() else {
        return None;
    };
    let [sum] = bind.args.as_slice() else {
        return None;
    };
    let [field, amount] = sum.args.as_slice() else {
        return None;
    };
    let [call] = field.args.as_slice() else {
        return None;
    };
    let [pair] = write.args.as_slice() else {
        return None;
    };
    let [next, last] = pair.args.as_slice() else {
        return None;
    };
    let [result] = out.args.as_slice() else {
        return None;
    };
    if bind.op != "let"
        || sum.kind() != Kind::Checked
        || sum.op != "+"
        || field.kind() != Kind::Field
        || field.op.get(1..)? != first
        || call.kind() != Kind::LocalCall
        || call.op.get(1..)? != get.name
        || amount.op != *param
        || write.op != "write"
        || write.name != *cell
        || pair.kind() != Kind::Construct
        || next.op != bind.name
        || last.op != *param
        || out.op != "return"
        || result.op != bind.name
    {
        return None;
    }
    Some(
        include_str!("../../../../lean/RecordCertificate.lean.in")
            .replace("@CONTRACT@", &c.name)
            .replace("@NAME@", &format!("{:?}", st.ty.as_bytes()))
            .replace("@TYPE@", &st.ty)
            .replace("@FIRST@", first)
            .replace("@SECOND@", second)
            .replace("@KEY@", &st.key)
            .replace("@CELL@", cell)
            .replace("@CLASS@", &st.class.to_string())
            .replace("@GETTER@", &get.name)
            .replace("@SETTER@", &set.name)
            .replace("@GET@", &format!("{:?}", get.name.as_bytes()))
            .replace("@SET@", &format!("{:?}", set.name.as_bytes()))
            .replace("@PARAM@", &format!("{:?}", param.as_bytes()))
            .replace("@A@", &x.op.parse::<u32>().ok()?.to_string())
            .replace("@B@", &y.op.parse::<u32>().ok()?.to_string())
            .replace("@BYTES@", &format!("{wasm:?}")),
    )
}
