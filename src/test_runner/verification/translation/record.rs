use super::{Contract, Kind};
use crate::syntax::valid_symbol;

// An indexed map whose second field is a two-case, payload-free enum.
pub(super) fn indexed(c: &Contract, wasm: &[u8]) -> Option<String> {
    let [save, get, del] = c.functions.as_slice() else {
        return None;
    };
    let [(id, i), (amount, a)] = save.params.as_slice() else {
        return None;
    };
    let [(key, k)] = get.params.as_slice() else {
        return None;
    };
    let [(remove, r)] = del.params.as_slice() else {
        return None;
    };
    let (cell, st) = c.storage.first_key_value()?;
    let [(field, ty), (status, enumeration)] = c.records.get(&st.ty)?.as_slice() else {
        return None;
    };
    let [active, inactive] = c.enums.get(enumeration)?.as_slice() else {
        return None;
    };
    if c.storage.len() != 1
        || c.errors.len() != 2
        || !c.modules.is_empty()
        || !c.docs.is_empty()
        || !c.events.is_empty()
        || st.indices != ["u32"]
        || [i, a, k, r, ty].iter().any(|t| t.as_str() != "u32")
        || c.functions
            .iter()
            .any(|f| !f.public || f.imported || !valid_symbol(&f.name))
        || [&c.name, cell, &st.ty, enumeration]
            .iter()
            .any(|s| !valid_symbol(s))
        || c.errors.keys().any(|s| !valid_symbol(s))
    {
        return None;
    }
    let [guard, write, extend, emit] = save.body.as_slice() else {
        return None;
    };
    let [bind, out] = get.body.as_slice() else {
        return None;
    };
    let [delete] = del.body.as_slice() else {
        return None;
    };
    let [cmp] = guard.args.as_slice() else {
        return None;
    };
    let [_, minimum] = cmp.args.as_slice() else {
        return None;
    };
    let [_, threshold, renewal] = extend.args.as_slice() else {
        return None;
    };
    let [topic, _, _] = emit.args.as_slice() else {
        return None;
    };
    let [read] = bind.args.as_slice() else {
        return None;
    };
    let topic = topic.op.strip_prefix('\'')?.strip_suffix('\'')?;
    if guard.op != "check"
        || cmp.op != ">"
        || write.op != "write"
        || extend.op != "extend"
        || emit.op != "emit"
        || bind.op != "let"
        || read.kind() != Kind::Require
        || out.op != "return"
        || delete.op != "delete"
        || [&st.key, field, status, active, inactive, topic]
            .iter()
            .any(|s| s.is_empty() || s.len() > 9 || !valid_symbol(s))
    {
        return None;
    }
    let nums = [minimum, threshold, renewal].map(|e| e.op.parse::<u32>().ok());
    let [Some(lo), Some(t), Some(r)] = nums else {
        return None;
    };
    let plan = format!(
        "{},{lo},{t},{r},{},{},0",
        st.class,
        c.errors.get(&guard.name)?,
        c.errors.get(&read.op)?
    );
    let functions = [&save.name, &get.name, &del.name]
        .map(|n| format!("{:?}", n.as_bytes()))
        .join(",");
    let params = [id, amount, key, remove]
        .map(|n| format!("{:?}", n.as_bytes()))
        .join(",");
    let errors = c
        .errors
        .iter()
        .map(|(k, n)| format!("({:?},{n})", k.as_bytes()))
        .collect::<Vec<_>>()
        .join(",");
    Some(
        include_str!("../../../../lean/EnumRecordCertificate.lean.in")
            .replace("@CONTRACT@", &c.name)
            .replace("@RECORD@", &st.ty)
            .replace("@ENUM@", enumeration)
            .replace("@KEY@", &st.key)
            .replace("@CELL@", cell)
            .replace("@FIELD@", field)
            .replace("@STATUS@", status)
            .replace("@ACTIVE@", active)
            .replace("@INACTIVE@", inactive)
            .replace("@TOPIC@", topic)
            .replace("@FUNCTIONS@", &functions)
            .replace("@PARAMS@", &params)
            .replace("@ERRORS@", &errors)
            .replace("@PLAN@", &plan)
            .replace("@EMPTY@", &guard.name)
            .replace("@MISSING@", &read.op)
            .replace("@SAVE@", &save.name)
            .replace("@GET@", &get.name)
            .replace("@DEL@", &del.name)
            .replace("@BYTES@", &format!("{wasm:?}")),
    )
}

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
