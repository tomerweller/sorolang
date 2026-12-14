use super::{Contract, Kind};
use crate::ir::Op;

fn authorized_call(c: &Contract, f: &super::Func, wasm: &[u8]) -> Option<String> {
    let [(first, a), (second, b)] = f.params.as_slice() else {
        return None;
    };
    let (invoke, prefix) = f.body.split_last()?;
    let [call] = invoke.args.as_slice() else {
        return None;
    };
    if a != "Address"
        || b != "Address"
        || f.output != "void"
        || invoke.op != "do"
        || call.kind() != Kind::Call
        || c.interfaces.get(&call.op)?.output != "void"
    {
        return None;
    }
    let (interface, method) = call.op.split_once('.')?;
    if method.len() <= 9
        || !crate::syntax::valid_symbol(interface)
        || !crate::syntax::valid_symbol(method)
    {
        return None;
    }
    let index = |e: &super::Expr| match e.op.as_str() {
        s if s == first => Some("0"),
        s if s == second => Some("1"),
        _ => None,
    };
    let template = match (prefix, call.args.as_slice()) {
        ([auth], [target, arg]) if auth.op == "auth" && auth.name != "scoped" => {
            let [who] = auth.args.as_slice() else {
                return None;
            };
            include_str!("../../../../lean/MemoryCallCertificate.lean.in")
                .replace("@AUTH@", index(who)?)
                .replace("@TARGET@", index(target)?)
                .replace("@ARG@", index(arg)?)
        }
        ([bind, grant], [target, principal, child]) if bind.op == "let" && grant.op == "do" => {
            let [ctx] = bind.args.as_slice() else {
                return None;
            };
            let [dest, name, args] = ctx.args.as_slice() else {
                return None;
            };
            let [who] = args.args.as_slice() else {
                return None;
            };
            let [auth] = grant.args.as_slice() else {
                return None;
            };
            let [outer] = auth.args.as_slice() else {
                return None;
            };
            let [entry] = outer.args.as_slice() else {
                return None;
            };
            let [tag, sub] = entry.args.as_slice() else {
                return None;
            };
            let [local, children] = sub.args.as_slice() else {
                return None;
            };
            let nested = name.op.strip_prefix('\'')?.strip_suffix('\'')?;
            if ctx.kind() != Kind::Construct
                || dest.op != child.op
                || !crate::syntax::valid_symbol(nested)
                || who.kind() != Kind::Builtin(Op::SelfAddress)
                || principal.kind() != Kind::Builtin(Op::SelfAddress)
                || auth.kind() != Kind::Builtin(Op::AuthorizeCalls)
                || tag.op != "'Contract'"
                || sub.kind() != Kind::Construct
                || local.op != bind.name
                || !children.args.is_empty()
                || [args, outer, entry, children]
                    .iter()
                    .any(|e| e.kind() != Kind::Builtin(Op::Values))
            {
                return None;
            }
            include_str!("../../../../lean/AuthorizationCertificate.lean.in")
                .replace("@TO@", index(target)?)
                .replace("@CHILD@", index(child)?)
                .replace("@NESTED@", nested)
        }
        _ => return None,
    };
    Some(
        template
            .replace("@CONTRACT@", &c.name)
            .replace("@FUNCTION@", &f.name)
            .replace("@EXPORT@", &format!("{:?}", f.name.as_bytes()))
            .replace("@FIRST@", &format!("{:?}", first.as_bytes()))
            .replace("@SECOND@", &format!("{:?}", second.as_bytes()))
            .replace("@METHOD@", method)
            .replace("@INTERFACE@", interface)
            .replace("@HOOK@", &call.op.replace('_', "ₘ").replace('.', "_"))
            .replace("@BYTES@", &format!("{wasm:?}")),
    )
}

pub(super) fn witness(c: &Contract, wasm: &[u8]) -> Option<String> {
    let [f] = c.functions.as_slice() else {
        return None;
    };
    if !f.public || f.imported || !crate::syntax::valid_symbol(&f.name) {
        return None;
    }
    if f.params.len() == 2 {
        return authorized_call(c, f, wasm);
    }
    let [(param, ty)] = f.params.as_slice() else {
        return None;
    };
    let [s] = f.body.as_slice() else { return None };
    let [call] = s.args.as_slice() else {
        return None;
    };
    let [literal, arg] = call.args.as_slice() else {
        return None;
    };
    if !arg
        .info
        .as_ref()
        .is_some_and(|info| info.kind == Kind::Value)
        || arg.op != *param
    {
        return None;
    }
    let text = literal.op.strip_prefix('"')?.strip_suffix('"')?;
    let template = include_str!("../../../../lean/MemoryCertificate.lean.in");
    let bridge = match (call.kind(), ty.as_str(), f.output.as_str(), s.op.as_str()) {
        (Kind::Builtin(Op::Vec), "String", "Vec<String>", "return") => template
            .replace("@PARAM_TYPE@", "[0,0,0,16]")
            .replace("@RESULT_TYPE@", "[0,0,3,234,0,0,0,16]")
            .replace("@LOGGING@", "false")
            .replace("@TYPE@", "Soro.Bytes")
            .replace("@RESULT@", "(List Soro.Bytes)")
            .replace("@SCOPE@", ".bytes \"String\" x")
            .replace("@ARG@", ".text x")
            .replace("@EXPECTED@", ".strings [literal,x],[]")
            .replace("@VALUE@", ".strings xs")
            .replace("@LOGS@", "[]")
            .replace("@RETURN@", "pure xs"),
        (Kind::Builtin(Op::Log), "Symbol", "void", "do" | "discard") => template
            .replace("@PARAM_TYPE@", "[0,0,0,17]")
            .replace("@RESULT_TYPE@", "[]")
            .replace("@LOGGING@", "true")
            .replace("@TYPE@", "String")
            .replace("@RESULT@", "Unit")
            .replace("@SCOPE@", ".text \"Symbol\" x")
            .replace("@ARG@", ".symbol x")
            .replace("@EXPECTED@", ".word 2,[(literal,x)]")
            .replace("@VALUE@", ".word 2")
            .replace("@LOGS@", "[(msg,v)]")
            .replace(
                "@RETURN@",
                "recordObs (.host \"log\" [.bytes \"String\" msg,.text \"Symbol\" v])",
            ),
        _ => return None,
    };
    Some(
        bridge
            .replace("@CONTRACT@", &c.name)
            .replace("@FUNCTION@", &f.name)
            .replace("@PARAM@", &format!("{:?}", param.as_bytes()))
            .replace("@EXPORT@", &format!("{:?}", f.name.as_bytes()))
            .replace("@LITERAL@", &format!("{:?}", text.as_bytes()))
            .replace("@BYTES@", &format!("{wasm:?}"))
            .replace("@TEXT@", &crate::lean::quoted(text).replace('@', "\\x40")),
    )
}
