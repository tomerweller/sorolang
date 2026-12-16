//! Data-only projection of typed source nodes. No target witness or model
//! generator is consulted. The reviewed Lean tables fix the expected data.
use super::{Expr, Kind, Stmt, Typed, quoted};
mod transfer;

fn read_slot(e: &Expr) -> Option<String> {
    (e.kind() == Kind::Read && e.args.is_empty()).then(|| quoted(e.op.trim_start_matches('#')))
}

fn expr(e: &Expr) -> Option<String> {
    if e.ty().as_str() == "i32" && e.kind() == Kind::Value && e.args.is_empty() {
        let n = e.op.strip_suffix("i32")?.parse::<i32>().ok()?;
        return Some(format!("(.signedLit ({n}))"));
    }
    if !matches!(e.ty().as_str(), "u32" | "bool") {
        return None;
    }
    Some(match (e.kind(), e.op.as_str(), e.args.as_slice()) {
        (Kind::Value, op @ ("true" | "false"), []) => format!("(.flag {op})"),
        (Kind::Value, op, []) => match op.parse::<u32>() {
            Ok(n) => format!("(.lit {n})"),
            Err(_) => format!("(.localVar {})", quoted(op)),
        },
        (Kind::Default, "@read_or", [slot, fallback]) => {
            format!("(.readOr {} {})", read_slot(slot)?, expr(fallback)?)
        }
        (Kind::Require, "trap", [slot]) => format!("(.required {})", read_slot(slot)?),
        (Kind::Checked, "+", [a, b]) => format!("(.add {} {})", expr(a)?, expr(b)?),
        (Kind::Checked, "*", [a, b]) => format!("(.mul {} {})", expr(a)?, expr(b)?),
        (Kind::Checked, "-", [a, b]) => format!("(.sub {} {})", expr(a)?, expr(b)?),
        (Kind::Checked, "/", [a, b]) if b.kind() == Kind::Value && b.args.is_empty() => {
            let divisor = b.op.parse::<std::num::NonZeroU32>().ok()?;
            format!("(.divConst {} {divisor})", expr(a)?)
        }
        (Kind::Branch, _, [test, yes, no]) if test.kind() == Kind::Compare && test.op == "==" => {
            let [a, b] = test.args.as_slice() else {
                return None;
            };
            format!(
                "(.ifEq {} {} {} {})",
                expr(a)?,
                expr(b)?,
                expr(yes)?,
                expr(no)?
            )
        }
        (Kind::LocalCall, name, [x]) => {
            format!("(.call {} {})", quoted(name.strip_prefix('@')?), expr(x)?)
        }
        _ => return None,
    })
}

fn stmt(ir: &Typed, s: &Stmt) -> Option<String> {
    Some(match (s.op.as_str(), s.args.as_slice()) {
        ("let", [x]) => format!(".bind {} {}", quoted(&s.name), expr(x)?),
        ("write", [x]) => format!(".write {} {}", quoted(&s.name), expr(x)?),
        ("check", [e]) if e.kind() == Kind::Compare && e.op == "<=" => {
            let [x, y] = e.args.as_slice() else {
                return None;
            };
            let code = ir.contract.errors.get(&s.name)?;
            format!(".checkLe {} {} {code}", expr(x)?, expr(y)?)
        }
        ("extend", [t, r]) if s.name == "instance" => format!(".renew {} {}", expr(t)?, expr(r)?),
        ("extend", [t, r]) => {
            format!(".renewCell {} {} {}", quoted(&s.name), expr(t)?, expr(r)?)
        }
        ("emit", [topics @ .., data]) => {
            let names = topics
                .iter()
                .map(|topic| {
                    if topic.kind() != Kind::Value || topic.ty().as_str() != "Symbol" {
                        return None;
                    }
                    Some(quoted(topic.op.strip_prefix('\'')?.strip_suffix('\'')?))
                })
                .collect::<Option<Vec<_>>>()?
                .join(",");
            format!(".emit [{names}] {}", expr(data)?)
        }
        ("return", [x]) => format!(".ret {}", expr(x)?),
        _ => return None,
    })
}

fn table(ir: &Typed) -> Option<String> {
    let c = &ir.contract;
    // The evaluator uses 0/1 for booleans. Keep boolean signatures and
    // cells distinct from numeric ones even when no literal is present.
    let flags = c.storage.values().any(|cell| cell.ty == "bool")
        || c.functions
            .iter()
            .any(|f| f.output == "bool" || f.params.iter().any(|(_, ty)| ty == "bool"));
    let scalar = if flags { "bool" } else { "u32" };
    let mut cells = vec![];
    for (name, cell) in &c.storage {
        if !(cell.ty == scalar || !flags && cell.ty == "i32")
            || !cell.indices.is_empty()
            || !(0..=2).contains(&cell.class)
        {
            return None;
        }
        cells.push(format!(
            "⟨{},{},{},{}⟩",
            quoted(name),
            cell.class,
            quoted(&cell.key),
            cell.ty == "i32"
        ));
    }
    let mut exports = vec![];
    let mut helpers = vec![];
    for f in &c.functions {
        if f.imported
            || !(f.output == scalar || f.output == "void")
            || f.params.iter().any(|(_, ty)| ty != scalar)
        {
            return None;
        }
        let params = f
            .params
            .iter()
            .map(|(n, _)| quoted(n))
            .collect::<Vec<_>>()
            .join(",");
        let body = f
            .body
            .iter()
            .map(|s| stmt(ir, s))
            .collect::<Option<Vec<_>>>()?
            .join(",");
        let dest = if f.public {
            &mut exports
        } else {
            if f.params.len() != 1
                || f.output != "u32"
                || f.body.len() != 1
                || f.body[0].op != "return"
            {
                return None;
            }
            &mut helpers
        };
        dest.push(format!(
            "⟨{},{},[{params}],{},[{body}]⟩",
            quoted(&f.name),
            f.view,
            f.output == scalar
        ));
    }
    let data = format!(
        "⟨[{}],[{}],[{}]⟩",
        cells.join(","),
        exports.join(","),
        helpers.join(",")
    );
    Some(if flags {
        format!("(CheckedSource.Flags.mk {data})")
    } else {
        data
    })
}

fn byte_type(t: &str) -> Option<String> {
    match t {
        "Vec<Val>" => Some(".values".into()),
        "Address" => Some(".address".into()),
        "Bytes" => Some(".bytes".into()),
        _ => Some(format!(
            ".fixed {}",
            t.strip_prefix("Bytes")?.parse::<u32>().ok()?
        )),
    }
}

fn byte_expr(e: &Expr) -> Option<String> {
    let ty = byte_type(e.ty())?;
    match (e.kind(), e.op.as_str(), e.args.as_slice()) {
        (Kind::Value, name, []) => Some(format!("(.arg {} ({ty}))", quoted(name))),
        (Kind::Builtin(_), "@empty_bytes", []) => Some(".empty".into()),
        (Kind::Builtin(_), "@bytes", [x]) => Some(format!("(.asBytes {})", byte_expr(x)?)),
        (Kind::Require, "trap", [slot]) => Some(format!("(.required {} ({ty}))", read_slot(slot)?)),
        _ => None,
    }
}

fn byte_stmt(ir: &Typed, s: &Stmt) -> Option<String> {
    match (s.op.as_str(), s.name.as_str(), s.args.as_slice()) {
        ("auth", mode, [arg])
            if mode != "scoped" && arg.kind() == Kind::Value && arg.ty().as_str() == "Address" =>
        {
            Some(format!(".auth {}", quoted(&arg.op)))
        }
        ("check", "trap", [neg]) if neg.kind() == Kind::Logic && neg.op == "!" => {
            let [test] = neg.args.as_slice() else {
                return None;
            };
            let [slot] = test.args.as_slice() else {
                return None;
            };
            if !matches!(test.kind(), Kind::Builtin(_)) || test.op != "@present" {
                return None;
            }
            Some(format!(".absent {}", read_slot(slot)?))
        }
        ("write", name, [x]) => Some(format!(".write {} {}", quoted(name), byte_expr(x)?)),
        ("do", _, [e]) if e.kind() == Kind::Call => {
            let [target, arg] = e.args.as_slice() else {
                return None;
            };
            if ir.contract.interfaces.get(&e.op)?.output != "void"
                || [target, arg]
                    .iter()
                    .any(|x| x.kind() != Kind::Value || x.ty().as_str() != "Address")
            {
                return None;
            }
            Some(format!(
                ".callUnit {} {} {}",
                quoted(&e.op),
                quoted(&target.op),
                quoted(&arg.op)
            ))
        }
        ("do", _, [e]) if matches!(e.kind(), Kind::Builtin(_)) && e.op == "@verify_ed25519" => {
            let [key, payload, signature] = e.args.as_slice() else {
                return None;
            };
            Some(format!(
                ".verify {} {} {}",
                byte_expr(key)?,
                byte_expr(payload)?,
                byte_expr(signature)?
            ))
        }
        ("do", _, [e]) if matches!(e.kind(), Kind::Builtin(_)) && e.op == "@verify_ml_dsa_65" => {
            let [key, payload, signature, context] = e.args.as_slice() else {
                return None;
            };
            Some(format!(
                ".verifyMlDsa {} {} {} {}",
                byte_expr(key)?,
                byte_expr(payload)?,
                byte_expr(signature)?,
                byte_expr(context)?
            ))
        }
        _ => None,
    }
}

fn byte_table(ir: &Typed) -> Option<String> {
    let mut cells = vec![];
    for (name, cell) in &ir.contract.storage {
        if !cell.indices.is_empty() || !(0..=2).contains(&cell.class) {
            return None;
        }
        cells.push(format!(
            "⟨{},{},{},{}⟩",
            quoted(name),
            cell.class,
            quoted(&cell.key),
            byte_type(&cell.ty)?
        ));
    }
    let mut exports = vec![];
    for f in &ir.contract.functions {
        if !f.public || f.imported || f.output != "void" {
            return None;
        }
        let params = f
            .params
            .iter()
            .map(|(name, t)| Some(format!("({}, {})", quoted(name), byte_type(t)?)))
            .collect::<Option<Vec<_>>>()?
            .join(",");
        let body = f
            .body
            .iter()
            .map(|s| byte_stmt(ir, s))
            .collect::<Option<Vec<_>>>()?
            .join(",");
        exports.push(format!(
            "⟨{},{},[{params}],[{body}]⟩",
            quoted(&f.name),
            f.view
        ));
    }
    Some(format!(
        "(⟨[{}],[{}]⟩ : CheckedBytes.Program)",
        cells.join(","),
        exports.join(",")
    ))
}

fn text_table(ir: &Typed) -> Option<String> {
    use crate::ir::Op;
    let [f] = ir.contract.functions.as_slice() else {
        return None;
    };
    if !ir.contract.storage.is_empty() || !f.public || f.imported {
        return None;
    }
    let [(param, ty)] = f.params.as_slice() else {
        return None;
    };
    let [stmt] = f.body.as_slice() else {
        return None;
    };
    let [call] = stmt.args.as_slice() else {
        return None;
    };
    let term = |x: &Expr| {
        if x.kind() != Kind::Value || !x.args.is_empty() {
            return None;
        }
        if x.op == *param && x.ty().as_str() == ty {
            return Some(format!("(.arg {})", quoted(param)));
        }
        if x.ty().as_str() != "String" {
            return None;
        }
        let text = x.op.strip_prefix('"')?.strip_suffix('"')?;
        Some(format!("(.literal {})", quoted(text)))
    };
    let (input, body) = match (
        ty.as_str(),
        f.output.as_str(),
        stmt.op.as_str(),
        call.kind(),
    ) {
        ("String", "Vec<String>", "return", Kind::Builtin(Op::Vec)) => {
            let items = call.args.iter().map(term).collect::<Option<Vec<_>>>()?;
            ("text", format!(".strings [{}]", items.join(",")))
        }
        ("Symbol", "void", "do" | "discard", Kind::Builtin(Op::Log)) => {
            let [msg, value] = call.args.as_slice() else {
                return None;
            };
            ("symbol", format!(".log {} {}", term(msg)?, term(value)?))
        }
        _ => return None,
    };
    Some(format!(
        "(⟨{},{},{},.{input},{body}⟩ : CheckedText.Entry)",
        quoted(&f.name),
        f.view,
        quoted(param)
    ))
}

fn word_call(ir: &Typed) -> Option<String> {
    let [f] = ir.contract.functions.as_slice() else {
        return None;
    };
    let [(address, ty), params @ ..] = f.params.as_slice() else {
        return None;
    };
    let [ret] = f.body.as_slice() else {
        return None;
    };
    let [call] = ret.args.as_slice() else {
        return None;
    };
    let [target, args @ ..] = call.args.as_slice() else {
        return None;
    };
    if !ir.contract.storage.is_empty()
        || !f.public
        || f.imported
        || f.output != "u32"
        || ret.op != "return"
        || ty != "Address"
        || params.iter().any(|(_, t)| t != "u32")
        || call.kind() != Kind::Call
        || ir.contract.interfaces.get(&call.op)?.output != "u32"
        || target.kind() != Kind::Value
        || target.op != *address
        || !target.args.is_empty()
        || args.iter().any(|x| {
            x.kind() != Kind::Value || !x.args.is_empty() || !params.iter().any(|(n, _)| n == &x.op)
        })
    {
        return None;
    }
    Some(format!(
        "(⟨{},{},{},[{}],{},{},[{}]⟩ : CheckedDispatch.Entry)",
        quoted(&f.name),
        f.view,
        quoted(address),
        params
            .iter()
            .map(|(n, _)| quoted(n))
            .collect::<Vec<_>>()
            .join(","),
        quoted(&call.op),
        quoted(&target.op),
        args.iter()
            .map(|x| quoted(&x.op))
            .collect::<Vec<_>>()
            .join(",")
    ))
}

fn address_statement(ir: &Typed, s: &Stmt) -> Option<String> {
    let [x] = s.args.as_slice() else { return None };
    let var = |e: &Expr, ty: &str| {
        (e.kind() == Kind::Value && e.args.is_empty() && e.ty().as_str() == ty)
            .then(|| quoted(&e.op))
    };
    let name = quoted(&s.name);
    Some(match s.op.as_str() {
        "let" if x.kind() == Kind::Require && x.op == "trap" && x.ty().as_str() == "Address" => {
            let [slot] = x.args.as_slice() else {
                return None;
            };
            format!(".bindRequired {name} {}", read_slot(slot)?)
        }
        "write" if x.kind() == Kind::Default && x.op == "@read_or" => {
            let [slot, fallback] = x.args.as_slice() else {
                return None;
            };
            format!(
                ".writeDefault {name} {} {}",
                read_slot(slot)?,
                var(fallback, "Address")?
            )
        }
        "write" => format!(".write {name} {}", var(x, "Address")?),
        "auth" if s.name != "scoped" && x.kind() == Kind::Require => {
            let [slot] = x.args.as_slice() else {
                return None;
            };
            format!(
                ".authRequired {} {} {}",
                read_slot(slot)?,
                quoted(&x.op),
                ir.contract.errors.get(&x.op)?
            )
        }
        "auth" if s.name != "scoped" => format!(".auth {}", var(x, "Address")?),
        "do" if x.kind() == Kind::Call && ir.contract.interfaces.get(&x.op)?.output == "void" => {
            let [target, hash, operator] = x.args.as_slice() else {
                return None;
            };
            format!(
                ".callUnit {} {} {} {}",
                quoted(&x.op),
                var(target, "Address")?,
                var(hash, "Bytes32")?,
                var(operator, "Address")?
            )
        }
        "let" if x.kind() == Kind::Builtin(crate::ir::Op::Invoke) => {
            let [target, symbol, data] = x.args.as_slice() else {
                return None;
            };
            var(symbol, "Symbol")?;
            let literal = symbol.op.strip_prefix('\'')?.strip_suffix('\'')?;
            format!(
                ".invoke {name} {} {} {}",
                var(target, "Address")?,
                quoted(literal),
                var(data, "Vec<Val>")?
            )
        }
        "check" if s.name == "trap" && x.kind() == Kind::Compare && x.op == "==" => {
            let [value, unit] = x.args.as_slice() else {
                return None;
            };
            if unit.kind() != Kind::Builtin(crate::ir::Op::VoidVal) || !unit.args.is_empty() {
                return None;
            }
            format!(".checkUnit {}", var(value, "Val")?)
        }
        "do" | "discard" if x.kind() == Kind::Builtin(crate::ir::Op::Upgrade) => {
            let [hash] = x.args.as_slice() else {
                return None;
            };
            format!(".upgrade {}", var(hash, "Bytes32")?)
        }
        "return" if x.kind() == Kind::Value && x.ty().as_str() == "u32" => {
            format!(".ret {}", x.op.parse::<u32>().ok()?)
        }
        "return" if x.kind() == Kind::Builtin(crate::ir::Op::Deploy) => {
            let [hash, salt, args] = x.args.as_slice() else {
                return None;
            };
            format!(
                ".deploy {} {} {}",
                var(hash, "Bytes32")?,
                var(salt, "Bytes32")?,
                var(args, "Vec<Val>")?
            )
        }
        _ => return None,
    })
}

fn address_table(ir: &Typed) -> Option<String> {
    let mut cells = vec![];
    for (name, c) in &ir.contract.storage {
        if !c.indices.is_empty() || c.ty != "Address" || !(0..=2).contains(&c.class) {
            return None;
        }
        cells.push(format!(
            "⟨{},{},{},.address⟩",
            quoted(name),
            c.class,
            quoted(&c.key)
        ));
    }
    let mut exports = vec![];
    for f in &ir.contract.functions {
        if !f.public || f.imported {
            return None;
        }
        let output = match f.output.as_str() {
            "void" => ".unit",
            "u32" => ".word",
            "Address" => ".address",
            _ => return None,
        };
        let params = f
            .params
            .iter()
            .map(|(name, t)| Some(format!("({}, {})", quoted(name), byte_type(t)?)))
            .collect::<Option<Vec<_>>>()?
            .join(",");
        let body = f
            .body
            .iter()
            .map(|s| address_statement(ir, s))
            .collect::<Option<Vec<_>>>()?
            .join(",");
        exports.push(format!(
            "⟨{},{},[{params}],{output},[{body}]⟩",
            quoted(&f.name),
            f.view
        ));
    }
    Some(format!(
        "(⟨[{}],[{}]⟩ : CheckedAddress.Program)",
        cells.join(","),
        exports.join(",")
    ))
}

fn variable(e: &Expr, ty: &str) -> Option<String> {
    (e.kind() == Kind::Value && e.args.is_empty() && e.ty().as_str() == ty).then(|| quoted(&e.op))
}

fn indexed_expr(e: &Expr) -> Option<String> {
    if e.ty().as_str() != "u32" {
        return None;
    }
    Some(match (e.kind(), e.op.as_str(), e.args.as_slice()) {
        (Kind::Value, name, []) => match name.parse::<u32>() {
            Ok(n) => format!("(.lit {n})"),
            Err(_) => format!("(.word {})", quoted(name)),
        },
        (Kind::Default, "@read_or", [slot, fallback]) if slot.kind() == Kind::Read => {
            let [index] = slot.args.as_slice() else {
                return None;
            };
            format!(
                "(.readOr {} {} {})",
                quoted(slot.op.strip_prefix('#')?),
                variable(index, "Address")?,
                indexed_expr(fallback)?
            )
        }
        (Kind::LocalCall, name, [index]) => format!(
            "(.call {} {})",
            quoted(name.strip_prefix('@')?),
            variable(index, "Address")?
        ),
        (Kind::Checked, "+", [x, y]) => format!("(.add {} {})", indexed_expr(x)?, indexed_expr(y)?),
        _ => return None,
    })
}

fn indexed_statement(s: &Stmt) -> Option<String> {
    Some(match (s.op.as_str(), s.args.as_slice()) {
        ("auth", [who]) if s.name != "scoped" => format!(".auth {}", variable(who, "Address")?),
        ("let", [x]) => format!(".bind {} {}", quoted(&s.name), indexed_expr(x)?),
        ("write", [who, x]) => format!(
            ".write {} {} {}",
            quoted(&s.name),
            variable(who, "Address")?,
            indexed_expr(x)?
        ),
        ("return", [x]) => format!(".ret {}", indexed_expr(x)?),
        _ => return None,
    })
}

fn indexed_table(ir: &Typed) -> Option<String> {
    let mut cells = vec![];
    for (name, c) in &ir.contract.storage {
        if c.indices != ["Address"] || c.ty != "u32" || !(0..=2).contains(&c.class) {
            return None;
        }
        cells.push(format!("⟨{},{},{}⟩", quoted(name), c.class, quoted(&c.key)));
    }
    let mut entries = vec![];
    for f in &ir.contract.functions {
        let [(arg, ty), rest @ ..] = f.params.as_slice() else {
            return None;
        };
        if f.imported
            || ty != "Address"
            || f.output != "u32"
            || rest.iter().any(|(_, t)| t != "u32")
        {
            return None;
        }
        let words = rest
            .iter()
            .map(|(n, _)| quoted(n))
            .collect::<Vec<_>>()
            .join(",");
        let body = f
            .body
            .iter()
            .map(indexed_statement)
            .collect::<Option<Vec<_>>>()?
            .join(",");
        entries.push(format!(
            "⟨{},{},{},{},[{words}],[{body}]⟩",
            quoted(&f.name),
            f.public,
            f.view,
            quoted(arg)
        ));
    }
    Some(format!(
        "(⟨[{}],[{}]⟩ : CheckedIndexed.Program)",
        cells.join(","),
        entries.join(",")
    ))
}

fn guard(ir: &Typed, s: &Stmt) -> Option<String> {
    let [not] = s.args.as_slice() else {
        return None;
    };
    let [call] = not.args.as_slice() else {
        return None;
    };
    let [receiver] = call.args.as_slice() else {
        return None;
    };
    let [slot] = receiver.args.as_slice() else {
        return None;
    };
    if s.op != "check"
        || not.op != "!"
        || call.kind() != Kind::Call
        || ir.contract.interfaces.get(&call.op)?.output != "bool"
        || receiver.kind() != Kind::Require
        || receiver.op != "trap"
        || receiver.ty().as_str() != "Address"
    {
        return None;
    }
    Some(format!(
        "⟨{},{},{}⟩",
        read_slot(slot)?,
        quoted(&call.op),
        ir.contract.errors.get(&s.name)?
    ))
}

mod byte_arithmetic {
    use super::{Expr, Kind, Stmt, Typed, quoted};
    fn byte_expr(e: &Expr) -> Option<String> {
        use crate::ir::Op;
        Some(match (e.kind(), e.args.as_slice()) {
            (Kind::Value, []) => format!("(.var {})", quoted(&e.op)),
            (Kind::Builtin(Op::Slice), [xs, lo, hi])
                if lo.kind() == Kind::Value && hi.kind() == Kind::Value =>
            {
                format!(
                    "(.slice {} {} {})",
                    byte_expr(xs)?,
                    lo.op.parse::<u32>().ok()?,
                    hi.op.parse::<u32>().ok()?
                )
            }
            (Kind::Builtin(Op::FromBe), [x]) => format!("(.fromBE {})", byte_expr(x)?),
            (Kind::Builtin(Op::ToBe), [x]) => format!("(.toBE {})", byte_expr(x)?),
            (Kind::Builtin(Op::WrappingAdd), [x, y]) => {
                format!("(.wrap {} {})", byte_expr(x)?, byte_expr(y)?)
            }
            (Kind::Builtin(Op::Concat), [x, y]) => {
                format!("(.concat {} {})", byte_expr(x)?, byte_expr(y)?)
            }
            _ => return None,
        })
    }

    fn byte_stmt(ir: &Typed, s: &Stmt) -> Option<String> {
        let [x] = s.args.as_slice() else {
            return None;
        };
        Some(match s.op.as_str() {
            "let" => format!(".bind {} {}", quoted(&s.name), byte_expr(x)?),
            "return" => format!(".ret {}", byte_expr(x)?),
            "check" if x.kind() == Kind::Compare => {
                let [len, bound] = x.args.as_slice() else {
                    return None;
                };
                let [input] = len.args.as_slice() else {
                    return None;
                };
                if len.kind() != Kind::Builtin(crate::ir::Op::Len) || bound.kind() != Kind::Value {
                    return None;
                }
                let cmp = match x.op.as_str() {
                    "<=" => ".le",
                    ">=" => ".ge",
                    _ => return None,
                };
                let err = if s.name == "trap" {
                    "none".to_string()
                } else {
                    format!("(some {})", ir.contract.errors.get(&s.name)?)
                };
                format!(
                    ".check {} {cmp} {} {err}",
                    byte_expr(input)?,
                    bound.op.parse::<u32>().ok()?
                )
            }
            _ => return None,
        })
    }

    pub(super) fn program(ir: &Typed) -> Option<String> {
        let [f] = ir.contract.functions.as_slice() else {
            return None;
        };
        let [(arg, ty)] = f.params.as_slice() else {
            return None;
        };
        if !f.public
            || f.imported
            || ty != "Bytes"
            || f.output != "Bytes"
            || !ir.contract.storage.is_empty()
        {
            return None;
        }
        let body = f
            .body
            .iter()
            .map(|s| byte_stmt(ir, s))
            .collect::<Option<Vec<_>>>()?
            .join(",");
        Some(format!(
            "(⟨{},{},{},[{body}]⟩ : CheckedByteExpr.Program)",
            quoted(&f.name),
            f.view,
            quoted(arg)
        ))
    }
}

fn guarded_table(ir: &Typed) -> Option<String> {
    let mut addresses = vec![];
    let mut words = vec![];
    for (name, c) in &ir.contract.storage {
        if !c.indices.is_empty() || !(0..=2).contains(&c.class) {
            return None;
        }
        let fields = format!("{},{},{}", quoted(name), c.class, quoted(&c.key));
        match c.ty.as_str() {
            "Address" => addresses.push(format!("⟨{fields},.address⟩")),
            "u32" => words.push(format!("⟨{fields},false⟩")),
            _ => return None,
        }
    }
    let mut entries = vec![];
    for f in &ir.contract.functions {
        if !f.public || f.imported {
            return None;
        }
        let name = quoted(&f.name);
        let view = f.view;
        entries.push(match (f.params.as_slice(), f.output.as_str()) {
            ([(arg, ty)], "void") if ty == "Address" => {
                let body = f
                    .body
                    .iter()
                    .map(|s| address_statement(ir, s))
                    .collect::<Option<Vec<_>>>()?
                    .join(",");
                format!("⟨{name},{view},.address {} [{body}]⟩", quoted(arg))
            }
            ([], "u32") => {
                let mut rest = f.body.as_slice();
                let mut guards = vec![];
                while let Some((s, tail)) = rest.split_first() {
                    let Some(g) = guard(ir, s) else { break };
                    guards.push(g);
                    rest = tail;
                }
                let body = rest
                    .iter()
                    .map(|s| stmt(ir, s))
                    .collect::<Option<Vec<_>>>()?
                    .join(",");
                format!("⟨{name},{view},.word [{}] [{body}]⟩", guards.join(","))
            }
            _ => return None,
        });
    }
    Some(format!(
        "(⟨[{}],[{}],[{}]⟩ : CheckedGuard.Program)",
        addresses.join(","),
        words.join(","),
        entries.join(",")
    ))
}

fn record_expr(e: &Expr) -> Option<String> {
    Some(match (e.kind(), e.args.as_slice()) {
        (Kind::Value, []) if e.ty().as_str() == "u32" => match e.op.parse::<u32>() {
            Ok(n) => format!("(.lit {n})"),
            Err(_) => format!("(.word {})", quoted(&e.op)),
        },
        (Kind::Construct, [a, b]) => format!(
            "(.pair {} {} {})",
            quoted(e.ty().as_str()),
            record_expr(a)?,
            record_expr(b)?
        ),
        (Kind::Field, [v]) => format!("(.field {} {})", record_expr(v)?, quoted(e.op.get(1..)?)),
        (Kind::Default, [slot, fallback]) if e.op == "@read_or" => {
            format!("(.readOr {} {})", read_slot(slot)?, record_expr(fallback)?)
        }
        (Kind::LocalCall, []) => format!("(.call {})", quoted(e.op.strip_prefix('@')?)),
        (Kind::Checked, [a, b]) if e.op == "+" => {
            format!("(.add {} {})", record_expr(a)?, record_expr(b)?)
        }
        _ => return None,
    })
}

fn record_stmt(s: &Stmt) -> Option<String> {
    let [x] = s.args.as_slice() else { return None };
    let value = record_expr(x)?;
    Some(match s.op.as_str() {
        "let" => format!(".bind {} {value}", quoted(&s.name)),
        "write" => format!(".write {} {value}", quoted(&s.name)),
        "return" => format!(".ret {value}"),
        _ => return None,
    })
}

fn record_table(ir: &Typed) -> Option<String> {
    let c = &ir.contract;
    if c.records.len() != 1 || c.storage.len() != 1 {
        return None;
    }
    let (cell, st) = c.storage.first_key_value()?;
    let [(a, ta), (b, tb)] = c.records.get(&st.ty)?.as_slice() else {
        return None;
    };
    if !st.indices.is_empty() || ta != "u32" || tb != "u32" || !(0..=2).contains(&st.class) {
        return None;
    }
    let mut entries = vec![];
    for f in &c.functions {
        if f.imported
            || !f.public
            || f.params.iter().any(|(_, t)| t != "u32")
            || !(f.output == "u32" || f.output == st.ty)
        {
            return None;
        }
        let args = f
            .params
            .iter()
            .map(|(n, _)| quoted(n))
            .collect::<Vec<_>>()
            .join(",");
        let body = f
            .body
            .iter()
            .map(record_stmt)
            .collect::<Option<Vec<_>>>()?
            .join(",");
        entries.push(format!(
            "⟨{},{},[{args}],{},[{body}]⟩",
            quoted(&f.name),
            f.view,
            f.output == st.ty
        ));
    }
    Some(format!(
        "(⟨⟨{},{},{},{},{},{}⟩,[{}]⟩ : CheckedPair.Program)",
        quoted(&st.ty),
        quoted(a),
        quoted(b),
        quoted(cell),
        st.class,
        quoted(&st.key),
        entries.join(",")
    ))
}

fn invocation_expr(ir: &Typed, e: &Expr) -> Option<String> {
    use crate::ir::Op;
    Some(match (e.kind(), e.args.as_slice()) {
        (Kind::Value, []) if e.ty().as_str() == "Symbol" => {
            format!(
                "(.symbol {})",
                quoted(e.op.strip_prefix('\'')?.strip_suffix('\'')?)
            )
        }
        (Kind::Value, []) => format!("(.var {})", quoted(&e.op)),
        (Kind::Builtin(Op::SelfAddress), []) => ".current".into(),
        (Kind::Builtin(Op::Values), items) => {
            let mut xs = ".empty".to_string();
            for x in items.iter().rev() {
                xs = format!("(.cons {} {xs})", invocation_expr(ir, x)?);
            }
            xs
        }
        (Kind::Construct, items) => {
            let fields = ir.contract.records.get(e.ty().as_str())?;
            if fields.len() != items.len() {
                return None;
            }
            let mut record = format!("(.record {})", quoted(e.ty().as_str()));
            for ((name, ty), x) in fields.iter().zip(items) {
                record = format!(
                    "(.put {record} {} {} {})",
                    quoted(name),
                    quoted(ty),
                    invocation_expr(ir, x)?
                );
            }
            record
        }
        _ => return None,
    })
}

fn invocation_stmt(ir: &Typed, s: &Stmt) -> Option<String> {
    let [e] = s.args.as_slice() else { return None };
    Some(match (s.op.as_str(), e.kind(), e.args.as_slice()) {
        ("let", _, _) => format!(".bind {} {}", quoted(&s.name), invocation_expr(ir, e)?),
        ("do", Kind::Builtin(crate::ir::Op::AuthorizeCalls), [entries]) => {
            format!(".grant {}", invocation_expr(ir, entries)?)
        }
        ("do", Kind::Call, [target, a, b])
            if ir.contract.interfaces.get(&e.op)?.output == "void" =>
        {
            format!(
                ".call {} {} {} {}",
                quoted(&e.op),
                invocation_expr(ir, target)?,
                invocation_expr(ir, a)?,
                invocation_expr(ir, b)?
            )
        }
        _ => return None,
    })
}

fn invocation_table(ir: &Typed) -> Option<String> {
    let [f] = ir.contract.functions.as_slice() else {
        return None;
    };
    if f.imported
        || !f.public
        || f.output != "void"
        || !ir.contract.storage.is_empty()
        || f.params.iter().any(|(_, ty)| ty != "Address")
    {
        return None;
    }
    let params = f
        .params
        .iter()
        .map(|(n, _)| quoted(n))
        .collect::<Vec<_>>()
        .join(",");
    let body = f
        .body
        .iter()
        .map(|s| invocation_stmt(ir, s))
        .collect::<Option<Vec<_>>>()?
        .join(",");
    Some(format!(
        "(⟨{},{},[{params}],[{body}]⟩ : CheckedInvocation.Program)",
        quoted(&f.name),
        f.view
    ))
}

mod address_fold;
mod byte_fold;
mod indexed_record;
mod settlement;

/// Project one public entry independently of unrelated functions in its module.
pub fn export(ir: &Typed, name: &str) -> crate::Result<String> {
    let c = &ir.contract;
    let f = c
        .functions
        .iter()
        .find(|f| f.public && f.name == name)
        .ok_or_else(|| (0, "missing public export".into()))?;
    let indexed = || {
        use crate::ir::Op;
        let [test, renew, end, ret] = f.body.as_slice() else {
            return None;
        };
        let cell = c.storage.get(&renew.name)?;
        let table = match (cell.ty.as_str(), f.output.as_str()) {
            ("Symbol", "Option<Symbol>") if cell.indices == ["Symbol"] => "CheckedRole",
            ("u32", "Option<u32>") if cell.indices == ["Address", "Symbol"] => "CheckedRank",
            ("u32", "u32") if cell.indices == ["Symbol"] => "CheckedCount",
            ("Vec<Symbol>", "Vec<Symbol>") if cell.indices.is_empty() => "CheckedGroups",
            _ => return None,
        };
        if !f.params.iter().map(|(_, ty)| ty).eq(cell.indices.iter())
            || test.op != "$if"
            || renew.op != "extend"
            || end.op != "$end"
            || !end.args.is_empty()
            || ret.op != "return"
        {
            return None;
        }
        let params = f
            .params
            .iter()
            .map(|(n, _)| quoted(n))
            .collect::<Vec<_>>()
            .join(",");
        let index = |args: &[Expr]| {
            if args.len() != f.params.len() {
                return None;
            }
            let names = args
                .iter()
                .zip(&f.params)
                .map(|(e, (_, ty))| {
                    (e.kind() == Kind::Value && e.args.is_empty() && e.ty().as_str() == ty)
                        .then(|| quoted(&e.op))
                })
                .collect::<Option<Vec<_>>>()?;
            Some(format!("[{}]", names.join(",")))
        };
        let slot_indices = |slot: &Expr| {
            let field = if cell.indices.is_empty() {
                slot.op.as_str()
            } else {
                slot.op.strip_prefix('#')?
            };
            if slot.kind() != Kind::Read || field != renew.name {
                return None;
            }
            index(&slot.args)
        };
        let read = |s: &Stmt, op| {
            let [e] = s.args.as_slice() else { return None };
            let [slot] = e.args.as_slice() else {
                return None;
            };
            if e.kind() != Kind::Builtin(op) {
                return None;
            }
            slot_indices(slot)
        };
        let [i @ .., t, r] = renew.args.as_slice() else {
            return None;
        };
        let word = |e: &Expr| {
            if e.kind() != Kind::Value || !e.args.is_empty() || e.ty().as_str() != "u32" {
                return None;
            }
            e.op.parse::<u32>().ok()
        };
        let (indices, default) = if f.output == cell.ty {
            let [e] = ret.args.as_slice() else {
                return None;
            };
            let (Kind::Default, "@read_or", [slot, fallback]) =
                (e.kind(), e.op.as_str(), e.args.as_slice())
            else {
                return None;
            };
            let default = match f.output.as_str() {
                "u32" => word(fallback)?.to_string(),
                "Vec<Symbol>"
                    if fallback.kind() == Kind::Builtin(Op::EmptyVec)
                        && fallback.args.is_empty()
                        && fallback.ty().as_str() == "Vec<Symbol>" =>
                {
                    "[]".into()
                }
                _ => return None,
            };
            (slot_indices(slot)?, Some(default))
        } else {
            (read(ret, Op::Optional)?, None)
        };
        let entry = format!(
            "⟨{},{},[{params}],{},{},{},{},{},{},{},{indices}⟩",
            quoted(name),
            f.view,
            quoted(&renew.name),
            cell.class,
            quoted(&cell.key),
            read(test, Op::Present)?,
            index(i)?,
            word(t)?,
            word(r)?,
        );
        Some(match default {
            Some(n) => format!("(⟨{entry},{n}⟩ : {table}.Entry)"),
            None => format!("({entry} : {table}.Entry)"),
        })
    };
    let optional = || {
        let [ret] = f.body.as_slice() else {
            return None;
        };
        let [value] = ret.args.as_slice() else {
            return None;
        };
        let [slot] = value.args.as_slice() else {
            return None;
        };
        if !f.params.is_empty()
            || f.output != "Option<Address>"
            || ret.op != "return"
            || value.kind() != Kind::Builtin(crate::ir::Op::Optional)
            || value.ty().as_str() != "Option<Address>"
        {
            return None;
        }
        let field = read_slot(slot)?;
        let cell = c.storage.get(slot.op.trim_start_matches('#'))?;
        if !cell.indices.is_empty() || cell.ty != "Address" {
            return None;
        }
        Some(format!(
            "(⟨{},{},{field},{},{},.optionalAddress {field}⟩ : CheckedView.Entry)",
            quoted(name),
            f.view,
            cell.class,
            quoted(&cell.key)
        ))
    };
    let member = || {
        let [make, read, renew, ret] = f.body.as_slice() else {
            return None;
        };
        let [(role, symbol), (index, word)] = f.params.as_slice() else {
            return None;
        };
        let ([record], [req], [key, t, r], [out]) = (
            make.args.as_slice(),
            read.args.as_slice(),
            renew.args.as_slice(),
            ret.args.as_slice(),
        ) else {
            return None;
        };
        let [x, y] = record.args.as_slice() else {
            return None;
        };
        let [slot] = req.args.as_slice() else {
            return None;
        };
        let [arg] = slot.args.as_slice() else {
            return None;
        };
        let ty = record.ty().as_str();
        let [(a, ta), (b, tb)] = c.records.get(ty)?.as_slice() else {
            return None;
        };
        let cell = c.storage.get(&renew.name)?;
        if symbol != "Symbol"
            || word != "u32"
            || f.output != "Address"
            || make.op != "let"
            || read.op != "let"
            || renew.op != "extend"
            || ret.op != "return"
            || record.kind() != Kind::Construct
            || req.kind() != Kind::Require
            || slot.kind() != Kind::Read
            || slot.op.strip_prefix('#')? != renew.name
            || cell.indices != [ty]
            || cell.ty != "Address"
            || ta != symbol
            || tb != word
        {
            return None;
        }
        let var = |e: &Expr, kind: &str| {
            (e.kind() == Kind::Value && e.args.is_empty() && e.ty().as_str() == kind)
                .then(|| quoted(&e.op))
        };
        let ttl = |e: &Expr| {
            var(e, "u32")?;
            e.op.parse::<u32>().ok()
        };
        Some(format!(
            "(⟨{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{}⟩ : CheckedMember.Entry)",
            quoted(name),
            f.view,
            quoted(role),
            quoted(index),
            quoted(ty),
            quoted(a),
            quoted(b),
            var(x, symbol)?,
            var(y, word)?,
            quoted(&make.name),
            quoted(&renew.name),
            cell.class,
            quoted(&cell.key),
            var(arg, ty)?,
            quoted(&req.op),
            c.errors.get(&req.op)?,
            quoted(&read.name),
            var(key, ty)?,
            ttl(t)?,
            ttl(r)?,
            var(out, "Address")?
        ))
    };
    // A caller prefix, not a projection of the remaining statements.
    // Resolve the private function through the checked call expression.
    let authorized = || {
        let first = f.body.first()?;
        let [call] = first.args.as_slice() else {
            return None;
        };
        if first.op != "let"
            || call.kind() != Kind::LocalCall
            || !call.args.is_empty()
            || call.ty().as_str() != "Address"
            || f.output != "void"
        {
            return None;
        }
        let target = call.op.strip_prefix('@')?;
        let helper = c.functions.iter().find(|g| g.name == target)?;
        let [read, auth, ret] = helper.body.as_slice() else {
            return None;
        };
        let ([req], [who], [out]) = (
            read.args.as_slice(),
            auth.args.as_slice(),
            ret.args.as_slice(),
        ) else {
            return None;
        };
        let [slot] = req.args.as_slice() else {
            return None;
        };
        let cell = c.storage.get(&slot.op)?;
        if helper.public
            || !helper.params.is_empty()
            || helper.output != "Address"
            || read.op != "let"
            || req.kind() != Kind::Require
            || !cell.indices.is_empty()
            || cell.ty != "Address"
            || auth.op != "auth"
            || ret.op != "return"
            || ![who, out].iter().all(|e| {
                e.kind() == Kind::Value && e.args.is_empty() && e.ty().as_str() == "Address"
            })
        {
            return None;
        }
        let params = f
            .params
            .iter()
            .map(|(n, t)| format!("({},{})", quoted(n), quoted(t)))
            .collect::<Vec<_>>()
            .join(",");
        let gate = format!(
            "(⟨{},{},[{params}],{},{},⟨{},{},{},{},{},{},{},{},{},{}⟩⟩ : CheckedAdmin.Prefix)",
            quoted(name),
            f.view,
            quoted(&first.name),
            quoted(target),
            helper.view,
            read_slot(slot)?,
            cell.class,
            quoted(&cell.key),
            quoted(&read.name),
            quoted(&req.op),
            c.errors.get(&req.op)?,
            quoted(&auth.name),
            quoted(&who.op),
            quoted(&out.op)
        );
        if let [_, branch, emit] = f.body.as_slice()
            && branch.op == "discard"
            && emit.op == "emit"
        {
            return transfer::entry(ir, &gate, &f.body[1..]);
        }
        let literal = |e: &Expr| {
            variable(e, "Symbol")?;
            Some(quoted(e.op.strip_prefix('\'')?.strip_suffix('\'')?))
        };
        if let [_, check, first, second, emit] = f.body.as_slice()
            && check.op == "check"
            && first.op == "delete"
            && second.op == "delete"
        {
            let ([test], [], [], [topic, who, data]) = (
                check.args.as_slice(),
                first.args.as_slice(),
                second.args.as_slice(),
                emit.args.as_slice(),
            ) else {
                return None;
            };
            let [neg, cmp] = test.args.as_slice() else {
                return None;
            };
            let [present] = neg.args.as_slice() else {
                return None;
            };
            let [probe] = present.args.as_slice() else {
                return None;
            };
            let [now, field] = cmp.args.as_slice() else {
                return None;
            };
            let [required] = field.args.as_slice() else {
                return None;
            };
            let [slot] = required.args.as_slice() else {
                return None;
            };
            let pending = c.storage.get(&first.name)?;
            let admin = c.storage.get(&second.name)?;
            let [(a, ta), (b, tb)] = c.records.get(&pending.ty)?.as_slice() else {
                return None;
            };
            if test.kind() != Kind::Logic
                || test.op != "||"
                || neg.kind() != Kind::Logic
                || neg.op != "!"
                || !matches!(present.kind(), Kind::Builtin(_))
                || present.op != "@present"
                || cmp.kind() != Kind::Compare
                || !matches!(now.kind(), Kind::Builtin(_))
                || !now.args.is_empty()
                || now.ty().as_str() != "u32"
                || field.kind() != Kind::Field
                || field.ty().as_str() != "u32"
                || required.kind() != Kind::Require
                || required.ty().as_str() != pending.ty
                || !pending.indices.is_empty()
                || !admin.indices.is_empty()
                || admin.ty != "Address"
                || emit.op != "emit"
                || !emit.name.is_empty()
                || !matches!(data.kind(), Kind::Builtin(_))
                || !data.args.is_empty()
                || data.ty().as_str() != "Map<Symbol,Val>"
            {
                return None;
            }
            return Some(format!(
                "(⟨{gate},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{}⟩ : CheckedRenounce.Entry)",
                read_slot(probe)?,
                quoted(&now.op),
                quoted(&cmp.op),
                read_slot(slot)?,
                quoted(&required.op),
                quoted(&pending.ty),
                quoted(a),
                quoted(ta),
                quoted(b),
                quoted(tb),
                quoted(field.op.strip_prefix('.')?),
                quoted(&check.name),
                c.errors.get(&check.name)?,
                quoted(&first.name),
                pending.class,
                quoted(&pending.key),
                quoted(&second.name),
                admin.class,
                quoted(&admin.key),
                literal(topic)?,
                variable(who, "Address")?,
                quoted(&data.op)
            ));
        }
        let [_, old, put, emit] = f.body.as_slice() else {
            return Some(gate);
        };
        let ([default], [index, value], [topic, role, payload]) = (
            old.args.as_slice(),
            put.args.as_slice(),
            emit.args.as_slice(),
        ) else {
            return Some(gate);
        };
        let (Kind::Default, "@read_or", [slot, fallback]) =
            (default.kind(), default.op.as_str(), default.args.as_slice())
        else {
            return None;
        };
        let [key] = slot.args.as_slice() else {
            return None;
        };
        let [prev, next] = payload.args.as_slice() else {
            return None;
        };
        let ty = payload.ty().as_str();
        let [(a, ta), (b, tb)] = c.records.get(ty)?.as_slice() else {
            return None;
        };
        let st = c.storage.get(&put.name)?;
        if old.op != "let"
            || put.op != "write"
            || emit.op != "emit"
            || !emit.name.is_empty()
            || slot.kind() != Kind::Read
            || slot.op.strip_prefix('#')? != put.name
            || st.indices != ["Symbol"]
            || st.ty != "Symbol"
            || payload.kind() != Kind::Construct
            || ta != "Symbol"
            || tb != "Symbol"
        {
            return None;
        }
        Some(format!(
            "(⟨{gate},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{}⟩ : CheckedSetter.Entry)",
            quoted(&put.name),
            st.class,
            quoted(&st.key),
            variable(key, "Symbol")?,
            literal(fallback)?,
            quoted(&old.name),
            variable(index, "Symbol")?,
            variable(value, "Symbol")?,
            literal(topic)?,
            variable(role, "Symbol")?,
            quoted(ty),
            quoted(a),
            quoted(b),
            variable(prev, "Symbol")?,
            variable(next, "Symbol")?
        ))
    };
    optional()
        .or_else(indexed)
        .or_else(member)
        .or_else(authorized)
        .or_else(|| transfer::membership(ir, name))
        .or_else(|| transfer::upgrade(ir, f))
        .or_else(|| transfer::score(ir, f))
        .or_else(|| transfer::seeds(ir, f))
        .or_else(|| transfer::controller(ir, f))
        .or_else(|| transfer::empty_hook(ir, f))
        .or_else(|| transfer::asset_call(ir, f))
        .or_else(|| transfer::listing(ir, f))
        .or_else(|| transfer::auditor(ir, f))
        .or_else(|| {
            let [ret] = f.body.as_slice() else {
                return None;
            };
            let [value] = ret.args.as_slice() else {
                return None;
            };
            if !f.view
                || !f.params.is_empty()
                || f.output != "String"
                || ret.op != "return"
                || value.kind() != Kind::Value
                || value.ty().as_str() != "String"
                || !value.args.is_empty()
            {
                return None;
            }
            let text = value.op.strip_prefix('"')?.strip_suffix('"')?;
            Some(format!(
                "(⟨{},{}⟩ : LiteralExport.Entry)",
                quoted(name),
                quoted(text)
            ))
        })
        .or_else(|| {
            if name != "accept_admin_transfer"
                || f.view
                || !f.params.is_empty()
                || f.output != "void"
            {
                return None;
            }
            transfer::accept(ir, name, &f.body)
        })
        .ok_or_else(|| (0, "outside checked export evaluator subset".into()))
}

pub fn emit(ir: &Typed) -> crate::Result<String> {
    table(ir)
        .or_else(|| byte_table(ir))
        .or_else(|| text_table(ir))
        .or_else(|| word_call(ir))
        .or_else(|| address_table(ir))
        .or_else(|| indexed_table(ir))
        .or_else(|| guarded_table(ir))
        .or_else(|| byte_arithmetic::program(ir))
        .or_else(|| record_table(ir))
        .or_else(|| indexed_record::program(ir))
        .or_else(|| byte_fold::program(ir))
        .or_else(|| address_fold::program(ir))
        .or_else(|| settlement::program(ir))
        .or_else(|| invocation_table(ir))
        .ok_or_else(|| (0, "outside checked source evaluator subset".into()))
}
