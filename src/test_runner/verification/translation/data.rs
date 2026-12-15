use super::{Contract, Expr, Func, Kind};
use crate::ir::Op;

fn ty(t: &str) -> Option<(&'static str, &'static str)> {
    Some(match t {
        "u32" => ("num", "Int"),
        "Bytes" => ("bytes", "Soro.Bytes"),
        "Bytes32" => ("digest", "Soro.Bytes"),
        "Vec<u32>" => ("vec", "List Int"),
        "Map<u32,u32>" => ("dict", "List (Int × Int)"),
        "bool" => ("boolean", "Bool"),
        "Option<u32>" => ("optional", "Option Int"),
        _ => return None,
    })
}

fn expression(f: &Func, e: &Expr, plan: &mut Vec<String>, next: &mut usize) -> Option<String> {
    ty(e.ty().as_str())?;
    let mut children = Vec::new();
    if e.kind() == Kind::Builtin(Op::Vec) {
        plan.push(".emptyVec".into());
        for arg in &e.args {
            children.push(expression(f, arg, plan, next)?);
            plan.push(".push".into());
        }
        return Some(format!("(vectorLiteral [{}])", children.join(", ")));
    }
    if e.kind() == Kind::Builtin(Op::Lookup) {
        let m = *next;
        *next += 3;
        for (i, arg) in e.args.iter().enumerate() {
            children.push(expression(f, arg, plan, next)?);
            plan.push(format!(".save {}", m + i));
        }
        plan.push(format!(".lookup {m} {} {}", m + 1, m + 2));
        return Some(format!("(.lookup {})", children.join(" ")));
    }
    for arg in &e.args {
        children.push(expression(f, arg, plan, next)?);
    }
    let op = match e.kind() {
        Kind::Value => {
            if let Some(i) = f.params.iter().position(|(n, _)| *n == e.op) {
                plan.push(format!(".load {i}"));
                return Some(format!("(.input x{i})"));
            } else {
                let n = e.op.trim_end_matches("u32").parse::<u32>().ok()?;
                plan.push(format!(".lit {n}"));
                return Some(format!("(.lit ⟨{n}, by decide⟩)"));
            }
        }
        Kind::Builtin(op) => op,
        _ => return None,
    };
    let name = match op {
        Op::EmptyVec => "emptyVec",
        Op::Push => "push",
        Op::Prepend => "prepend",
        Op::Get => {
            plan.push(format!(".checkedGet {next}"));
            *next += 1;
            return Some(format!("(.get {})", children.join(" ")));
        }
        Op::Remove => "remove",
        Op::VecSet => "set",
        Op::IndexOf => "indexOf",
        Op::Contains => {
            plan.push(".indexOf".into());
            plan.push(".present".into());
            return Some(format!("(.contains {})", children.join(" ")));
        }
        Op::IsSome => "present",
        Op::Len => match e.args.first()?.ty().as_str() {
            "Vec<u32>" => "size",
            "Map<u32,u32>" => "count",
            "Bytes" => "length",
            _ => return None,
        },
        Op::Slice if e.ty().as_str() == "Bytes" => "cut",
        Op::Slice => "slice",
        Op::EmptyBytes => "emptyBytes",
        Op::Concat => "append",
        Op::SetByte => "setByte",
        Op::ByteAt => "byteAt",
        Op::Sha256 => "sha",
        Op::Keccak256 => "keccak",
        Op::EmptyMap => "emptyMap",
        Op::Put => "put",
        Op::Erase => "erase",
        Op::Keys => "keys",
        _ => return None,
    };
    plan.push(format!(".{name}"));
    Some(format!("(.{name} {})", children.join(" ")))
}

pub(super) fn witness(c: &Contract, wasm: &[u8]) -> Option<String> {
    let [f] = c.functions.as_slice() else {
        return None;
    };
    let [ret] = f.body.as_slice() else {
        return None;
    };
    let [e] = ret.args.as_slice() else {
        return None;
    };
    if !f.public
        || f.imported
        || !crate::syntax::valid_symbol(&f.name)
        || ret.op != "return"
        || !matches!(e.kind(), Kind::Builtin(_))
    {
        return None;
    }
    let (output, result) = ty(&f.output)?;
    let mut plan = vec![];
    let term = expression(f, e, &mut plan, &mut f.params.len())?;
    let mut params = vec![];
    let mut binders = vec![];
    let mut args = vec![];
    let mut inputs = vec![];
    let mut scope = vec![];
    let mut guards = vec![];
    for (i, (name, t)) in f.params.iter().enumerate() {
        let (tag, lean) = ty(t)?;
        params.push(format!("({:?},.{tag})", name.as_bytes()));
        binders.push(format!("(x{i} : {lean})"));
        args.push(format!("x{i}"));
        inputs.push(format!(".{tag} x{i}"));
        scope.push(match tag {
            "num" => {
                guards.push(format!("if !(inRange 32 false x{i}) then throw .decode"));
                format!(".number \"u32\" x{i}")
            }
            "vec" => format!(".vector (x{i}.map (.number \"u32\" ·))"),
            "dict" => {
                format!(".dict (x{i}.map fun p => (.number \"u32\" p.1,.number \"u32\" p.2))")
            }
            "bytes" => format!(".bytes \"Bytes\" x{i}"),
            _ => return None,
        });
    }
    Some(
        include_str!("../../../../lean/DataCertificate.lean.in")
            .replace(
                "@CHECKED_DATA@",
                include_str!("../../../../lean/CheckedData.lean.in"),
            )
            .replace("@TERM@", &term)
            .replace("@CONTRACT@", &c.name)
            .replace("@FUNCTION@", &f.name)
            .replace("@EXPORT@", &format!("{:?}", f.name.as_bytes()))
            .replace("@BYTES@", &format!("{wasm:?}"))
            .replace("@TY@", &format!(".{output}"))
            .replace(
                "@OUTPUT@",
                if output == "digest" { "bytes" } else { output },
            )
            .replace("@RESULT@", &format!("({result})"))
            .replace("@PARAMS@", &format!("[{}]", params.join(",")))
            .replace("@BINDERS@", &binders.join(" "))
            .replace("@ARGS@", &args.join(" "))
            .replace("@INPUTS@", &format!("[{}]", inputs.join(",")))
            .replace("@SCOPE@", &format!("[{}]", scope.join(",")))
            .replace("@GUARDS@", &guards.join("\n  "))
            .replace("@ACTIONS@", &format!("[{}]", plan.join(","))),
    )
}
