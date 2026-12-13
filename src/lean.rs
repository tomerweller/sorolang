//! Shallow executable model for a deliberately small, fail-closed IR subset.
use crate::{
    Result,
    ir::{Kind, Typed},
    syntax::*,
};
use std::fmt::Write;

fn id(n: &str) -> String {
    n.replace('$', "_module_")
}
fn ty(c: &Contract, t: &str) -> Result<String> {
    Ok(match t {
        "void" => "Unit",
        "u32" | "i128" => "Int",
        "bool" => "Bool",
        "Address" => "Address",
        "MuxedAddress" => "Muxed",
        "String" | "Symbol" => "String",
        "OptionalId" => "Option Nat",
        n if c.records.contains_key(n) => return Ok(format!("R_{n}")),
        _ => return Err((0, format!("unsupported Lean model type {t}"))),
    }
    .into())
}
fn list(args: &[Expr]) -> Result<String> {
    let mut values = vec![];
    for arg in args {
        values.push(format!("reprStr ({})", expr(arg)?));
    }
    Ok(format!("[{}]", values.join(", ")))
}
fn args(a: &[Expr]) -> Result<String> {
    let mut out = String::new();
    for arg in a {
        write!(out, " ({})", expr(arg)?).unwrap()
    }
    Ok(out)
}
fn expr(e: &Expr) -> Result<String> {
    let info = e.info.as_ref().unwrap();
    let a = &e.args;
    let n = &e.op;
    let unsupported = || (e.at, format!("unsupported Lean operation `{n}`"));
    Ok(match info.kind {
        Kind::Value => match n.as_str() {
            "self" => "(← get).self".into(),
            "ledger_sequence" => "(← get).sequence".into(),
            "true" | "false" => n.clone(),
            _ if n.as_bytes()[0].is_ascii_digit() => {
                format!("({} : Int)", n.trim_end_matches("i128").replace('_', ""))
            }
            _ if n.starts_with(['\'', '"']) => format!("{:?}", &n[1..n.len() - 1]),
            _ => format!("v_{}", id(n)),
        },
        Kind::Checked if n != "/" => format!(
            "(← checked {} (({}) {n} ({})))",
            if info.ty == "u32" { 32 } else { 128 },
            expr(&a[0])?,
            expr(&a[1])?
        ),
        Kind::Default | Kind::Require => {
            let storage = &a[0];
            let key = id(storage.op.trim_start_matches('#'));
            let read = format!("(← get).s_{key}{}", args(&storage.args)?);
            let fallback = if info.kind == Kind::Default {
                format!("(do pure ({}))", expr(&a[1])?)
            } else if &n[8..] == "trap" {
                return Err(unsupported());
            } else {
                format!("(throw (.contract .err_{}))", &n[8..])
            };
            format!("(← readM ({read}) {fallback})")
        }
        Kind::Compare => {
            let op = match n.as_str() {
                ">=" => "≥",
                "<=" => "≤",
                "==" => "=",
                "!=" => "≠",
                op => op,
            };
            format!("(decide (({}) {op} ({})))", expr(&a[0])?, expr(&a[1])?)
        }
        Kind::Logic if n == "!" => format!("(!({}))", expr(&a[0])?),
        Kind::Logic | Kind::Branch => {
            let (yes, no) = match n.as_str() {
                "||" => ("true".into(), expr(&a[1])?),
                "&&" => (expr(&a[1])?, "false".into()),
                _ => (expr(&a[1])?, expr(&a[2])?),
            };
            format!(
                "(← chooseM ({}) (do pure ({yes})) (do pure ({no})))",
                expr(&a[0])?
            )
        }
        Kind::Field if n == "@address" => format!("({}).1", expr(&a[0])?),
        Kind::Field if n == "@muxed_id" => format!("({}).2", expr(&a[0])?),
        Kind::Field => format!("({}).f_{}", expr(&a[0])?, &n[1..]),
        Kind::Construct if n == "@tuple" => format!(
            "({})",
            a.iter().map(expr).collect::<Result<Vec<_>>>()?.join(", ")
        ),
        Kind::Construct => format!("(R_{}.mk{})", &n[1..], args(a)?),
        Kind::LocalCall => format!("(← f_{}{})", id(&n[1..]), args(a)?),
        Kind::Call if n == "call:Token.transfer" && a.len() == 4 && info.ty == "void" => {
            format!("(← transfer{})", args(a)?)
        }
        _ => return Err(unsupported()),
    })
}

pub fn emit(ir: &Typed) -> Result<String> {
    let c = &ir.contract;
    let mut out = String::from(include_str!("../lean/SoroHost.lean"));
    out += "\ninductive ContractError where\n";
    for (name, code) in &c.errors {
        writeln!(out, "  | err_{name} -- {code}").unwrap()
    }
    if c.errors.is_empty() {
        out += "  | noDeclaredErrors\n"
    }
    out += "  deriving Repr\n";
    for (name, fields) in &c.records {
        writeln!(out, "\nstructure R_{name} where").unwrap();
        for (n, t) in fields {
            writeln!(out, "  f_{n} : {}", ty(c, t)?).unwrap()
        }
        out += "  deriving Repr, DecidableEq\n";
    }
    out += "\nstructure State extends HostState where\n";
    for (n, s) in &c.storage {
        let mut t = String::new();
        for k in &s.indices {
            t += &format!("{} → ", ty(c, k)?);
        }
        let init = if s.indices.is_empty() {
            String::new()
        } else {
            format!("fun {}=> ", "_ ".repeat(s.indices.len()))
        };
        writeln!(
            out,
            "  s_{} : {t}Option ({}) := {init}none",
            id(n),
            ty(c, &s.ty)?
        )
        .unwrap();
    }
    out += "\n";
    out += include_str!("../lean/Operations.lean");
    for name in &ir.order {
        let f = c.functions.iter().find(|f| &f.name == name).unwrap();
        let params = f
            .params
            .iter()
            .map(|(n, t)| Ok(format!(" (v_{n} : {})", ty(c, t)?)))
            .collect::<Result<Vec<_>>>()?
            .join("");
        writeln!(
            out,
            "\ndef f_{}{params} : SoroM ({}) := do",
            id(name),
            ty(c, &f.output)?
        )
        .unwrap();
        for (i, s) in f.body.iter().enumerate() {
            let a = &s.args;
            let n = &s.name;
            let line = match s.op.as_str() {
                "let" => format!("let v_{n} := {}", expr(&a[0])?),
                "return" => format!("return {}", expr(&a[0])?),
                "do" => format!("let _ := {}", expr(&a[0])?),
                "check" if n != "trap" => {
                    format!("if !({}) then throw (.contract .err_{n})", expr(&a[0])?)
                }
                "emit" => format!(
                    "modifyLog {} (reprStr ({}))",
                    list(&a[..a.len() - 1])?,
                    expr(a.last().unwrap())?
                ),
                "auth" => format!(
                    "authorize ({}) {}",
                    expr(&a[0])?,
                    if n == "scoped" {
                        list(&a[1..])?
                    } else {
                        "(← get).scope".into()
                    }
                ),
                "write" => {
                    let (value, keys) = a.split_last().unwrap();
                    let field = format!("s_{}", id(n));
                    let update = if keys.is_empty() {
                        format!("some tmp{i}")
                    } else if keys.len() == 1 {
                        writeln!(out, "  let key{i} := {}", expr(&keys[0])?).unwrap();
                        format!("fun k => if k = key{i} then some tmp{i} else s.{field} k")
                    } else {
                        writeln!(
                            out,
                            "  let key{i} := ({})",
                            keys.iter()
                                .map(expr)
                                .collect::<Result<Vec<_>>>()?
                                .join(", ")
                        )
                        .unwrap();
                        let v = (0..keys.len()).map(|j| format!("k{j}")).collect::<Vec<_>>();
                        format!(
                            "fun {} => if ({}) = key{i} then some tmp{i} else s.{field} {}",
                            v.join(" "),
                            v.join(", "),
                            v.join(" ")
                        )
                    };
                    writeln!(out, "  let tmp{i} := {}", expr(value)?).unwrap();
                    format!("modify fun s => {{ s with {field} := {update} }}")
                }
                _ => return Err((s.at, format!("unsupported Lean statement {}", s.op))),
            };
            writeln!(out, "  {line}").unwrap();
        }
        if f.output == "void" {
            out += "  pure ()\n"
        }
        if f.public {
            let vars = f
                .params
                .iter()
                .map(|(n, _)| format!("v_{n}"))
                .collect::<Vec<_>>();
            let scope = vars
                .iter()
                .map(|v| format!("reprStr {v}"))
                .collect::<Vec<_>>()
                .join(", ");
            writeln!(out,"\ndef entry_{}{params} : SoroM ({}) := do\n  modify fun s => {{ s with scope := [{scope}] }}\n  f_{} {}",id(name),ty(c,&f.output)?,id(name),vars.join(" ")).unwrap();
        }
    }
    Ok(out)
}
