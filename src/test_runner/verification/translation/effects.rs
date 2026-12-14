//! Witnesses for straight-line effectful entries. Only serialize typed
//! operands here: the import table and all instruction bytes come from Lean.
use super::{Contract, Expr, Func, Kind};
use crate::syntax::{Stmt, valid_symbol};
use std::fmt::Write;

fn small(s: &str) -> bool {
    !s.is_empty() && s.len() <= 9 && valid_symbol(s)
}

struct Entry<'a> {
    contract: &'a Contract,
    f: &'a Func,
}

impl Entry<'_> {
    fn principal(&self, e: &Expr) -> bool {
        e.kind() == Kind::Value && e.op == self.f.params[0].0
    }

    fn number(&self, e: &Expr) -> Option<String> {
        if e.kind() != Kind::Value || e.ty().as_str() != "u32" {
            return None;
        }
        if e.op == self.f.params[1].0 {
            return Some(".input".into());
        }
        Some(format!("(.lit ⟨{}, by decide⟩)", e.op.parse::<u32>().ok()?))
    }

    fn value(&self, e: &Expr) -> Option<String> {
        if self.principal(e) {
            return Some(".who".into());
        }
        if e.kind() == Kind::Value && e.op == self.f.params[1].0 && e.ty().as_str() == "Bytes32" {
            return Some(".hash".into());
        }
        if let Some(s) = e.op.strip_prefix('\'').and_then(|s| s.strip_suffix('\'')) {
            return small(s).then(|| format!("(.sym \"{s}\")"));
        }
        Some(format!("(.num {})", self.number(e)?))
    }

    fn values(&self, es: &[Expr]) -> Option<String> {
        let vs = es
            .iter()
            .map(|e| self.value(e))
            .collect::<Option<Vec<_>>>()?;
        Some(format!("[{}]", vs.join(", ")))
    }

    fn cell(&self, name: &str, indices: &[Expr]) -> Option<String> {
        let st = self.contract.storage.get(name)?;
        if indices.len() != st.indices.len() || !indices.iter().all(|e| self.principal(e)) {
            return None;
        }
        Some(format!(
            "(Cell.mk \"{}\" {} {})",
            st.key,
            st.class,
            !indices.is_empty()
        ))
    }

    fn effect(&self, stmt: &Stmt) -> Option<String> {
        let name = stmt.name.as_str();
        match (stmt.op.as_str(), stmt.args.as_slice()) {
            ("check", [test]) => {
                let [a, b] = test.args.as_slice() else {
                    return None;
                };
                let err = if name == "trap" {
                    "none".into()
                } else {
                    format!("(some {})", self.contract.errors.get(name)?)
                };
                Some(format!(
                    ".guard {} {err} {} {}",
                    super::comparison(test)?,
                    self.number(a)?,
                    self.number(b)?
                ))
            }
            ("auth", [who, args @ ..]) if self.principal(who) => {
                if name == "scoped" {
                    Some(format!(".scoped {}", self.values(args)?))
                } else {
                    args.is_empty().then(|| ".auth".into())
                }
            }
            ("write", [idx @ .., v]) => Some(format!(
                ".write {} {}",
                self.cell(name, idx)?,
                self.number(v)?
            )),
            ("delete", idx) => Some(format!(".remove {}", self.cell(name, idx)?)),
            ("extend", [idx @ .., a, b]) => {
                let op = if name == "instance" && idx.is_empty() {
                    ".instanceTTL".into()
                } else {
                    format!(".extend {}", self.cell(name, idx)?)
                };
                Some(format!("{op} {} {}", self.number(a)?, self.number(b)?))
            }
            ("emit", [topics @ .., v]) => Some(format!(
                ".event {} {}",
                self.values(topics)?,
                self.value(v)?
            )),
            ("do" | "discard", [call]) if call.kind() == Kind::Builtin(crate::ir::Op::Upgrade) => {
                let [hash] = call.args.as_slice() else {
                    return None;
                };
                (self.value(hash)? == ".hash").then(|| ".upgrade".into())
            }
            _ => None,
        }
    }

    fn exit(&self, ret: &Expr, child: &mut String) -> Option<String> {
        match (ret.kind(), ret.args.as_slice()) {
            (Kind::Value, []) => Some(format!(".value {}", self.number(ret)?)),
            (Kind::Default, [target, default]) => {
                let cell = self.cell(target.op.trim_start_matches('#'), &target.args)?;
                Some(format!(".readOr {cell} {}", self.number(default)?))
            }
            (Kind::Call, [to, v]) if self.principal(to) => {
                let (interface, method) = ret.op.split_once('.')?;
                if !valid_symbol(interface) || !small(method) {
                    return None;
                }
                let hook = ret.op.replace('_', "ₘ").replace('.', "_");
                *child = format!(
                    r#"do
      if method != "{method}" then throw .decode
      let x := number p n
      ordinary (← dispatch "call:{interface}.{method}" [.text "Address" p.who, .number "u32" x]
        (fun s => s.hooks.call_{hook} s.toHostState p.who x))"#
                );
                Some(format!(".child \"{method}\" {}", self.number(v)?))
            }
            _ => None,
        }
    }
}

pub(super) fn witness(c: &Contract, wasm: &[u8]) -> Option<String> {
    let [f] = c.functions.as_slice() else {
        return None;
    };
    let [(a, first), (b, second)] = f.params.as_slice() else {
        return None;
    };
    if !f.public
        || f.imported
        || !valid_symbol(&c.name)
        || !valid_symbol(&f.name)
        || !c.docs.is_empty()
        || !c.events.is_empty()
        || !c.modules.is_empty()
        || first != "Address"
        || !matches!(second.as_str(), "u32" | "Bytes32")
    {
        return None;
    }
    let mut lookup = String::new();
    let mut mirror = String::new();
    let mut errors = Vec::new();
    let mut failure = String::new();
    for name in c.errors.keys() {
        if !valid_symbol(name) {
            return None;
        }
        errors.push(format!("({:?}, errorCode .err_{name})", name.as_bytes()));
        write!(
            failure,
            "if n = errorCode .err_{name} then .contract .err_{name} else "
        )
        .ok()?;
    }
    for (name, st) in &c.storage {
        if !valid_symbol(name)
            || !small(&st.key)
            || st.ty != "u32"
            || !(st.indices.is_empty() || st.indices == ["Address"])
        {
            return None;
        }
        let cond = format!(
            "if k.key = \"{}\" ∧ k.durability = {} then ",
            st.key, st.class
        );
        if st.indices.is_empty() {
            write!(lookup, "{cond}s.s_{name} else ").ok()?;
            write!(mirror, "{cond}{{s with s_{name} := v}} else ").ok()?;
        } else {
            write!(lookup, "{cond}s.s_{name} p.who else ").ok()?;
            write!(
                mirror,
                "{cond}{{s with s_{name} := fun i => if i == p.who then v else s.s_{name} i}} else "
            )
            .ok()?;
        }
    }
    let entry = Entry { contract: c, f };
    let mut child = "throw .decode".to_string();
    let (stmts, exit, result) = match f.output.as_str() {
        "void" => (f.body.as_slice(), ".unit".into(), "Unit"),
        "u32" => {
            let (last, stmts) = f.body.split_last()?;
            let [ret] = last.args.as_slice() else {
                return None;
            };
            if last.op != "return" {
                return None;
            }
            (stmts, entry.exit(ret, &mut child)?, "Int")
        }
        _ => return None,
    };
    let effects = stmts
        .iter()
        .map(|s| entry.effect(s))
        .collect::<Option<Vec<_>>>()?;
    let hash = second == "Bytes32";
    let (ty, guard, scope, inputs) = if hash {
        (
            "Soro.Bytes",
            "if x.length != 32 then throw .decode",
            ".bytes \"Bytes\" x",
            "⟨who, 0, x⟩",
        )
    } else {
        (
            "Int",
            "if !(inRange 32 false x) then throw .decode",
            ".number \"u32\" x",
            "⟨who, x, []⟩",
        )
    };
    Some(
        include_str!("../../../../lean/HostCertificate.lean.in")
            .replace("@CONTRACT@", &c.name)
            .replace("@FUNCTION@", &f.name)
            .replace("@LOOKUP@", &lookup)
            .replace("@MIRROR@", &mirror)
            .replace("@FAILURE@", &failure)
            .replace("@ERRORS@", &format!("[{}]", errors.join(", ")))
            .replace("@EFFECTS@", &format!("[{}]", effects.join(", ")))
            .replace("@EXIT@", &exit)
            .replace("@CHILD@", &child)
            .replace("@BYTES@", &format!("{wasm:?}"))
            .replace("@EXPORT@", &format!("{:?}", f.name.as_bytes()))
            .replace("@ARG_A@", &format!("{:?}", a.as_bytes()))
            .replace("@ARG_B@", &format!("{:?}", b.as_bytes()))
            .replace("@HASH@", if hash { "true" } else { "false" })
            .replace("@TYPE@", ty)
            .replace("@RESULT@", result)
            .replace("@GUARD@", guard)
            .replace("@SCOPE@", scope)
            .replace("@INPUTS@", inputs),
    )
}
