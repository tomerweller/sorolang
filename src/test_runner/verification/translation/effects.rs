//! Witnesses for effectful entries. Only serialize typed
//! operands here: the import table and all instruction bytes come from Lean.
use super::{Contract, Expr, Func, Kind};
use crate::ir::{Op, byte_length};
use crate::syntax::{Stmt, valid_symbol};
use std::fmt::Write;

fn small(s: &str) -> bool {
    !s.is_empty() && s.len() <= 9 && valid_symbol(s)
}

struct Entry<'a> {
    words: std::collections::BTreeMap<String, usize>,
    contract: &'a Contract,
    f: &'a Func,
    locals: std::collections::BTreeMap<String, usize>,
    helpers: Vec<&'static str>,
}

impl Entry<'_> {
    fn principal(&self, e: &Expr) -> bool {
        e.kind() == Kind::Value
            && self
                .f
                .params
                .first()
                .is_some_and(|p| p.1 == "Address" && e.op == p.0)
    }

    fn number(&self, e: &Expr) -> Option<String> {
        if e.kind() != Kind::Value || e.ty().as_str() != "u32" {
            return None;
        }
        if let Some(i) = self.locals.get(&e.op) {
            return Some(format!("(.slot {i})"));
        }
        Some(format!("(.lit ⟨{}, by decide⟩)", e.op.parse::<u32>().ok()?))
    }

    fn value(&self, e: &Expr) -> Option<String> {
        if self.principal(e) {
            return Some(".who".into());
        }
        if e.kind() == Kind::Value
            && self.f.params.iter().any(|p| e.op == p.0)
            && e.ty().as_str() == "Bytes32"
        {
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
            "(Cell.mk \"{}\" {} {} {})",
            st.key.trim_start_matches('#'),
            st.class,
            !indices.is_empty(),
            st.key.starts_with('#')
        ))
    }

    fn term(&self, e: &Expr, next: &mut usize) -> Option<String> {
        // A byte expression is straight-line. Ledger reads, branches and
        // private calls may feed it through an earlier saved binding.
        fn shape(e: &Expr) -> (bool, bool) {
            let Some(info) = &e.info else {
                return (false, false);
            };
            let bytes = matches!(
                info.kind,
                Kind::Builtin(crate::ir::Op::ByteAt | crate::ir::Op::Len)
            );
            let straight = bytes || matches!(info.kind, Kind::Value | Kind::Checked);
            e.args
                .iter()
                .map(shape)
                .fold((bytes, straight), |(a, b), (c, d)| (a || c, b && d))
        }
        if self.f.params.first().is_some_and(|(_, ty)| ty == "Bytes") && shape(e) == (true, false) {
            return None;
        }
        self.term_inner(e, next)
    }

    fn term_inner(&self, e: &Expr, next: &mut usize) -> Option<String> {
        if e.ty().as_str() != "u32" {
            return None;
        }
        match (e.kind(), e.args.as_slice()) {
            (Kind::Builtin(op), [data, rest @ ..])
                if data.kind() == Kind::Value
                    && self
                        .f
                        .params
                        .first()
                        .is_some_and(|(name, ty)| ty == "Bytes" && *name == data.op) =>
            {
                match (op, rest) {
                    (crate::ir::Op::Len, []) => Some(".byteLength".into()),
                    (crate::ir::Op::ByteAt, [index]) => {
                        Some(format!("(.byteAt {})", self.term_inner(index, next)?))
                    }
                    _ => None,
                }
            }
            (Kind::Value, []) => Some(format!("(.num {})", self.number(e)?)),
            (Kind::LocalCall, [arg]) => {
                let (i, f) = self
                    .contract
                    .functions
                    .iter()
                    .enumerate()
                    .find(|(_, f)| e.op.get(1..) == Some(f.name.as_str()))?;
                let [s] = f.body.as_slice() else { return None };
                let [ret] = s.args.as_slice() else {
                    return None;
                };
                if s.op != "return" || f.params.len() != 1 {
                    return None;
                }
                let mut reader = Entry {
                    words: Default::default(),
                    contract: self.contract,
                    f,
                    locals: Default::default(),
                    helpers: self.helpers.clone(),
                };
                if f.params[0].1 == "u32" {
                    reader.locals.insert(f.params[0].0.clone(), 0);
                    let x = self.term(arg, next)?;
                    let body = reader.term(ret, &mut 1)?;
                    return Some(format!("(.unary {i} {x} {body})"));
                }
                if !self.principal(arg) || ret.kind() != Kind::Default {
                    return None;
                }
                let [target, default] = ret.args.as_slice() else {
                    return None;
                };
                let k = reader.cell(target.op.trim_start_matches('#'), &target.args)?;
                let n = default.op.parse::<u32>().ok()?;
                Some(format!("(.reader {i} {k} ⟨{n}, by decide⟩)"))
            }
            (Kind::Default, [target, default]) => {
                let cell = self.cell(target.op.trim_start_matches('#'), &target.args)?;
                *next += 2;
                Some(format!("(.readOr {cell} {})", self.term(default, next)?))
            }
            (Kind::Require, [target]) => {
                let cell = self.cell(target.op.trim_start_matches('#'), &target.args)?;
                *next += 2;
                Some(format!(
                    "(.readOr {cell} (.abort {}))",
                    self.failure(&e.op)?
                ))
            }
            (Kind::Branch, [test, yes, no]) => {
                let [a, b] = test.args.as_slice() else {
                    return None;
                };
                let cmp = super::comparison(test)?;
                let a = self.term(a, next)?;
                let b = self.term(b, next)?;
                let yes = self.term(yes, next)?;
                let no = self.term(no, next)?;
                Some(format!("(.branch {cmp} {a} {b} {yes} {no})"))
            }
            (Kind::Checked, [a, b]) => {
                let l = self.term_inner(a, next)?;
                let r = self.term_inner(b, next)?;
                let op = super::arithmetic(e)?;
                *next += usize::from(!self.helpers.contains(&op));
                Some(format!("(.bin {op} {l} {r})"))
            }
            _ => None,
        }
    }

    fn failure(&self, name: &str) -> Option<String> {
        if name == "trap" {
            Some("none".into())
        } else {
            Some(format!("(some {})", self.contract.errors.get(name)?))
        }
    }

    fn effect(&self, stmt: &Stmt) -> Option<String> {
        let name = stmt.name.as_str();
        match (stmt.op.as_str(), stmt.args.as_slice()) {
            ("check", [test]) => {
                let [a, b] = test.args.as_slice() else {
                    return None;
                };
                let err = self.failure(name)?;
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
            ("write", [v]) if self.principal(v) => {
                Some(format!(".writeAddress {}", self.cell(name, &[])?))
            }
            ("write", [v]) if v.kind() == Kind::Value && v.ty().as_str() == "i32" => {
                let bits = v.op.trim_end_matches("i32").parse::<i32>().ok()? as u32;
                Some(format!(
                    ".writeI32 {} ⟨{bits}, by decide⟩",
                    self.cell(name, &[])?
                ))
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

    fn forward(&self) -> Option<(String, String, bool)> {
        let [auth, invoke, tail @ ..] = self.f.body.as_slice() else {
            return None;
        };
        let [owner] = auth.args.as_slice() else {
            return None;
        };
        let [cell] = owner.args.as_slice() else {
            return None;
        };
        let [call] = invoke.args.as_slice() else {
            return None;
        };
        let [to, hash, operator] = call.args.as_slice() else {
            return None;
        };
        if auth.op != "auth"
            || auth.name == "scoped"
            || owner.kind() != Kind::Require
            || invoke.op != "do"
            || call.kind() != Kind::Call
            || self.contract.interfaces.get(&call.op)?.output != "void"
            || self.f.output != "void"
            || !self
                .f
                .params
                .iter()
                .take(3)
                .map(|p| p.1.as_str())
                .eq(["Address", "Address", "Bytes32"])
            || [to, operator, hash]
                .iter()
                .zip(&self.f.params)
                .any(|(e, p)| e.op != p.0)
        {
            return None;
        }
        let (interface, method) = call.op.split_once('.')?;
        if !valid_symbol(interface) || !small(method) {
            return None;
        }
        let k = self.cell(cell.op.trim_start_matches('#'), &cell.args)?;
        let err = self.failure(&owner.op)?;
        let migration = match tail {
            [] if self.f.params.len() == 3 => "none".into(),
            [bind, check] if self.f.params.len() == 4 && self.f.params[3].1 == "Vec<Val>" => {
                let [dynamic] = bind.args.as_slice() else {
                    return None;
                };
                let [target, symbol, data] = dynamic.args.as_slice() else {
                    return None;
                };
                let [eq] = check.args.as_slice() else {
                    return None;
                };
                let [result, unit] = eq.args.as_slice() else {
                    return None;
                };
                let name = symbol.op.strip_prefix('\'')?.strip_suffix('\'')?;
                if bind.op != "let"
                    || dynamic.kind() != Kind::Builtin(Op::Invoke)
                    || target.op != to.op
                    || !small(name)
                    || data.op != self.f.params[3].0
                    || check.op != "check"
                    || check.name != "trap"
                    || eq.op != "=="
                    || result.op != bind.name
                    || unit.kind() != Kind::Builtin(Op::VoidVal)
                {
                    return None;
                }
                format!("(some \"{name}\")")
            }
            _ => return None,
        };
        let hook = call.op.replace('_', "ₘ").replace('.', "_");
        let dispatch = format!(
            r#"ordinary (← dispatch ("call:{interface}." ++ method)
      [.text "Address" p.who,.bytes "Bytes" p.hash,.text "Address" p.operator]
      (fun st => st.hooks.call_{hook} st.toHostState p.who p.hash p.operator))"#
        );
        Some((
            format!(".forward {k} {err} \"{method}\" {migration}"),
            dispatch,
            !tail.is_empty(),
        ))
    }

    fn key_write(&self) -> Option<String> {
        let [(arg, ty)] = self.f.params.as_slice() else {
            return None;
        };
        byte_length(ty)?;
        let (write, checks) = self.f.body.split_last()?;
        let [value] = write.args.as_slice() else {
            return None;
        };
        if write.op != "write" || value.op != *arg || value.kind() != Kind::Value {
            return None;
        }
        let fresh = match checks {
            [] => false,
            [check] if check.op == "check" && check.name == "trap" => {
                let [not] = check.args.as_slice() else {
                    return None;
                };
                let [present] = not.args.as_slice() else {
                    return None;
                };
                let [target] = present.args.as_slice() else {
                    return None;
                };
                if not.op != "!"
                    || present.kind() != Kind::Builtin(Op::Present)
                    || target.op.trim_start_matches('#') != write.name
                {
                    return None;
                }
                true
            }
            _ => return None,
        };
        Some(format!(
            "(.storeBytes {} {fresh} .done)",
            self.cell(&write.name, &[])?
        ))
    }

    fn verification(&self) -> Option<(&'static str, String)> {
        let [(payload, t), (signature, s), (_, v)] = self.f.params.as_slice() else {
            return None;
        };
        let [stmt] = self.f.body.as_slice() else {
            return None;
        };
        let [call] = stmt.args.as_slice() else {
            return None;
        };
        if !matches!(stmt.op.as_str(), "do" | "discard")
            || t != "Bytes32"
            || v != "Vec<Val>"
            || self.f.output != "void"
        {
            return None;
        }
        let [key, msg, sig, context @ ..] = call.args.as_slice() else {
            return None;
        };
        let [target] = key.args.as_slice() else {
            return None;
        };
        if key.kind() != Kind::Require
            || key.op != "trap"
            || msg.op != *payload
            || sig.op != *signature
        {
            return None;
        }
        let scheme = match (call.kind(), s.as_str(), context) {
            (Kind::Builtin(Op::VerifyEd25519), "Bytes64", []) => "ed25519",
            (Kind::Builtin(Op::VerifyMlDsa65), "Bytes3309", [e])
                if e.kind() == Kind::Builtin(Op::EmptyBytes) =>
            {
                "mlDsa65"
            }
            _ => return None,
        };
        Some((
            scheme,
            self.cell(target.op.trim_start_matches('#'), &target.args)?,
        ))
    }

    fn negative_call(stmt: &Stmt) -> Option<&Expr> {
        let [not] = stmt.args.as_slice() else {
            return None;
        };
        let [call] = not.args.as_slice() else {
            return None;
        };
        (stmt.op == "check" && not.op == "!" && call.kind() == Kind::Call).then_some(call)
    }

    fn slice(&self, e: &Expr) -> Option<(u32, u32)> {
        let [input, lo, hi] = e.args.as_slice() else {
            return None;
        };
        let (name, ty) = self.f.params.first()?;
        if e.kind() != Kind::Builtin(Op::Slice)
            || input.kind() != Kind::Value
            || &input.op != name
            || ty != "Bytes"
        {
            return None;
        }
        Some((lo.op.parse().ok()?, hi.op.parse().ok()?))
    }

    fn flow(&mut self, body: &mut &[Stmt], next: &mut usize) -> Option<String> {
        let mut parts = vec![];
        let mut effects = vec![];
        let mut tail = ".done".to_string();
        while let Some((s, rest)) = body.split_first() {
            if matches!(s.op.as_str(), "$else" | "$end") {
                break;
            }
            *body = rest;
            if let Some(call) = Self::negative_call(s) {
                let [dest] = call.args.as_slice() else {
                    return None;
                };
                let [cell] = dest.args.as_slice() else {
                    return None;
                };
                if dest.kind() != Kind::Require || dest.op != "trap" {
                    return None;
                }
                let (_, method) = call.op.split_once('.')?;
                let k = self.cell(cell.op.trim_start_matches('#'), &cell.args)?;
                if !effects.is_empty() {
                    parts.push(format!(".actions [{}]", effects.join(", ")));
                    effects.clear();
                }
                parts.push(format!(
                    ".rejectChild {k} \"{method}\" {}",
                    self.failure(&s.name)?
                ));
                *next += 3;
                continue;
            }
            if s.op == "write" && self.contract.storage.get(&s.name)?.ty == "bool" {
                let [v] = s.args.as_slice() else { return None };
                if v.kind() != Kind::Value
                    || !self
                        .f
                        .params
                        .first()
                        .is_some_and(|(n, t)| *n == v.op && t == "bool")
                {
                    return None;
                }
                if !effects.is_empty() {
                    parts.push(format!(".actions [{}]", effects.join(", ")));
                    effects.clear();
                }
                parts.push(format!(".boolWrite {}", self.cell(&s.name, &[])?));
                continue;
            }
            let computed = s.op == "check"
                && s.args
                    .first()?
                    .args
                    .iter()
                    .any(|e| self.number(e).is_none());
            if !computed && !matches!(s.op.as_str(), "let" | "$if" | "return") {
                effects.push(self.effect(s)?);
                continue;
            }
            if !effects.is_empty() {
                parts.push(format!(".actions [{}]", effects.join(", ")));
                effects.clear();
            }
            let [e] = s.args.as_slice() else { return None };
            match s.op.as_str() {
                "check" => {
                    let [a, b] = e.args.as_slice() else {
                        return None;
                    };
                    let cmp = super::comparison(e)?;
                    let err = self.failure(&s.name)?;
                    let a = self.term(a, next)?;
                    let b = self.term(b, next)?;
                    parts.push(format!(".check {cmp} {err} {a} {b}"));
                }
                "let" if e.kind() == Kind::Builtin(Op::FromBe) => {
                    let [slice] = e.args.as_slice() else {
                        return None;
                    };
                    let (lo, hi) = self.slice(slice)?;
                    parts.push(format!(".word {next} {lo} {hi}"));
                    self.words.insert(s.name.clone(), *next);
                    *next += 1;
                }
                "let" if e.kind() == Kind::Require && e.ty().as_str() == "Address" => {
                    let [target] = e.args.as_slice() else {
                        return None;
                    };
                    let (auth, rest) = body.split_first()?;
                    let [who] = auth.args.as_slice() else {
                        return None;
                    };
                    if auth.op != "auth"
                        || auth.name == "scoped"
                        || who.kind() != Kind::Value
                        || who.op != s.name
                    {
                        return None;
                    }
                    let k = self.cell(target.op.trim_start_matches('#'), &target.args)?;
                    *next += 3;
                    *body = rest;
                    let mut dest = "none".to_owned();
                    if let Some((write, remaining)) = rest.split_first()
                        && write.op == "write"
                        && let [rhs] = write.args.as_slice()
                        && rhs.kind() == Kind::Default
                        && let [cell, fallback] = rhs.args.as_slice()
                        && cell.op.trim_start_matches('#') == write.name
                        && fallback.kind() == Kind::Value
                        && fallback.op == s.name
                    {
                        dest = format!("(some {})", self.cell(&write.name, &cell.args)?);
                        *next += 2;
                        *body = remaining;
                    }
                    parts.push(format!(".authStored {k} {} {dest}", self.failure(&e.op)?));
                }
                "let" => {
                    let t = self.term(e, next)?;
                    parts.push(format!(".save {next} {t}"));
                    self.locals.insert(s.name.clone(), *next);
                    *next += 1;
                }
                "$if" => {
                    let cmp = super::comparison(e)?;
                    let [a, b] = e.args.as_slice() else {
                        return None;
                    };
                    let a = self.term(a, next)?;
                    let b = self.term(b, next)?;
                    let outer = self.locals.clone();
                    let outer_words = self.words.clone();
                    let yes = self.flow(body, next)?;
                    self.locals.clone_from(&outer);
                    self.words.clone_from(&outer_words);
                    let has_else = body.first()?.op == "$else";
                    let no = if has_else {
                        *body = &body[1..];
                        self.flow(body, next)?
                    } else {
                        ".done".into()
                    };
                    self.locals = outer;
                    self.words = outer_words;
                    if body.first()?.op != "$end" {
                        return None;
                    }
                    *body = &body[1..];
                    parts.push(format!(".branch {cmp} {a} {b} {has_else} {yes} {no}"));
                }
                _ => {
                    if self.f.output != "u32" {
                        return None;
                    }
                    tail = format!("(.early {})", self.term(e, next)?);
                    break;
                }
            }
        }
        if !effects.is_empty() {
            parts.push(format!(".actions [{}]", effects.join(", ")));
        }
        Some(
            parts
                .into_iter()
                .rev()
                .fold(tail, |tail, part| format!("({part} {tail})")),
        )
    }

    fn exit(&self, ret: &Expr, child: &mut String) -> Option<String> {
        let (ret, mode) = match (ret.kind(), ret.args.as_slice()) {
            (Kind::Builtin(Op::Concat), [head, tail]) if self.f.output == "Bytes" => {
                let (lo, hi) = self.slice(head)?;
                let [sum] = tail.args.as_slice() else {
                    return None;
                };
                let [x, y] = sum.args.as_slice() else {
                    return None;
                };
                if tail.kind() != Kind::Builtin(Op::ToBe)
                    || sum.kind() != Kind::Builtin(Op::WrappingAdd)
                    || x.kind() != Kind::Value
                    || y.kind() != Kind::Value
                {
                    return None;
                }
                return Some(format!(
                    ".concatSum {lo} {hi} {} {}",
                    self.words.get(&x.op)?,
                    self.words.get(&y.op)?
                ));
            }
            (Kind::Default, [target, d]) if self.f.output == "bool" && d.kind() == Kind::Value => {
                let cell = self.cell(target.op.trim_start_matches('#'), &target.args)?;
                return Some(format!(".boolRead {cell} {}", d.op.parse::<bool>().ok()?));
            }
            (Kind::Builtin(crate::ir::Op::IsSome), [call]) if call.kind() == Kind::TryCall => {
                (call, "childSucceeded")
            }
            (Kind::TryCall, _) => (ret, "optionalChild"),
            (Kind::Call, _) => (ret, "child"),
            _ => return Some(format!(".result {}", self.term(ret, &mut 0)?)),
        };
        if self.contract.interfaces.get(&ret.op)?.output != "u32" {
            return None;
        }
        match (ret.kind(), ret.args.as_slice()) {
            (Kind::Call | Kind::TryCall, [to, vs @ ..]) if self.principal(to) => {
                let (interface, method) = ret.op.split_once('.')?;
                if !valid_symbol(interface) || !small(method) {
                    return None;
                }
                let hook = ret.op.replace('_', "ₘ").replace('.', "_");
                let nums = vs
                    .iter()
                    .map(|v| self.number(v))
                    .collect::<Option<Vec<_>>>()?
                    .join(", ");
                let xs = (0..vs.len()).map(|i| format!("x{i}")).collect::<Vec<_>>();
                let pattern = xs.join(", ");
                let args = xs.join(" ");
                *child = format!(
                    r#"do
      if method != "{method}" then throw .decode
      let values := args.map (number p)
      let [{pattern}] := values | throw .decode
      dispatch (kind ++ "{interface}.{method}") (.text "Address" p.who :: values.map (.number "u32" ·))
        (fun s => s.hooks.call_{hook} s.toHostState p.who {args})"#
                );
                Some(format!(".{mode} \"{method}\" [{nums}]"))
            }
            _ => None,
        }
    }
}

pub(super) fn witness(c: &Contract, wasm: &[u8]) -> Option<String> {
    if c.functions.is_empty()
        || !valid_symbol(&c.name)
        || c.docs
            .keys()
            .any(|k| !(k.starts_with("event ") || k.starts_with("fn ") && !k.contains('.')))
        || !c.modules.is_empty()
    {
        return None;
    }
    let mut lookup = String::new();
    let mut mirror = String::new();
    let mut flag_lookup = String::new();
    let mut flag_mirror = String::new();
    let mut address_lookup = String::new();
    let mut address_mirror = String::new();
    let mut key_lookup = String::new();
    let mut key_mirror = String::new();
    let mut errors = Vec::new();
    let mut events = Vec::new();
    for (name, event) in &c.events {
        let [(field, ty)] = event.fields.as_slice() else {
            return None;
        };
        if event.format != crate::syntax::EventFormat::Single
            || event.topics != 0
            || ty != "u32"
            || !event.prefix.iter().all(|p| small(p))
        {
            return None;
        }
        let prefixes = event
            .prefix
            .iter()
            .map(|p| p.as_bytes())
            .collect::<Vec<_>>();
        events.push(format!(
            "⟨{:?}, {prefixes:?}, {:?}, {:?}, {:?}⟩",
            name.as_bytes(),
            field.as_bytes(),
            c.doc(&format!("event {name}")).to_vec(),
            c.doc(&format!("event {name}.{field}")).to_vec()
        ));
    }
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
            || !(small(&st.key)
                || st.key.strip_prefix('#').is_some_and(small)
                    && st.indices.is_empty()
                    && st.ty != "bool")
            || !(st.ty == "u32"
                || (matches!(st.ty.as_str(), "bool" | "i32" | "Address")
                    || byte_length(&st.ty).is_some())
                    && st.indices.is_empty())
            || !(st.indices.is_empty() || st.indices == ["Address"])
        {
            return None;
        }
        let cond = format!(
            "if k.name = \"{}\" ∧ k.durability = {} then ",
            st.key, st.class
        );
        if byte_length(&st.ty).is_some() {
            write!(key_lookup, "{cond}s.s_{name} else ").ok()?;
            write!(key_mirror, "{cond}{{s with s_{name} := some p.data}} else ").ok()?;
        } else if st.ty == "Address" {
            write!(address_lookup, "{cond}s.s_{name} else ").ok()?;
            write!(address_mirror, "{cond}{{s with s_{name} := some v}} else ").ok()?;
        } else if st.ty == "bool" {
            write!(flag_lookup, "{cond}s.s_{name} else ").ok()?;
            write!(
                flag_mirror,
                "{cond}{{s with s_{name} := some p.flag}} else "
            )
            .ok()?;
        } else if st.indices.is_empty() {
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
    fn collect(e: &Expr, ops: &mut Vec<&'static str>) {
        for a in &e.args {
            collect(a, ops);
        }
        if e.info
            .as_ref()
            .is_some_and(|info| info.kind == Kind::Checked)
            && let Some(op) = super::arithmetic(e)
        {
            ops.push(op);
        }
    }
    let mut ops = Vec::new();
    let mut bool_methods = std::collections::BTreeMap::new();
    for s in c.functions.iter().flat_map(|f| &f.body) {
        if let Some(call) = Entry::negative_call(s) {
            let (interface, method) = call.op.split_once('.')?;
            if !valid_symbol(interface)
                || !small(method)
                || c.interfaces.get(&call.op)?.output != "bool"
                || bool_methods
                    .insert(method, call.op.as_str())
                    .is_some_and(|other| other != call.op)
            {
                return None;
            }
        }
        if matches!(s.op.as_str(), "let" | "return" | "$if" | "check") {
            for e in &s.args {
                collect(e, &mut ops);
            }
        }
    }
    let helpers = super::shared_ops(&ops);
    let mut bool_child = String::new();
    for (method, name) in bool_methods {
        let hook = name.replace('_', "ₘ").replace('.', "_");
        write!(bool_child,r#"if method = "{method}" then dispatch "call:{name}" [.text "Address" target] (fun s => s.hooks.call_{hook} s.toHostState target) else "#).ok()?;
    }
    let (header, rest) =
        include_str!("../../../../lean/HostCertificate.lean.in").split_once("@BEGIN_ENTRY@")?;
    let (template, footer) = rest.split_once("@END_ENTRY@")?;
    let mut definitions = String::new();
    let mut proofs = String::new();
    let mut entries = vec![];
    let mut claims = vec![];
    let mut evidence = vec![];
    for (i, f) in c.functions.iter().enumerate() {
        let text = function(c, f, &helpers, template)?.replace("@INDEX@", &i.to_string());
        let (descriptor, proof) = text.split_once("@BEGIN_PROOF@")?;
        definitions.push_str(descriptor);
        proofs.push_str(proof);
        entries.push(format!("Export{i}.descriptor"));
        claims.push(format!("Export{i}.Agrees"));
        evidence.push(format!("Export{i}.agrees"));
    }
    writeln!(
        definitions,
        "def entries : List WasmHost.Entry := [{}]",
        entries.join(", ")
    )
    .ok()?;
    Some(
        format!("{header}{definitions}{proofs}{footer}")
            .replace("@CONTRACT@", &c.name)
            .replace(
                "@UNFOLD@",
                &c.functions
                    .iter()
                    .map(|f| {
                        if f.public {
                            format!("entry_{}, f_{}", f.name, f.name)
                        } else {
                            format!("f_{}", f.name)
                        }
                    })
                    .collect::<Vec<_>>()
                    .join(", "),
            )
            .replace("@LOOKUP@", &lookup)
            .replace("@MIRROR@", &mirror)
            .replace("@FLAG_LOOKUP@", &flag_lookup)
            .replace("@FLAG_MIRROR@", &flag_mirror)
            .replace("@ADDRESS_LOOKUP@", &address_lookup)
            .replace("@ADDRESS_MIRROR@", &address_mirror)
            .replace("@KEY_LOOKUP@", &key_lookup)
            .replace("@KEY_MIRROR@", &key_mirror)
            .replace("@BOOL_CHILD@", &bool_child)
            .replace("@FAILURE@", &failure)
            .replace("@ERRORS@", &format!("[{}]", errors.join(", ")))
            .replace("@EVENTS@", &format!("[{}]", events.join(", ")))
            .replace("@BYTES@", &format!("{wasm:?}"))
            .replace("@HELPERS@", &format!("[{}]", helpers.join(", ")))
            .replace("@COUNT@", &entries.len().to_string())
            .replace("@CLAIMS@", &claims.join(" ∧ "))
            .replace("@PROOFS@", &evidence.join(", ")),
    )
}

fn function(c: &Contract, f: &Func, helpers: &[&'static str], template: &str) -> Option<String> {
    if f.imported || !valid_symbol(&f.name) {
        return None;
    }
    let mut entry = Entry {
        words: Default::default(),
        contract: c,
        f,
        locals: Default::default(),
        helpers: helpers.to_vec(),
    };
    let mut binders = Vec::new();
    let mut args = Vec::new();
    let mut guards = Vec::new();
    let mut scope = Vec::new();
    let mut locals = String::new();
    let mut who = "\"\"";
    let mut hash = "[]";
    let mut data = "[]";
    let mut flag = "false";
    let mut params = Vec::new();
    let verification = entry.verification();
    let forward = entry.forward();
    let key_write = entry.key_write();
    let deploy = f.output == "Address"
        && f.params
            .iter()
            .map(|p| p.1.as_str())
            .eq(["Bytes32", "Bytes32", "Vec<Val>"]);
    for (i, (name, ty)) in f.params.iter().enumerate() {
        let x = format!("x{i}");
        let fixed;
        let (t, abi) = match (i, ty.as_str()) {
            (0, "bool") => {
                flag = "x0";
                scope.push(format!(".boolean {x}"));
                ("Bool", ".boolean")
            }
            (0, "Bytes") => {
                data = "x0";
                scope.push(format!(".bytes \"Bytes\" {x}"));
                ("Soro.Bytes", ".bytes")
            }
            (0, "Address") => {
                who = "x0";
                scope.push(format!(".text \"Address\" {x}"));
                ("Address", ".address")
            }
            (1, "Address") if forward.is_some() => {
                scope.push(format!(".text \"Address\" {x}"));
                ("Address", ".address")
            }
            (2, "Bytes32") if forward.is_some() => {
                hash = "x2";
                guards.push(format!("if {x}.length != 32 then throw .decode"));
                scope.push(format!(".bytes \"Bytes\" {x}"));
                ("Soro.Bytes", ".fixed 32")
            }
            (3, "Vec<Val>") if forward.is_some() => {
                scope.push(format!(".vector ({x}.map (fun item => item))"));
                ("List Val", ".values")
            }
            (0 | 1, _)
                if (verification.is_some() || key_write.is_some()) && byte_length(ty).is_some() =>
            {
                let size = byte_length(ty)?;
                if key_write.is_some() {
                    data = "x0"
                } else {
                    hash = "x0"
                }
                guards.push(format!("if {x}.length != {size} then throw .decode"));
                scope.push(format!(".bytes \"Bytes\" {x}"));
                fixed = format!(".fixed {size}");
                ("Soro.Bytes", fixed.as_str())
            }
            (0 | 1, "Bytes32") if i == 1 || f.params.len() == 1 || deploy => {
                hash = if i == 0 || deploy { "x0" } else { "x1" };
                guards.push(format!("if {x}.length != 32 then throw .decode"));
                scope.push(format!(".bytes \"Bytes\" {x}"));
                ("Soro.Bytes", ".fixed 32")
            }
            (2, "Vec<Val>") if deploy || verification.is_some() => {
                scope.push(format!(".vector ({x}.map (fun item => item))"));
                ("List Val", ".values")
            }
            (_, "u32") => {
                guards.push(format!("if !(inRange 32 false {x}) then throw .decode"));
                scope.push(format!(".number \"u32\" {x}"));
                write!(locals, "if i = {i} then {x} else ").ok()?;
                entry.locals.insert(name.clone(), i);
                ("Int", ".u32")
            }
            _ => return None,
        };
        binders.push(format!("({x} : {t})"));
        params.push(format!("({:?},{abi})", name.as_bytes()));
        args.push(x);
    }
    let mut next = f.params.len();
    let mut body = f.body.as_slice();
    let mut child = "throw .decode".to_string();
    let (ret, result, early) = match f.output.as_str() {
        "void" => (None, "Unit", "(fun _ => throw .decode)"),
        "u32" if body.last()?.op == "$end" => (None, "Int", "pure"),
        "u32" | "Option<u32>" | "bool" | "Address" | "Bytes" => {
            let (last, stmts) = body.split_last()?;
            let [ret] = last.args.as_slice() else {
                return None;
            };
            if last.op != "return" {
                return None;
            }
            body = stmts;
            match f.output.as_str() {
                "u32" => (Some(ret), "Int", "pure"),
                "Bytes" if ret.kind() == Kind::Builtin(Op::Concat) => {
                    (Some(ret), "Soro.Bytes", "(fun _ => throw .decode)")
                }
                "Bytes" => return None,
                "Address" if deploy => (Some(ret), "Address", "(fun _ => throw .decode)"),
                "Address" => return None,
                "Option<u32>" => (Some(ret), "(Option Int)", "(fun _ => throw .decode)"),
                _ => (Some(ret), "Bool", "(fun _ => throw .decode)"),
            }
        }
        _ => return None,
    };
    let flow = if let Some(write) = key_write {
        body = &[];
        write
    } else if verification.is_some() || forward.is_some() {
        body = &[];
        ".done".into()
    } else {
        entry.flow(&mut body, &mut next)?
    };
    if !body.is_empty() {
        return None;
    }
    let exit = match ret {
        Some(e) if deploy => {
            let [h, s, v] = e.args.as_slice() else {
                return None;
            };
            if e.kind() != Kind::Builtin(crate::ir::Op::Deploy)
                || v.kind() != Kind::Value
                || v.op != f.params[2].0
            {
                return None;
            }
            let slot = |a: &Expr| {
                (a.kind() == Kind::Value)
                    .then(|| f.params[..2].iter().position(|p| a.op == p.0))
                    .flatten()
            };
            format!(".deploy {} {}", slot(h)?, slot(s)?)
        }
        Some(e) => entry.exit(e, &mut child)?,
        None if let Some((exit, _, _)) = &forward => exit.clone(),
        None if let Some((scheme, k)) = &verification => format!(".verify .{scheme} {k}"),
        None if f.output == "void" => ".unit".into(),
        None => ".unreachableTail".into(),
    };
    let extra = if let Some((_, _, migrate)) = &forward {
        if *migrate {
            "operator := x1, constructorArgs := x3, "
        } else {
            "operator := x1, "
        }
    } else if deploy {
        "salt := x1, constructorArgs := x2, "
    } else if verification.is_some() {
        "signatureBytes := x1, "
    } else {
        ""
    };
    let deployment = if deploy {
        r#"do
    let fixed := fun i : Nat => if i == 0 then p.hash else p.salt
    let args := p.constructorArgs
    ordinary (← dispatch "@host::deploy" [.bytes "Bytes" (fixed h),.bytes "Bytes" (fixed s),.vector (args.map (fun item => item))]
      (fun t => t.hooks.host_host__deploy_Bytes32_Bytes32_Vec_Val_ t.toHostState (fixed h) (fixed s) args))"#
    } else {
        "throw .decode"
    };
    let inputs = format!(
        "{{{extra}flag := {flag}, data := {data}, who := {who}, hash := {hash}, locals := fun i => {locals}0}}"
    );
    let (before, rest) = template.split_once("@BEGIN_PUBLIC@")?;
    let (header, after) = rest.split_once("@END_PUBLIC@")?;
    let (header, prefix) = if f.public {
        (header, "entry")
    } else {
        ("", "f")
    };
    Some(
        format!("{before}{header}{after}")
            .replace("@SOURCE@", &format!("{prefix}_{}", f.name))
            .replace("@PUBLIC@", if f.public { "true" } else { "false" })
            .replace("@FUNCTION@", &f.name)
            .replace("@FLOW@", &flow)
            .replace("@EARLY@", early)
            .replace("@EXIT@", &exit)
            .replace("@CHILD@", &child)
            .replace("@EXPORT@", &format!("{:?}", f.name.as_bytes()))
            .replace(
                "@DOC@",
                &format!("{:?}", c.doc(&format!("fn {}", f.name)).to_vec()),
            )
            .replace("@PARAMS@", &format!("[{}]", params.join(", ")))
            .replace("@DEPLOY@", deployment)
            .replace("@FORWARD@",forward.as_ref().map_or("throw .decode",|(_,call,_)|call.as_str()))
            .replace("@MIGRATE@",if matches!(forward,Some((_,_,true))) {r#"ordinary (← dispatch "@invoke"
        [.text "Address" p.who,.text "Symbol" name,.vector (p.constructorArgs.map (fun item => item))]
        (fun st => st.hooks.host_invoke_Address_Symbol_Vec_Val_ st.toHostState p.who name p.constructorArgs))"#}else{"throw .decode"})
            .replace("@ED_VERIFY@", if matches!(verification,Some(("ed25519",_))) {r#"ordinary (← dispatch "@verify_ed25519" args
        (fun t => t.hooks.host_verify_ed25519_Bytes32_Bytes32_Bytes64 t.toHostState key payload sig))"#} else {"throw .decode"})
            .replace("@ML_VERIFY@", if matches!(verification,Some(("mlDsa65",_))) {r#"ordinary (← dispatch "@verify_ml_dsa_65" (args ++ [.bytes "Bytes" []])
        (fun t => t.hooks.host_verify_ml_dsa_65_Bytes1952_Bytes32_Bytes3309_Bytes t.toHostState key payload sig []))"#} else {"throw .decode"})
            .replace("@BINDERS@", &binders.join(" "))
            .replace("@ARGS@", &args.join(" "))
            .replace("@RESULT@", result)
            .replace("@GUARD@", &guards.join("\n  "))
            .replace("@SCOPE@", &format!("[{}]", scope.join(", ")))
            .replace("@INPUTS@", &inputs),
    )
}
