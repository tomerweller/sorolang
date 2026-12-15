//! Shallow embedding of checked IR. Sequence effects before forming Lean
//! expressions: even an unused argument may change state or abort the call.
mod builtins;
pub(crate) mod checked;
mod codec;
mod host;
pub(crate) mod spec;
mod types;
use crate::ir::Op as B;
use crate::{
    Result,
    ir::{Kind, Typed, option_inner, tuple_fields},
    syntax::*,
};
use std::{collections::BTreeMap, fmt::Write};
use types::ty;

// '$' separates specialized module names and is not legal in user identifiers.
fn id(s: &str) -> String {
    s.replace('$', "ₘ")
}
pub(crate) fn quoted(s: &str) -> String {
    let mut out = String::from("\"");
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if c.is_ascii_control() => write!(out, "\\x{:02x}", c as u32).unwrap(),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
fn typ(e: &Expr) -> &str {
    e.ty()
}
fn tuple_proj(base: &str, i: usize, len: usize) -> String {
    format!(
        "{base}{}{}",
        ".2".repeat(i),
        if i + 1 == len { "" } else { ".1" }
    )
}
fn observe(c: &Contract, t: &str, v: &str) -> String {
    match t {
        "Val" => v.into(),
        "Unit" | "void" => "Val.unit".into(),
        "MuxedAddress" => format!("(Wire.muxed {v})"),
        "Outcome" if c.enums.contains_key(t) => format!("(Receipt.toVal {v})"),
        _ if let Some(parts) = tuple_fields(t) => {
            let fields = parts.collect::<Vec<_>>();
            let xs = fields
                .iter()
                .enumerate()
                .map(|(i, ty)| observe(c, ty, &tuple_proj(v, i, fields.len())))
                .collect::<Vec<_>>();
            format!("(Val.vector [{}])", xs.join(", "))
        }
        "bool" => format!("(Val.boolean {v})"),
        "Symbol" | "Address" => format!("(Val.text \"{t}\" {v})"),
        _ if crate::ir::integer(t) => format!("(Val.number \"{t}\" {v})"),
        "String" => format!("(Val.bytes \"String\" {v})"),
        "Bytes" => format!("(Val.bytes \"Bytes\" {v})"),
        _ if crate::ir::byte_length(t).is_some() => format!("(Val.bytes \"Bytes\" {v})"),
        _ if let Some(inner) = crate::ir::element(t) => format!(
            "(Val.vector ({v}.map (fun item => {})))",
            observe(c, inner, "item")
        ),
        _ if let Some(inner) = option_inner(t) => {
            format!(
                "(match {v} with | none => Val.unit | some item => {})",
                observe(c, inner, "item")
            )
        }
        _ if let Some((k, value)) = crate::ir::map_types(t) => format!(
            "(Val.dict ({v}.map (fun pair => ({}, {}))))",
            observe(c, k, "pair.1"),
            observe(c, value, "pair.2")
        ),
        _ if c.records.contains_key(t)
            || c.schemas.contains_key(t)
            || (c.enums.contains_key(t) && t != "Outcome") =>
        {
            format!("(R_{}.toVal {v})", id(t))
        }
        _ => format!("(observe {} {v})", quoted(t)),
    }
}
fn observations(c: &Contract, args: &[Expr], xs: &[String]) -> String {
    let vs = args
        .iter()
        .zip(xs)
        .map(|(e, x)| observe(c, typ(e), x))
        .collect::<Vec<_>>();
    format!("[{}]", vs.join(", "))
}
fn failure(n: &str) -> String {
    if n == "trap" || n.starts_with('"') {
        ".trap".into()
    } else {
        format!("(.contract .err_{})", id(n))
    }
}

struct Emitter<'a> {
    c: &'a Contract,
    snapshots: std::collections::BTreeSet<String>,
    hooks: BTreeMap<String, String>,
    assumptions: std::collections::BTreeSet<String>,
    lines: Vec<String>,
    next: usize,
}

impl Emitter<'_> {
    // A field under a conditional may be the only part of a stored record
    // consumed by that arm. In particular, migration can replace a legacy
    // map without ever accessing the fields added in the new schema.
    fn conditional_field(e: &Expr, name: &str, conditional: bool) -> bool {
        let kind = e.info.as_ref().map(|info| info.kind);
        if conditional && kind == Some(Kind::Field) && e.args[0].op == name {
            return true;
        }
        e.args.iter().enumerate().any(|(i, arg)| {
            Self::conditional_field(
                arg,
                name,
                conditional || (i > 0 && kind == Some(Kind::Branch)),
            )
        })
    }

    fn snapshot(&mut self, s: &Stmt, rest: &[Stmt]) -> Result<bool> {
        let [req] = s.args.as_slice() else {
            return Ok(false);
        };
        if s.op != "let"
            || req.kind() != Kind::Require
            || !self.c.records.contains_key(typ(req))
            || !rest
                .iter()
                .flat_map(|s| &s.args)
                .any(|e| Self::conditional_field(e, &s.name, false))
            || codec::decoder(self.c, typ(req), "raw", &mut vec![]).is_none()
        {
            return Ok(false);
        }
        let read = &req.args[0];
        let name = read.op.trim_start_matches('#');
        let xs = self.args(&read.args)?;
        let loc = self.location(name, &read.args, &xs);
        self.lines.push(format!(
            "let v_{} : Sum {} Val ← readM (← storageRead {loc} (fun s => (s.s_{} {}).map Sum.inl) false (some (fun raw => if raw.isMap then some (Sum.inr raw) else none))) (throw {})",
            id(&s.name), ty(self.c, typ(req))?, id(name), xs.join(" "), failure(&req.op)
        ));
        self.snapshots.insert(s.name.clone());
        Ok(true)
    }

    fn args(&mut self, args: &[Expr]) -> Result<Vec<String>> {
        args.iter().map(|e| self.expr(e)).collect()
    }
    fn lazy(&mut self, e: &Expr) -> Result<String> {
        let outer = std::mem::take(&mut self.lines);
        let x = self.expr(e)?;
        self.lines.push(format!("pure {x}"));
        let body = std::mem::replace(&mut self.lines, outer);
        Ok(format!("(do {{ {} }})", body.join("; ")))
    }
    fn location(&self, name: &str, args: &[Expr], xs: &[String]) -> String {
        let st = &self.c.storage[name];
        format!(
            "(Location.mk {} {} {})",
            st.class,
            quoted(&st.key),
            observations(self.c, args, xs)
        )
    }
    fn read(&mut self, e: &Expr, presence: bool) -> Result<String> {
        let name = e.op.trim_start_matches('#');
        let xs = self.args(&e.args)?;
        let loc = self.location(name, &e.args, &xs);
        if presence {
            return Ok(format!(
                "(← storageRead {loc} (fun s => (s.s_{} {}).map (fun _ => ())) true (some (fun _ => some ())))",
                id(name),
                xs.join(" ")
            ));
        }
        let t = &self.c.storage[name].ty;
        let decode = codec::decoder(self.c, t, "raw", &mut vec![]).map_or_else(
            || {
                self.assumptions
                    .insert(format!("linked storage decoder required: {name} ({t})"));
                "none".into()
            },
            |d| format!("(some (fun raw => {d}))"),
        );
        Ok(format!(
            "(← storageRead {loc} (fun s => s.s_{} {}) false {decode})",
            id(name),
            xs.join(" ")
        ))
    }
    fn expr(&mut self, e: &Expr) -> Result<String> {
        let t = typ(e);
        let a = &e.args;
        let op = e.op.as_str();
        let kind = e.kind();
        let lean_ty = ty(self.c, t)?;
        use Kind::*;
        let rhs = match kind {
            Value if self.snapshots.contains(op) => {
                let decode = codec::decoder(self.c, t, "raw", &mut vec![])
                    .ok_or_else(|| (e.at, format!("missing snapshot decoder for {t}")))?;
                format!("(← projectRecord v_{} id (fun raw => {decode}))", id(op))
            }
            Field if a[0].kind() == Value && self.snapshots.contains(&a[0].op) => {
                let field = &op[1..];
                let decode = codec::decoder(self.c, t, "item", &mut vec![])
                    .ok_or_else(|| (e.at, format!("missing field decoder for {t}")))?;
                format!(
                    "(← projectRecord v_{} (fun x => x.f_{}) (fun raw => do {{ let fields ← raw.fields; let item ← List.lookup {} fields; {decode} }}))",
                    id(&a[0].op),
                    id(field),
                    quoted(field)
                )
            }
            Fail => format!("(← throw {})", failure(&op[5..])),
            Value => match op {
                "true" | "false" => return Ok(op.into()),
                _ if op.starts_with('-') || op.as_bytes()[0].is_ascii_digit() => {
                    return Ok(format!("({} : Int)", op.trim_end_matches(t)));
                }
                _ if op.starts_with('"') => {
                    return Ok(format!(
                        "(String.toUTF8 {} |>.toList)",
                        quoted(&op[1..op.len() - 1])
                    ));
                }
                _ if op.starts_with('\'') => return Ok(quoted(&op[1..op.len() - 1])),
                _ => return Ok(format!("v_{}", id(op))),
            },
            Default | Require => {
                let read = self.read(&a[0], false)?;
                let fallback = if kind == Default {
                    self.lazy(&a[1])?
                } else {
                    format!("(throw {})", failure(op))
                };
                format!("(← readM {read} {fallback})")
            }
            Builtin(B::Present | B::Optional) => {
                let read = self.read(&a[0], op == "@present")?;
                if op == "@present" {
                    format!("{read}.isSome")
                } else {
                    read
                }
            }
            Logic if op == "!" => format!("(!{})", self.expr(&a[0])?),
            Branch | Logic => {
                let test = self.expr(&a[0])?;
                let yes = if op == "||" {
                    "(pure true)".into()
                } else {
                    self.lazy(&a[1])?
                };
                let no = match op {
                    "&&" => "(pure false)".into(),
                    "||" => self.lazy(&a[1])?,
                    _ => self.lazy(&a[2])?,
                };
                format!("(← chooseM {test} {yes} {no})")
            }
            Match => {
                let scrut = self.expr(&a[0])?;
                let mut cases = String::new();
                for arm in &a[1..] {
                    let mut vars = arm.args[1..]
                        .iter()
                        .map(|b| format!("v_{}", id(&b.op)))
                        .collect::<Vec<_>>();
                    if vars.is_empty()
                        && let Some(Schema::Union(cs)) = self.c.schemas.get(typ(&a[0]))
                    {
                        vars.resize(
                            cs.iter().find(|p| p.0 == arm.op).unwrap().1.len(),
                            "_".into(),
                        );
                    }
                    let tag = if crate::ir::option_inner(typ(&a[0])).is_some() {
                        if arm.op == "Some" && vars.is_empty() {
                            vars.push("_".into());
                        }
                        arm.op.to_lowercase()
                    } else {
                        format!("c_{}", id(&arm.op))
                    };
                    write!(
                        cases,
                        " | .{tag} {} => {}",
                        vars.join(" "),
                        self.lazy(&arm.args[0])?
                    )
                    .unwrap();
                }
                format!("(← (match {scrut} with{cases} : SoroM {lean_ty}))")
            }
            Variant => format!(
                "{lean_ty}.c_{} {}",
                id(&op[1..]),
                self.args(&a[1..])?.join(" ")
            ),
            Builtin(B::Fold | B::Repeat | B::RepeatWhile) => {
                let mut xs = self.args(&a[..2])?;
                if a[0].ty().as_str() == "Bytes" {
                    xs[0] = format!("(({}).map (fun b => Int.ofNat b.toNat))", xs[0]);
                }
                let f = match op {
                    "@fold" => "foldM",
                    "@repeat_while" => "repeatWhile",
                    _ => "repeatSteps",
                };
                xs.extend(a[2..].iter().map(|arg| format!("f_{}", id(&arg.op))));
                format!("(← {f} {})", xs.join(" "))
            }
            Read => return Err((e.at, "bare Lean storage read".into())),
            Checked | Compare | Field | Construct | LocalCall | Call | TryCall | Builtin(_) => {
                let xs = self.args(a)?;
                let args = xs.join(" ");
                match kind {
                    LocalCall => format!("(← f_{} {args})", id(&op[1..])),
                    Field => format!("{args}.f_{}", id(&op[1..])),
                    Construct if op == "@tuple" => format!("({})", xs.join(", ")),
                    Construct => format!("{lean_ty}.mk {args}"),
                    Checked => {
                        let calc = if op == "%" {
                            format!("({} - (← quotient {args}) * {})", xs[0], xs[1])
                        } else if op == "/" {
                            format!("(← quotient {args})")
                        } else {
                            format!("({} {op} {})", xs[0], xs[1])
                        };
                        format!("(← checked {} {} {calc})", &t[1..], t.starts_with('i'))
                    }
                    Compare => self.compare(e, &xs)?,
                    Builtin(op) => self.builtin(op, e, &xs)?,
                    Call | TryCall => self.host(e, &xs)?,
                    _ => unreachable!(),
                }
            }
        };
        let var = format!("tmp{}", self.next);
        self.next += 1;
        self.lines.push(format!("let {var} : {lean_ty} := {rhs}"));
        Ok(var)
    }

    fn statement(&mut self, s: &Stmt) -> Result<()> {
        let a = &s.args;
        let n = &s.name;
        let xs = self.args(a)?;
        let line = match s.op.as_str() {
            "let" => format!("let v_{} := {}", id(n), xs[0]),
            "return" => format!("return {}", xs[0]),
            "do" | "discard" => return Ok(()),
            // Nested do blocks use semicolons. Without braces Lean can parse
            // the rest of the block as part of the failing arm.
            "check" => format!("if !{} then {{ throw {} }}", xs[0], failure(n)),
            "emit" => {
                let last = a.len() - 1;
                format!(
                    "modifyLog {} {}",
                    observations(self.c, &a[..last], &xs),
                    observe(self.c, typ(&a[last]), &xs[last])
                )
            }
            "auth" => {
                let scoped = n == "scoped";
                let args = if scoped {
                    observations(self.c, &a[1..], &xs[1..])
                } else {
                    "(← get).scope".into()
                };
                format!("authorize {} {scoped} {args}", xs[0])
            }
            "extend" => {
                let i = a.len() - 2;
                let ttl = xs[i..].join(" ");
                if n == "instance" && i == 0 {
                    format!("renewInstance {ttl}")
                } else {
                    format!("renew {} {ttl}", self.location(n, &a[..i], &xs))
                }
            }
            "write" | "delete" => {
                let i = self.c.storage[n].indices.len();
                let loc = self.location(n, &a[..i], &xs);
                let field = format!("s_{}", id(n));
                let (value, obs) = if i == a.len() {
                    ("none".into(), "none".into())
                } else {
                    (
                        format!("some {}", xs[i]),
                        format!("(some {})", observe(self.c, typ(&a[i]), &xs[i])),
                    )
                };
                self.lines.push(format!("storageWrite {loc} {obs}"));
                let update = if i == 0 {
                    value
                } else {
                    let vars = (0..i).map(|k| format!("k{k}")).collect::<Vec<_>>();
                    let test = vars
                        .iter()
                        .zip(&xs)
                        .map(|(k, x)| format!("{k} == {x}"))
                        .collect::<Vec<_>>()
                        .join(" && ");
                    let args = vars.join(" ");
                    format!("fun {args} => if {test} then {value} else s.{field} {args}")
                };
                format!("modify fun s => {{s with {field} := {update}}}")
            }
            _ => return Err((s.at, format!("unsupported Lean statement {}", s.op))),
        };
        self.lines.push(line);
        Ok(())
    }

    fn statements(&mut self, body: &mut std::slice::Iter<'_, Stmt>) -> Result<(bool, bool)> {
        let mut returned = false;
        while let Some(s) = body.next() {
            match s.op.as_str() {
                "$else" | "$end" => return Ok((s.op == "$else", returned)),
                "$if" => {
                    let test = self.expr(&s.args[0])?;
                    let scope = self.snapshots.clone();
                    let outer = std::mem::take(&mut self.lines);
                    let start = body.as_slice();
                    let (has_else, yes_ret) = self.statements(body)?;
                    if !yes_ret {
                        self.lines.push("pure ()".into());
                    }
                    let yes = std::mem::take(&mut self.lines).join("; ");
                    self.snapshots.clone_from(&scope);
                    let no_ret = if has_else {
                        self.statements(body)?.1
                    } else {
                        false
                    };
                    if !no_ret {
                        self.lines.push("pure ()".into());
                    }
                    let no = std::mem::replace(&mut self.lines, outer).join("; ");
                    self.snapshots = scope;
                    if start[..start.len() - body.len()]
                        .iter()
                        .any(|s| s.op == "return")
                    {
                        self.lines
                            .push(format!("if {test} then {{ {yes} }} else {{ {no} }}"));
                    } else {
                        self.lines
                            .push(format!("chooseM {test} (do {{ {yes} }}) (do {{ {no} }})"));
                    }
                    if yes_ret && no_ret {
                        returned = true;
                    }
                }
                _ => {
                    if self.snapshot(s, body.as_slice())? {
                        continue;
                    }
                    if s.op == "return" {
                        returned = true;
                    }
                    self.statement(s)?;
                }
            }
        }
        Ok((false, returned))
    }

    fn function(&mut self, f: &Func, out: &mut String) -> Result<()> {
        self.next = 0;
        self.snapshots.clear();
        let name = id(&f.name);
        let ret = ty(self.c, &f.output)?;
        let mut params = String::new();
        let mut vars = vec![];
        let mut scope = vec![];
        for (n, t) in &f.params {
            let v = format!("v_{}", id(n));
            write!(params, " ({v} : {})", ty(self.c, t)?).unwrap();
            scope.push(observe(self.c, t, &v));
            vars.push(v);
        }
        writeln!(out, "\ndef f_{name}{params} : SoroM {ret} := do").unwrap();
        let (_, returned) = self.statements(&mut f.body.iter())?;
        for line in self.lines.drain(..) {
            writeln!(out, "  {line}").unwrap();
        }
        if f.output == "void" && !returned {
            writeln!(out, "  pure ()").unwrap();
        }
        if f.public {
            writeln!(out, "\ndef entry_{name}{params} : SoroM {ret} := do").unwrap();
            for ((_, t), x) in f.params.iter().zip(&vars) {
                if crate::ir::integer(t) {
                    writeln!(
                        out,
                        "  if !(inRange {} {} {x}) then throw .decode",
                        &t[1..],
                        t.starts_with('i')
                    )
                    .unwrap();
                } else if let Some(len) = crate::ir::byte_length(t) {
                    writeln!(out, "  if {x}.length != {len} then throw .decode").unwrap();
                }
            }
            writeln!(
                out,
                "  modify fun s => {{s with entry := {}, scope := [{}], pending := [], active := if s.ancestors.isEmpty then [] else s.active}}\n  f_{name} {}",
                quoted(&f.name),
                scope.join(", "),
                vars.join(" ")
            )
            .unwrap();
        }
        Ok(())
    }
}

pub fn emit(ir: &Typed) -> Result<String> {
    render(ir, false, false)
}
pub fn shared(ir: &Typed) -> Result<String> {
    render(ir, true, false)
}
pub fn assumptions(ir: &Typed) -> Result<String> {
    render(ir, true, true)
}
pub use host::runtime;

fn render(ir: &Typed, shared: bool, report: bool) -> Result<String> {
    let c = &ir.contract;
    let mut gen_lean = Emitter {
        c,
        snapshots: Default::default(),
        hooks: BTreeMap::new(),
        assumptions: Default::default(),
        lines: vec![],
        next: 0,
    };
    let mut body = String::new();
    for name in &ir.order {
        let f = c.functions.iter().find(|f| &f.name == name).unwrap();
        gen_lean.function(f, &mut body)?;
    }
    let ns = format!("Soro_{}", c.name);
    let adapter = gen_lean.adapter()?;
    let mut inventory = format!(
        "{}: protocol 30 logical model; assumes well-formed input and sufficient host resources\n",
        c.name
    );
    inventory.push_str("Authorization: explicit credentials, allow-list or permit policy; signatures on credentials assumed checked\n");
    for item in &gen_lean.assumptions {
        writeln!(inventory, "{item}").unwrap();
    }
    if report {
        return Ok(inventory);
    }
    let mut out = if shared {
        format!(
            "import SoroHost\nopen Soro\nnamespace {ns}\nset_option linter.unusedVariables false\nset_option maxRecDepth 4096\nset_option maxHeartbeats 2000000\n"
        )
    } else {
        host::inline(&ns)
    };
    for item in inventory.lines() {
        writeln!(out, "-- {item}").unwrap();
    }
    types::declarations(c, &mut out)?;
    out.push_str("\nstructure Hooks where\n");
    for (name, sig) in gen_lean.hooks {
        writeln!(out, "  {name} : {sig}").unwrap();
    }
    out.push_str("\nstructure State extends HostState where\n  hooks : Hooks := {}\n");
    for (n, s) in &c.storage {
        let mut sig = String::new();
        for k in &s.indices {
            write!(sig, "{} → ", ty(c, k)?).unwrap();
        }
        let init = if s.indices.is_empty() {
            String::new()
        } else {
            format!("fun {}=> ", "_ ".repeat(s.indices.len()))
        };
        writeln!(
            out,
            "  s_{} : {sig}Option {} := {init}none",
            id(n),
            ty(c, &s.ty)?
        )
        .unwrap();
    }
    out.push('\n');
    out += include_str!("../lean/Operations.lean");
    out += &body;
    out += &adapter;
    spec::declarations(ir, &mut out)?;
    writeln!(out, "\nend {ns}\nopen {ns}").unwrap();
    Ok(out)
}
