use crate::{Result, syntax::*};
use soroban_env_common::{meta, xdr::*};
use std::collections::BTreeMap;
use wasm_encoder::{Instruction as I, ValType::I64, *};

fn ty(name: &str, at: usize) -> Result<ScSpecTypeDef> {
    Ok(match name {
        "u32" => ScSpecTypeDef::U32,
        "bool" => ScSpecTypeDef::Bool,
        "Address" => ScSpecTypeDef::Address,
        _ => return Err((at, format!("unknown type `{name}`"))),
    })
}

fn spec(f: &Func) -> Result<Vec<u8>> {
    let mut inputs = vec![];
    for (n, t) in &f.params {
        inputs.push(ScSpecFunctionInputV0 {
            doc: Default::default(),
            name: n
                .as_str()
                .try_into()
                .map_err(|_| (f.at, "parameter name too long".into()))?,
            type_: ty(t, f.at)?,
        });
    }
    let outputs = if f.output == "void" {
        vec![]
    } else {
        vec![ty(&f.output, f.at)?]
    };
    ScSpecEntry::FunctionV0(ScSpecFunctionV0 {
        doc: Default::default(),
        name: ScSymbol(f.name.as_str().try_into().unwrap()),
        inputs: inputs.try_into().unwrap(),
        outputs: outputs.try_into().unwrap(),
    })
    .to_xdr(Limits::none())
    .map_err(|e| (f.at, e.to_string()))
}

enum Op {
    Wasm(I<'static>),
    LocalCall(u32),
    Host(&'static str),
}

struct Lower<'a> {
    contract: &'a Contract,
    func: &'a Func,
    locals: BTreeMap<String, (u32, String)>,
    slots: u32,
    ops: Vec<Op>,
}

fn expect(actual: &str, want: &str, at: usize) -> Result<()> {
    if actual != want {
        Err((at, format!("expected {want}, found {actual}")))
    } else {
        Ok(())
    }
}

impl Lower<'_> {
    fn host(&mut self, n: &'static str) {
        self.ops.push(Op::Host(n))
    }
    fn effect(&self, at: usize) -> Result<()> {
        if self.func.view {
            Err((at, "effect forbidden in view".into()))
        } else {
            Ok(())
        }
    }
    fn symbol(&mut self, s: &str, at: usize) -> Result<()> {
        let v: soroban_env_common::Val = soroban_env_common::Symbol::try_from_small_str(s)
            .map_err(|_| (at, "expected small symbol".into()))?
            .into();
        self.push(I::I64Const(v.get_payload() as i64));
        Ok(())
    }
    fn key(&mut self, name: &str, args: &[Expr], at: usize) -> Result<()> {
        let st = self
            .contract
            .storage
            .get(name)
            .ok_or((at, format!("unknown storage `{name}`")))?;
        if args.len() != st.indices.len() {
            return Err((at, "storage key arity mismatch".into()));
        }
        if !args.is_empty() {
            self.host("vec_new")
        }
        self.symbol(&st.key, at)?;
        if !args.is_empty() {
            self.host("vec_push_back");
            for (arg, t) in args.iter().zip(&st.indices) {
                self.typed(arg, t)?;
                self.host("vec_push_back");
            }
        }
        Ok(())
    }
    fn push(&mut self, i: I<'static>) {
        self.ops.push(Op::Wasm(i))
    }
    fn seq<const N: usize>(&mut self, is: [I<'static>; N]) {
        for i in is {
            self.push(i)
        }
    }
    fn slot(&mut self) -> u32 {
        self.slots += 1;
        self.slots - 1
    }
    fn trap_if(&mut self) {
        self.seq([I::If(BlockType::Empty), I::Unreachable, I::End])
    }
    fn validate(&mut self, t: &str) {
        match t {
            "u32" => self.seq([I::I32WrapI64, I::I32Const(4), I::I32Ne]),
            "bool" => self.seq([I::I64Const(1), I::I64GtU]),
            "Address" => self.seq([I::I64Const(255), I::I64And, I::I64Const(77), I::I64Ne]),
            _ => unreachable!(),
        }
        self.trap_if()
    }
    fn typed(&mut self, e: &Expr, want: &str) -> Result<()> {
        let got = self.expr(e)?;
        expect(&got, want, e.at)
    }
    fn expr(&mut self, e: &Expr) -> Result<String> {
        let op = e.op.as_str();
        let a = &e.args;
        if op == "??" {
            let target = &a[0];
            let name = target.op.trim_start_matches('#');
            self.key(name, &target.args, target.at)?;
            let st = &self.contract.storage[name];
            let key = self.slot();
            self.seq([I::LocalTee(key), I::I64Const(st.class)]);
            self.host("has_contract_data");
            self.seq([
                I::I32WrapI64,
                I::If(BlockType::Result(I64)),
                I::LocalGet(key),
                I::I64Const(st.class),
            ]);
            self.host("get_contract_data");
            let value = self.slot();
            self.push(I::LocalTee(value));
            self.validate(&st.ty);
            self.seq([I::LocalGet(value), I::Else]);
            self.typed(&a[1], &st.ty)?;
            self.push(I::End);
            return Ok(st.ty.clone());
        }
        if op.starts_with('#') || self.contract.storage.contains_key(op) {
            return Err((e.at, "storage read needs a fallback (`??`)".into()));
        }
        if let Some(name) = op.strip_prefix('@') {
            let (idx, f) = self
                .contract
                .functions
                .iter()
                .enumerate()
                .find(|(_, f)| f.name == name)
                .ok_or((e.at, format!("unknown function `{name}`")))?;
            if self.func.view && !f.view {
                return Err((e.at, "view cannot call a non-view function".into()));
            }
            if a.len() != f.params.len() {
                return Err((e.at, "wrong argument count".into()));
            }
            for (arg, (_, t)) in a.iter().zip(&f.params) {
                self.typed(arg, t)?;
            }
            self.ops.push(Op::LocalCall(idx as u32));
            return Ok(f.output.clone());
        }
        if a.is_empty() {
            if op == "true" || op == "false" {
                self.push(I::I64Const((op == "true") as i64));
                return Ok("bool".into());
            }
            if op.as_bytes()[0].is_ascii_digit() {
                let v = op
                    .replace('_', "")
                    .parse::<u32>()
                    .map_err(|_| (e.at, "invalid u32 literal".into()))?;
                self.push(I::I64Const(((v as i64) << 32) | 4));
                return Ok("u32".into());
            }
            let (i, t) = self
                .locals
                .get(op)
                .cloned()
                .ok_or((e.at, format!("unknown value `{op}`")))?;
            self.push(I::LocalGet(i));
            return Ok(t);
        }
        // Widen both operands before arithmetic. Even MAX * MAX fits in u64.
        for arg in a {
            self.typed(arg, "u32")?;
            self.seq([I::I64Const(32), I::I64ShrU]);
        }
        self.push(match op {
            "+" => I::I64Add,
            "-" => I::I64Sub,
            "*" => I::I64Mul,
            "/" => I::I64DivU,
            _ => return Err((e.at, format!("unsupported operator `{op}`"))),
        });
        let tmp = self.slot();
        self.seq([I::LocalTee(tmp), I::I64Const(u32::MAX as i64), I::I64GtU]);
        self.trap_if();
        self.seq([
            I::LocalGet(tmp),
            I::I64Const(32),
            I::I64Shl,
            I::I64Const(4),
            I::I64Or,
        ]);
        Ok("u32".into())
    }
    fn lower(mut self) -> Result<(u32, Vec<Op>)> {
        let f = self.func;
        for (n, t) in &f.params {
            let i = self.slot();
            self.locals.insert(n.clone(), (i, t.clone()));
            if f.public {
                self.push(I::LocalGet(i));
                self.validate(t);
            }
        }
        let mut done = false;
        for s in &f.body {
            if done {
                return Err((s.at, "unreachable statement".into()));
            }
            match s.op.as_str() {
                "auth" => {
                    self.effect(s.at)?;
                    self.typed(&s.args[0], "Address")?;
                    if s.name == "scoped" {
                        self.host("vec_new");
                        for a in &s.args[1..] {
                            if !self.func.params.iter().any(|(n, _)| n == &a.op)
                                && !a.op.as_bytes()[0].is_ascii_digit()
                            {
                                return Err((
                                    a.at,
                                    "authorization scope requires inputs or literal numbers".into(),
                                ));
                            }
                            self.expr(a)?;
                            self.host("vec_push_back");
                        }
                        self.host("require_auth_for_args");
                    } else {
                        self.host("require_auth")
                    }
                    self.push(I::Drop);
                }
                "write" => {
                    self.effect(s.at)?;
                    let (value, args) = s.args.split_last().unwrap();
                    self.key(&s.name, args, s.at)?;
                    let st = &self.contract.storage[&s.name];
                    self.typed(value, &st.ty)?;
                    self.push(I::I64Const(st.class));
                    self.host("put_contract_data");
                    self.push(I::Drop);
                }
                "let" => {
                    let t = self.expr(&s.args[0])?;
                    let i = self.slot();
                    if self.locals.insert(s.name.clone(), (i, t)).is_some() {
                        return Err((s.at, "duplicate binding".into()));
                    }
                    self.push(I::LocalSet(i));
                }
                "return" => {
                    self.typed(&s.args[0], &f.output)?;
                    done = true;
                }
                _ => unreachable!(),
            }
        }
        if !done {
            if f.output != "void" {
                return Err((f.at, "missing return".into()));
            }
            self.push(I::I64Const(2));
        }
        self.push(I::End);
        Ok((self.slots - f.params.len() as u32, self.ops))
    }
}

pub fn emit(c: &Contract) -> Result<Vec<u8>> {
    let mut module = Module::new();
    let mut types = TypeSection::new();
    let mut functions = FunctionSection::new();
    let mut exports = ExportSection::new();
    let mut code = CodeSection::new();
    let mut specs = vec![];
    for st in c.storage.values() {
        ty(&st.ty, st.at)?;
        for t in &st.indices {
            ty(t, st.at)?;
        }
    }
    let mut bodies = vec![];
    let mut imports = ImportSection::new();
    let mut ids = BTreeMap::new();
    for f in &c.functions {
        let spec = spec(f)?;
        if f.public {
            specs.extend(spec);
        }
        let (slots, ops) = Lower {
            contract: c,
            func: f,
            locals: BTreeMap::new(),
            slots: 0,
            ops: vec![],
        }
        .lower()?;
        for op in &ops {
            if let Op::Host(n) = op {
                ids.entry(*n).or_insert_with(|| {
                    let (module, name, arity) = crate::abi::import(n);
                    let idx = types.len();
                    types.ty().function(vec![I64; arity], [I64]);
                    imports.import(module, name, EntityType::Function(idx));
                    idx
                });
            }
        }
        bodies.push((slots, ops));
    }
    let base = types.len();
    for (f, (slots, ops)) in c.functions.iter().zip(bodies) {
        let idx = types.len();
        if f.public {
            exports.export(&f.name, ExportKind::Func, idx);
        }
        types.ty().function(vec![I64; f.params.len()], [I64]);
        functions.function(idx);
        let mut body = Function::new([(slots, I64)]);
        for op in ops {
            body.instruction(&match op {
                Op::Wasm(i) => i,
                Op::LocalCall(i) => I::Call(base + i),
                Op::Host(n) => I::Call(ids[n]),
            });
        }
        code.function(&body);
    }
    module
        .section(&types)
        .section(&imports)
        .section(&functions)
        .section(&exports)
        .section(&code);
    module.section(&CustomSection {
        name: meta::ENV_META_V0_SECTION_NAME.into(),
        data: meta::XDR.as_slice().into(),
    });
    module.section(&CustomSection {
        name: "contractspecv0".into(),
        data: specs.into(),
    });
    Ok(module.finish())
}
