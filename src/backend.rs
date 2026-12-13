use crate::{Result, syntax::*};
use soroban_env_common::{meta, xdr::*};
use std::collections::BTreeMap;
use wasm_encoder::{Instruction as I, ValType::I64, *};

fn ty(name: &str, at: usize) -> Result<ScSpecTypeDef> {
    Ok(match name {
        "u32" => ScSpecTypeDef::U32,
        "bool" => ScSpecTypeDef::Bool,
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
    for (i, f) in c.functions.iter().enumerate() {
        let spec = spec(f)?;
        if f.public {
            specs.extend(spec);
            exports.export(&f.name, ExportKind::Func, i as u32);
        }
        types.ty().function(vec![I64; f.params.len()], [I64]);
        functions.function(i as u32);
        let (slots, ops) = Lower {
            contract: c,
            func: f,
            locals: BTreeMap::new(),
            slots: 0,
            ops: vec![],
        }
        .lower()?;
        let mut body = Function::new([(slots, I64)]);
        for op in ops {
            body.instruction(&match op {
                Op::Wasm(i) => i,
                Op::LocalCall(i) => I::Call(i),
            });
        }
        code.function(&body);
    }
    module
        .section(&types)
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
