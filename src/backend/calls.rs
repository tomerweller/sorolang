use super::*;

impl Lower<'_> {
    // Evaluate left to right on the operand stack before touching scratch.
    // Nested calls may reuse the same buffer. A single host vector avoids
    // allocating and copying every intermediate prefix of the arguments.
    pub(super) fn call_args(&mut self, args: &[Expr]) -> Result<()> {
        // Short calls still need the incremental vector imports. Keep sharing
        // them rather than adding a memory helper and its instantiation cost.
        if (3..=32).contains(&args.len()) && !self.arithmetic.contains_key("call:short") {
            for arg in args {
                self.expr(arg)?;
            }
            self.ops
                .push(Op::Convert(Conversion::Key(args.len() as u32)));
        } else {
            self.host("vec_new");
            for arg in args {
                self.expr(arg)?;
                self.host("vec_push_back");
            }
        }
        Ok(())
    }

    pub(super) fn invoke(&mut self, e: &Expr, immediate_match: bool) -> Result<()> {
        let f = &self.contract.interfaces[&e.op];
        self.expr(&e.args[0])?;
        self.symbol(&f.name);
        self.call_args(&e.args[1..])?;
        let result = self.slot();
        if e.kind() == crate::ir::Kind::Call {
            self.host("call");
            self.push(I::LocalTee(result));
            self.validate(&f.output);
            self.push(I::LocalGet(result));
            return Ok(());
        }
        // A successful non-void result for a void interface is NOT a failed child.
        self.host("try_call");
        self.push(I::LocalSet(result));
        if f.output != "void" {
            // A failed sub-invocation is None. A successful call with the
            // wrong return type must trap, not silently take the fallback.
            self.seq([
                I::LocalGet(result),
                I::I64Const(255),
                I::I64And,
                I::I64Const(3),
                I::I64Eq,
                I::If(BlockType::Result(I64)),
                I::I64Const(2),
                I::Else,
                I::LocalGet(result),
            ]);
            self.validate(&f.output);
            self.seq([I::LocalGet(result), I::End]);
            return Ok(());
        }
        if !immediate_match {
            self.host("vec_new");
        }
        self.seq([
            I::LocalGet(result),
            I::I64Const(255),
            I::I64And,
            I::I64Const(3),
            I::I64Eq,
            I::If(BlockType::Result(I64)),
            I::LocalGet(result),
            I::I32WrapI64,
            I::I32Const(3),
            I::I32Eq,
            I::If(BlockType::Result(I64)),
        ]);
        let variant = |lower: &mut Self, name: &str| {
            if immediate_match {
                let index = lower.contract.enums["Outcome"]
                    .iter()
                    .position(|n| n == name)
                    .unwrap();
                lower.push(I::I64Const(index as i64));
            } else {
                lower.symbol(name);
            }
        };
        variant(self, "ContractError");
        self.push(I::Else);
        variant(self, "InvokeError");
        self.seq([
            I::End,
            I::Else,
            I::LocalGet(result),
            I::I64Const(2),
            I::I64Eq,
            I::If(BlockType::Result(I64)),
        ]);
        variant(self, "Ok");
        self.push(I::Else);
        variant(self, "DecodeError");
        self.seq([I::End, I::End]);
        if !immediate_match {
            self.host("vec_push_back");
        }
        Ok(())
    }

    // Sign-extend each i128 to i256. Even the largest product fits, and
    // checking both discarded limbs against the sign catches MIN / -1.
    pub(super) fn wide(&mut self, e: &Expr) -> Result<()> {
        if e.op != "%"
            && self
                .arithmetic
                .get(&format!("i128{}", e.op))
                .is_some_and(|&n| n >= 8)
        {
            for arg in &e.args {
                self.expr(arg)?;
            }
            self.ops.push(Op::Convert(Conversion::Signed(
                e.op.chars().next().unwrap(),
            )));
            return Ok(());
        }
        for arg in &e.args {
            self.expr(arg)?;
            self.ops.push(Op::Convert(Conversion::Widen));
        }
        if e.op == "%" {
            // Signed remainder follows truncating division. Stay wide for MIN % -1.
            let (x, y) = (self.slot(), self.slot());
            self.seq([
                I::LocalSet(y),
                I::LocalTee(x),
                I::LocalGet(x),
                I::LocalGet(y),
            ]);
            self.host("i256_div");
            self.push(I::LocalGet(y));
            self.host("i256_mul");
            self.host("i256_sub");
        } else if e.op == "@sqrt" {
            self.sqrt_wide();
        } else {
            self.host(match e.op.as_str() {
                "+" => "i256_add",
                "-" => "i256_sub",
                "*" => "i256_mul",
                "/" => "i256_div",
                _ => unreachable!(),
            });
        }
        self.ops.push(Op::Convert(Conversion::Narrow));
        Ok(())
    }

    pub(super) fn convert(&mut self, kind: Conversion) {
        let (value, high) = (self.slot(), self.slot());
        // The small unsigned forms carry the same 56-bit body. Objects need
        // limb conversion, including a check of both discarded high limbs.
        if matches!(
            kind,
            Conversion::WidenUnsigned | Conversion::NarrowUnsigned | Conversion::ToUnsigned
        ) {
            let (src, dst) = match kind {
                Conversion::WidenUnsigned => (10, 12),
                Conversion::NarrowUnsigned => (12, 10),
                _ => (11, 10),
            };
            self.seq([
                I::LocalTee(value),
                I::I64Const(255),
                I::I64And,
                I::I64Const(src),
                I::I64Eq,
                I::If(BlockType::Result(I64)),
            ]);
            if kind == Conversion::ToUnsigned {
                self.seq([I::LocalGet(value), I::I64Const(0), I::I64LtS]);
                self.trap_if();
            }
            self.seq([
                I::LocalGet(value),
                I::I64Const(dst - src),
                I::I64Add,
                I::Else,
            ]);
            match kind {
                Conversion::WidenUnsigned => {
                    self.seq([I::I64Const(0), I::I64Const(0), I::LocalGet(value)]);
                    self.host("obj_to_u128_hi64");
                    self.push(I::LocalGet(value));
                    self.host("obj_to_u128_lo64");
                    self.host("obj_from_u256_pieces");
                }
                Conversion::NarrowUnsigned => {
                    for limb in ["obj_to_u256_hi_hi", "obj_to_u256_hi_lo"] {
                        self.push(I::LocalGet(value));
                        self.host(limb);
                        self.seq([I::I64Const(0), I::I64Ne]);
                        self.trap_if();
                    }
                    self.push(I::LocalGet(value));
                    self.host("obj_to_u256_lo_hi");
                    self.push(I::LocalGet(value));
                    self.host("obj_to_u256_lo_lo");
                    self.host("obj_from_u128_pieces");
                }
                _ => {
                    self.push(I::LocalGet(value));
                    self.host("obj_to_i128_hi64");
                    self.seq([I::LocalTee(high), I::I64Const(0), I::I64LtS]);
                    self.trap_if();
                    self.seq([I::LocalGet(high), I::LocalGet(value)]);
                    self.host("obj_to_i128_lo64");
                    self.host("obj_from_u128_pieces");
                }
            }
            self.push(I::End);
            return;
        }
        if kind == Conversion::Widen {
            self.seq([
                I::LocalTee(value),
                I::I64Const(255),
                I::I64And,
                I::I64Const(11),
                I::I64Eq,
                I::If(BlockType::Result(I64)),
                I::LocalGet(value),
                I::I64Const(2),
                I::I64Add,
                I::Else,
                I::LocalGet(value),
            ]);
            self.host("obj_to_i128_hi64");
            self.seq([
                I::LocalTee(high),
                I::I64Const(63),
                I::I64ShrS,
                I::LocalGet(high),
                I::I64Const(63),
                I::I64ShrS,
                I::LocalGet(high),
                I::LocalGet(value),
            ]);
            self.host("obj_to_i128_lo64");
            self.host("obj_from_i256_pieces");
            self.push(I::End);
            return;
        }
        self.seq([
            I::LocalTee(value),
            I::I64Const(255),
            I::I64And,
            I::I64Const(13),
            I::I64Eq,
            I::If(BlockType::Result(I64)),
            I::LocalGet(value),
            I::I64Const(2),
            I::I64Sub,
            I::Else,
            I::LocalGet(value),
        ]);
        self.host("obj_to_i256_lo_hi");
        self.push(I::LocalSet(high));
        for limb in ["obj_to_i256_hi_hi", "obj_to_i256_hi_lo"] {
            self.push(I::LocalGet(value));
            self.host(limb);
            self.seq([I::LocalGet(high), I::I64Const(63), I::I64ShrS, I::I64Ne]);
            self.trap_if();
        }
        self.seq([I::LocalGet(high), I::LocalGet(value)]);
        self.host("obj_to_i256_lo_lo");
        self.host("obj_from_i128_pieces");
        self.push(I::End);
    }
}
