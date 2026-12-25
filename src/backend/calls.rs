use super::*;

impl Lower<'_> {
    pub(super) fn invoke(&mut self, e: &Expr, immediate_match: bool) -> Result<()> {
        use crate::ir::{Kind, Shape};
        let (Kind::Call(method) | Kind::TryCall(method)) = &e.kind else {
            unreachable!("expected an interface call")
        };
        self.expr(&e.args[0])?;
        self.symbol(method);
        self.vector_of(&e.args[1..])?;
        let result = self.slot();
        if matches!(e.kind, Kind::Call(_)) {
            self.host("call");
            self.push(I::LocalTee(result));
            self.validate_argument(&e.ty);
            self.push(I::LocalGet(result));
            return Ok(());
        }
        // A successful non-void result for a void interface is NOT a failed child.
        self.host("try_call");
        self.push(I::LocalSet(result));
        if let Shape::Optional(result_ty) = &e.ty.shape {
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
            self.validate_argument(result_ty);
            self.seq([I::LocalGet(result), I::End]);
            return Ok(());
        }
        if !immediate_match {
            if self.bulk {
                self.ops.push(Op::Place(Conversion::Key(1), 0));
            } else {
                self.host("vec_new");
            }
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
            if self.bulk {
                self.ops.push(Op::Convert(Conversion::Key(1)));
            } else {
                self.host("vec_push_back");
            }
        }
        Ok(())
    }

    pub(super) fn convert(&mut self, kind: Conversion) {
        let (value, high) = (self.slot(), self.slot());
        if kind == Conversion::ToSigned {
            // The caller handles values that fit an immediate. Allocating an
            // object for one would make every later operation unbox it.
            self.seq([
                I::LocalTee(value),
                I::I64Const(255),
                I::I64And,
                I::I64Const(10),
                I::I64Eq,
                I::If(BlockType::Empty),
                I::LocalGet(value),
                I::I64Const(8),
                I::I64ShrU,
                I::LocalSet(value),
                I::Else,
                I::LocalGet(value),
            ]);
            self.host("obj_to_u128_hi64");
            self.seq([I::LocalTee(high), I::I64Const(0), I::I64LtS]);
            self.trap_if();
            self.push(I::LocalGet(value));
            self.host("obj_to_u128_lo64");
            self.seq([
                I::LocalSet(value),
                I::End,
                I::LocalGet(high),
                I::LocalGet(value),
            ]);
            self.host("obj_from_i128_pieces");
            return;
        }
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
                Conversion::NarrowUnsigned if self.bulk && self.choices.narrow => {
                    // Compare with 2^128, built once per invocation.
                    let limit = self.buffer(8);
                    let at = |offset: usize| MemArg {
                        offset: offset as u64,
                        align: 3,
                        target: MemArgTarget::Memory(0),
                        ordering: None,
                    };
                    self.seq([
                        I::I32Const(0),
                        I::I64Load(at(limit)),
                        I::I64Eqz,
                        I::If(BlockType::Empty),
                        I::I32Const(0),
                        I::I64Const(0),
                        I::I64Const(1),
                        I::I64Const(0),
                        I::I64Const(0),
                    ]);
                    self.host("obj_from_u256_pieces");
                    self.seq([
                        I::I64Store(at(limit)),
                        I::End,
                        I::LocalGet(value),
                        I::I32Const(0),
                        I::I64Load(at(limit)),
                    ]);
                    self.host("obj_cmp");
                    self.seq([I::I64Const(0), I::I64GeS]);
                    self.trap_if();
                    self.push(I::LocalGet(value));
                    self.host("obj_to_u256_lo_hi");
                    self.push(I::LocalGet(value));
                    self.host("obj_to_u256_lo_lo");
                    self.host("obj_from_u128_pieces");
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
