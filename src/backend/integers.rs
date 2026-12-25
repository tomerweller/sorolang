use super::*;
use soroban_env_common::num;

pub(crate) fn immediate(value: &Literal) -> Option<i64> {
    use Literal::*;
    Some(match *value {
        Bool(v) => v as i64,
        U32(n) => ((n as i64) << 32) | 4,
        I32(n) => ((n as i64) << 32) | 5,
        U64(n) if n < 1 << 56 => ((n as i64) << 8) | 6,
        I64(n) if (-(1i64 << 55)..1i64 << 55).contains(&n) => (n << 8) | 7,
        U128(n) if n < 1 << 56 => ((n as i64) << 8) | 10,
        I128(n) if (-(1i128 << 55)..1i128 << 55).contains(&n) => ((n as i64) << 8) | 11,
        U256(n) if num::is_small_u256(&n) => (n.as_i64() << 8) | 12,
        I256(n) if num::is_small_i256(&n) => (n.as_i64() << 8) | 13,
        _ => return None,
    })
}

impl Lower<'_> {
    // hi * 2^64 + lo cannot overflow when both limbs come from unsigned
    // words. Construct the object directly instead of importing u256 math
    // and limb conversions. Keep the source evaluation order.
    pub(super) fn pack_unsigned(&mut self, e: &Expr) -> Result<bool> {
        use crate::ir::{Kind, Op as B};
        fn word(arg: &Expr) -> Option<&Expr> {
            if arg.kind == Kind::Builtin(B::AsU128) && arg.args[0].kind == Kind::Builtin(B::Wide) {
                let value = &arg.args[0].args[0];
                return matches!(value.ty, Type::U32 | Type::U64).then_some(value);
            }
            None
        }
        let product = &e.args[0];
        if e.kind != Kind::Checked(Arithmetic::Add)
            || product.kind != Kind::Checked(Arithmetic::Mul)
            || product.args[1].kind != Kind::Literal(Literal::U128(1 << 64))
        {
            return Ok(false);
        }
        let (Some(high), Some(low)) = (word(&product.args[0]), word(&e.args[1])) else {
            return Ok(false);
        };
        for limb in [high, low] {
            self.expr(limb)?;
            if limb.ty == Type::U32 {
                self.seq([I::I64Const(32), I::I64ShrU]);
            } else {
                let slot = self.slot();
                self.push(I::LocalSet(slot));
                self.unbox_word(slot, false);
            }
        }
        self.host("obj_from_u128_pieces");
        Ok(true)
    }

    pub(super) fn constant(&mut self, value: &Literal) {
        use Literal::*;
        if let Some(word) = immediate(value) {
            self.push(I::I64Const(word));
            return;
        }
        let host = match *value {
            Bool(_) | U32(_) | I32(_) => unreachable!("always immediate"),
            Symbol(ref s) => return self.symbol(s),
            Text(ref s) => return self.literal(s, "string_new_from_linear_memory"),
            U64(n) => {
                self.push(I::I64Const(n as i64));
                "obj_from_u64"
            }
            I64(n) => {
                self.push(I::I64Const(n));
                "obj_from_i64"
            }
            U128(n) => {
                self.seq([I::I64Const((n >> 64) as i64), I::I64Const(n as i64)]);
                "obj_from_u128_pieces"
            }
            I128(n) => {
                self.seq([I::I64Const((n >> 64) as i64), I::I64Const(n as i64)]);
                "obj_from_i128_pieces"
            }
            U256(n) => {
                let (a, b, c, d) = num::u256_into_pieces(n);
                self.seq([a, b, c, d].map(|limb| I::I64Const(limb as i64)));
                "obj_from_u256_pieces"
            }
            I256(n) => {
                let (a, b, c, d) = num::i256_into_pieces(n);
                self.seq([a as u64, b, c, d].map(|limb| I::I64Const(limb as i64)));
                "obj_from_i256_pieces"
            }
        };
        self.host(host);
    }

    pub(super) fn signed256(&mut self, op: Arithmetic) {
        if op != Arithmetic::Rem {
            self.host(match op {
                Arithmetic::Add => "i256_add",
                Arithmetic::Sub => "i256_sub",
                Arithmetic::Mul => "i256_mul",
                Arithmetic::Div => "i256_div",
                _ => unreachable!(),
            });
            return;
        }
        // The host remainder is Euclidean. Use truncating division instead;
        // avoid MIN / -1, whose remainder is zero but whose quotient overflows.
        let (x, y) = (self.slot(), self.slot());
        self.seq([
            I::LocalSet(y),
            I::LocalSet(x),
            I::LocalGet(y),
            I::I64Const((-1 << 8) | 13),
        ]);
        self.compare(&Type::I256, Comparison::Eq);
        self.seq([
            I::If(BlockType::Result(I64)),
            I::I64Const(13),
            I::Else,
            I::LocalGet(x),
            I::LocalGet(x),
            I::LocalGet(y),
        ]);
        self.host("i256_div");
        self.push(I::LocalGet(y));
        self.host("i256_mul");
        self.host("i256_sub");
        self.push(I::End);
    }

    pub(super) fn unbox_word(&mut self, i: u32, signed: bool) {
        self.seq([
            I::LocalGet(i),
            I::I64Const(255),
            I::I64And,
            I::I64Const(if signed { 7 } else { 6 }),
            I::I64Eq,
            I::If(BlockType::Result(I64)),
            I::LocalGet(i),
            I::I64Const(8),
            if signed { I::I64ShrS } else { I::I64ShrU },
            I::Else,
            I::LocalGet(i),
        ]);
        self.host(if signed { "obj_to_i64" } else { "obj_to_u64" });
        self.push(I::End);
    }

    pub(super) fn box_u64(&mut self, slot: u32) {
        self.seq([
            I::LocalGet(slot),
            I::I64Const(1 << 56),
            I::I64LtU,
            I::If(BlockType::Result(I64)),
            I::LocalGet(slot),
            I::I64Const(8),
            I::I64Shl,
            I::I64Const(6),
            I::I64Or,
            I::Else,
            I::LocalGet(slot),
        ]);
        self.host("obj_from_u64");
        self.push(I::End);
    }

    /// Box a raw i64 as i128, as an immediate whenever it fits.
    pub(super) fn box_signed(&mut self, slot: u32) {
        self.seq([
            I::LocalGet(slot),
            I::I64Const(8),
            I::I64Shl,
            I::I64Const(8),
            I::I64ShrS,
            I::LocalGet(slot),
            I::I64Eq,
            I::If(BlockType::Result(I64)),
            I::LocalGet(slot),
            I::I64Const(8),
            I::I64Shl,
            I::I64Const(11),
            I::I64Or,
            I::Else,
            I::LocalGet(slot),
            I::I64Const(63),
            I::I64ShrS,
            I::LocalGet(slot),
        ]);
        self.host("obj_from_i128_pieces");
        self.push(I::End);
    }

    // A shared helper per operation. Unbox both operands before using native
    // WASM instructions; the two parameters now hold raw words, not Vals.
    pub(super) fn word64(&mut self, op: Arithmetic, signed: bool) {
        for i in 0..2 {
            self.unbox_word(i, signed);
            self.push(I::LocalSet(i));
        }
        self.seq([I::LocalGet(0), I::LocalGet(1)]);
        self.push(match (op, signed) {
            (Arithmetic::Add, _) => I::I64Add,
            (Arithmetic::Sub, _) => I::I64Sub,
            (Arithmetic::Mul, _) => I::I64Mul,
            (Arithmetic::Div, true) => I::I64DivS,
            (Arithmetic::Div, false) => I::I64DivU,
            (Arithmetic::Rem, true) => I::I64RemS,
            (Arithmetic::Rem, false) => I::I64RemU,
        });
        let r = self.slot();
        self.push(I::LocalSet(r));
        match op {
            Arithmetic::Add | Arithmetic::Sub if signed => {
                // Addition overflows if both operands differ in sign from
                // the result. Subtraction requires opposite operand signs.
                self.seq([
                    I::LocalGet(0),
                    I::LocalGet(r),
                    I::I64Xor,
                    I::LocalGet(1),
                    I::LocalGet(if op == Arithmetic::Add { r } else { 0 }),
                    I::I64Xor,
                    I::I64And,
                    I::I64Const(0),
                    I::I64LtS,
                ]);
                self.trap_if();
            }
            Arithmetic::Add | Arithmetic::Sub => {
                self.seq([
                    I::LocalGet(r),
                    I::LocalGet(0),
                    if op == Arithmetic::Add {
                        I::I64LtU
                    } else {
                        I::I64GtU
                    },
                ]);
                self.trap_if();
            }
            Arithmetic::Mul => {
                // A nonzero factor must divide the wrapped product back to
                // the other factor. WASM also traps on signed MIN / -1.
                self.seq([
                    I::LocalGet(0),
                    I::I64Const(0),
                    I::I64Ne,
                    I::If(BlockType::Empty),
                    I::LocalGet(r),
                    I::LocalGet(0),
                    if signed { I::I64DivS } else { I::I64DivU },
                    I::LocalGet(1),
                    I::I64Ne,
                ]);
                self.trap_if();
                self.push(I::End);
            }
            _ => {}
        }
        if !signed {
            self.box_u64(r);
        } else {
            self.push(I::LocalGet(r));
            self.host("obj_from_i64");
        }
    }
}
