//! Checked i128 and u128 arithmetic on two 64-bit WASM limbs.
use super::*;

#[derive(Clone, Copy)]
struct Pair {
    hi: u32,
    lo: u32,
}

impl Lower<'_> {
    fn pair(&mut self) -> Pair {
        Pair {
            hi: self.slot(),
            lo: self.slot(),
        }
    }

    fn opcode(&mut self, op: u8) {
        self.seq([I::LocalGet(2), I::I64Const(op.into()), I::I64Eq]);
    }

    fn negate_if(&mut self, p: Pair) {
        self.seq([
            I::If(BlockType::Empty),
            I::I64Const(0),
            I::LocalGet(p.lo),
            I::I64Sub,
            I::LocalSet(p.lo),
            I::I64Const(0),
            I::LocalGet(p.hi),
            I::I64Sub,
            I::LocalGet(p.lo),
            I::I64Const(0),
            I::I64Ne,
            I::I64ExtendI32U,
            I::I64Sub,
            I::LocalSet(p.hi),
            I::End,
        ]);
    }

    fn double(&mut self, p: Pair) {
        self.seq([
            I::LocalGet(p.hi),
            I::I64Const(1),
            I::I64Shl,
            I::LocalGet(p.lo),
            I::I64Const(63),
            I::I64ShrU,
            I::I64Or,
            I::LocalSet(p.hi),
            I::LocalGet(p.lo),
            I::I64Const(1),
            I::I64Shl,
            I::LocalSet(p.lo),
        ]);
    }

    fn combine(&mut self, a: Pair, b: Pair, r: Pair, add: bool) {
        let op = if add { I::I64Add } else { I::I64Sub };
        self.seq([I::LocalGet(a.hi), I::LocalGet(b.hi), op.clone()]);
        if add {
            self.seq([
                I::LocalGet(a.lo),
                I::LocalGet(b.lo),
                I::I64Add,
                I::LocalTee(r.lo),
                I::LocalGet(b.lo),
                I::I64LtU,
            ]);
        } else {
            self.seq([
                I::LocalGet(a.lo),
                I::LocalGet(b.lo),
                I::I64LtU,
                I::LocalGet(a.lo),
                I::LocalGet(b.lo),
                I::I64Sub,
                I::LocalSet(r.lo),
            ]);
        }
        self.seq([I::I64ExtendI32U, op, I::LocalSet(r.hi)]);
    }

    fn less_unsigned(&mut self, a: Pair, b: Pair) {
        self.seq([
            I::LocalGet(a.hi),
            I::LocalGet(b.hi),
            I::I64LtU,
            I::LocalGet(a.hi),
            I::LocalGet(b.hi),
            I::I64Eq,
            I::LocalGet(a.lo),
            I::LocalGet(b.lo),
            I::I64LtU,
            I::I32And,
            I::I32Or,
        ]);
    }

    pub(super) fn native_unsigned(&mut self) {
        let (a, b, r) = (self.pair(), self.pair(), self.pair());
        for (arg, p) in [(0, a), (1, b)] {
            self.seq([
                I::LocalGet(arg),
                I::I64Const(255),
                I::I64And,
                I::I64Const(10),
                I::I64Eq,
                I::If(BlockType::Empty),
                I::LocalGet(arg),
                I::I64Const(8),
                I::I64ShrU,
                I::LocalSet(p.lo),
                I::Else,
                I::LocalGet(arg),
            ]);
            self.host("obj_to_u128_hi64");
            self.seq([I::LocalSet(p.hi), I::LocalGet(arg)]);
            self.host("obj_to_u128_lo64");
            self.seq([I::LocalSet(p.lo), I::End]);
        }
        self.opcode(b'+');
        self.push(I::If(BlockType::Empty));
        self.combine(a, b, r, true);
        self.less_unsigned(r, a);
        self.trap_if();
        self.push(I::Else);
        self.less_unsigned(a, b);
        // Subtract tagged u256 immediates 0 - 1 on underflow to preserve the
        // Object/ArithDomain error of widened subtraction (not a WASM trap).
        self.seq([I::If(BlockType::Empty), I::I64Const(12), I::I64Const(268)]);
        self.host("u256_sub");
        self.seq([I::Drop, I::End]);
        self.combine(a, b, r, false);
        self.seq([
            I::End,
            I::LocalGet(r.hi),
            I::LocalGet(r.lo),
            I::I64Const(56),
            I::I64ShrU,
            I::I64Or,
            I::I64Eqz,
            I::If(BlockType::Empty),
            I::LocalGet(r.lo),
            I::I64Const(8),
            I::I64Shl,
            I::I64Const(10),
            I::I64Or,
            I::Return,
            I::End,
            I::LocalGet(r.hi),
            I::LocalGet(r.lo),
        ]);
        self.host("obj_from_u128_pieces");
    }

    fn unpack_signed(&mut self, arg: u32, p: Pair) {
        self.seq([
            I::LocalGet(arg),
            I::I64Const(255),
            I::I64And,
            I::I64Const(11),
            I::I64Eq,
            I::If(BlockType::Empty),
            I::LocalGet(arg),
            I::I64Const(8),
            I::I64ShrS,
            I::LocalTee(p.lo),
            I::I64Const(63),
            I::I64ShrS,
            I::LocalSet(p.hi),
            I::Else,
            I::LocalGet(arg),
        ]);
        self.host("obj_to_i128_hi64");
        self.seq([I::LocalSet(p.hi), I::LocalGet(arg)]);
        self.host("obj_to_i128_lo64");
        self.seq([I::LocalSet(p.lo), I::End]);
    }

    pub(super) fn native_signed(&mut self) {
        let (a, b, r) = (self.pair(), self.pair(), self.pair());
        for (arg, p) in [(0, a), (1, b)] {
            self.unpack_signed(arg, p);
        }
        self.push(I::Block(BlockType::Empty));
        for (op, key) in [(b'+', "i128+"), (b'-', "i128-")] {
            if !self.arithmetic.contains_key(key) {
                continue;
            }
            self.opcode(op);
            self.push(I::If(BlockType::Empty));
            self.combine(a, b, r, op == b'+');
            self.seq([
                I::LocalGet(a.hi),
                I::LocalGet(r.hi),
                I::I64Xor,
                I::LocalGet(b.hi),
                I::LocalGet(if op == b'+' { r.hi } else { a.hi }),
                I::I64Xor,
                I::I64And,
                I::I64Const(0),
                I::I64LtS,
            ]);
            self.trap_if();
            self.seq([I::Br(1), I::End]);
        }
        if self.arithmetic.contains_key("i128*") {
            self.signed_product_or_quotient(a, b, r);
        }
        self.push(I::End);
        self.pack_signed(r);
    }

    fn signed_product_or_quotient(&mut self, a: Pair, b: Pair, r: Pair) {
        let sign = self.slot();
        self.seq([
            I::LocalGet(a.hi),
            I::LocalGet(b.hi),
            I::I64Xor,
            I::LocalSet(sign),
        ]);
        self.opcode(b'%');
        self.seq([
            I::If(BlockType::Empty),
            I::LocalGet(a.hi),
            I::LocalSet(sign),
            I::End,
        ]);
        for p in [a, b] {
            self.seq([I::LocalGet(p.hi), I::I64Const(0), I::I64LtS]);
            self.negate_if(p);
        }
        self.opcode(b'*');
        self.push(I::If(BlockType::Empty));
        self.multiply_magnitudes(a, b, r);
        self.push(I::Else);
        self.divide_magnitudes(a, b, r);
        self.push(I::End);
        // Magnitudes above MAX are invalid except exactly 2^127 when negative.
        self.seq([
            I::LocalGet(r.hi),
            I::I64Const(0),
            I::I64LtS,
            I::If(BlockType::Empty),
            I::LocalGet(r.hi),
            I::I64Const(i64::MIN),
            I::I64Xor,
            I::LocalGet(r.lo),
            I::I64Or,
            I::I64Const(0),
            I::I64Ne,
            I::LocalGet(sign),
            I::I64Const(0),
            I::I64GeS,
            I::I32Or,
        ]);
        self.trap_if();
        self.seq([I::End, I::LocalGet(sign), I::I64Const(0), I::I64LtS]);
        self.negate_if(r);
    }

    fn pack_signed(&mut self, r: Pair) {
        self.seq([
            I::LocalGet(r.lo),
            I::I64Const(8),
            I::I64Shl,
            I::I64Const(8),
            I::I64ShrS,
            I::LocalGet(r.lo),
            I::I64Eq,
            I::LocalGet(r.lo),
            I::I64Const(63),
            I::I64ShrS,
            I::LocalGet(r.hi),
            I::I64Eq,
            I::I32And,
            I::If(BlockType::Empty),
            I::LocalGet(r.lo),
            I::I64Const(8),
            I::I64Shl,
            I::I64Const(11),
            I::I64Or,
            I::Return,
            I::End,
            I::LocalGet(r.hi),
            I::LocalGet(r.lo),
        ]);
        self.host("obj_from_i128_pieces");
    }

    fn multiply_magnitudes(&mut self, a: Pair, b: Pair, r: Pair) {
        // A product fitting one word needs no carry propagation.
        self.seq([
            I::LocalGet(a.hi),
            I::LocalGet(b.hi),
            I::I64Or,
            I::I64Eqz,
            I::LocalGet(a.lo),
            I::I64Clz,
            I::LocalGet(b.lo),
            I::I64Clz,
            I::I64Add,
            I::I64Const(64),
            I::I64GeU,
            I::I32And,
            I::If(BlockType::Empty),
            I::LocalGet(a.lo),
            I::LocalGet(b.lo),
            I::I64Mul,
            I::LocalSet(r.lo),
            I::Else,
            I::Loop(BlockType::Empty),
            I::LocalGet(b.lo),
            I::I64Const(1),
            I::I64And,
            I::I32WrapI64,
            I::If(BlockType::Empty),
            I::LocalGet(a.hi),
            I::I64Const(0),
            I::I64LtS,
            I::LocalGet(r.hi),
            I::LocalGet(r.lo),
            I::I64Or,
            I::I64Const(0),
            I::I64Ne,
            I::I32And,
        ]);
        self.trap_if();
        self.combine(r, a, r, true);
        self.seq([
            I::End,
            I::LocalGet(b.lo),
            I::I64Const(1),
            I::I64ShrU,
            I::LocalGet(b.hi),
            I::I64Const(63),
            I::I64Shl,
            I::I64Or,
            I::LocalTee(b.lo),
            I::LocalGet(b.hi),
            I::I64Const(1),
            I::I64ShrU,
            I::LocalTee(b.hi),
            I::I64Or,
            I::I64Eqz,
            I::BrIf(1),
            I::LocalGet(a.hi),
            I::I64Const(0),
            I::I64LtS,
        ]);
        self.trap_if();
        self.double(a);
        self.seq([I::Br(0), I::End, I::End]);
    }

    fn divide_magnitudes(&mut self, a: Pair, b: Pair, r: Pair) {
        // Keep the host failure type for division by zero. A WASM divide
        // would report WasmVm/ArithDomain rather than Object/ArithDomain.
        self.seq([I::LocalGet(b.hi), I::LocalGet(b.lo), I::I64Or, I::I64Eqz]);
        if self.arithmetic.get("i128/").is_some_and(|&n| n >= 8) {
            // The existing fixed-point fast path divides two immediates
            // directly. Preserve its WASM trap for that case only.
            self.opcode(b'/');
            self.seq([
                I::LocalGet(0),
                I::LocalGet(1),
                I::I64Or,
                I::I64Const(64),
                I::I64And,
                I::I64Eqz,
                I::I32And,
                I::I32Eqz,
                I::I32And,
            ]);
        }
        self.seq([I::If(BlockType::Empty), I::I64Const(13), I::I64Const(13)]);
        self.host("i256_div");
        self.seq([I::Unreachable, I::End]);
        self.seq([
            I::LocalGet(a.hi),
            I::LocalGet(b.hi),
            I::I64Or,
            I::I64Eqz,
            I::If(BlockType::Empty),
        ]);
        self.opcode(b'%');
        self.seq([
            I::If(BlockType::Result(I64)),
            I::LocalGet(a.lo),
            I::LocalGet(b.lo),
            I::I64RemU,
            I::Else,
            I::LocalGet(a.lo),
            I::LocalGet(b.lo),
            I::I64DivU,
            I::End,
            I::LocalSet(r.lo),
            I::Else,
        ]);
        // Shift dividend bits out of a, replacing them with quotient bits.
        // r < b <= 2^127 before each step, so doubling cannot wrap.
        let bits = self.slot();
        self.seq([
            I::I64Const(128),
            I::LocalSet(bits),
            I::Loop(BlockType::Empty),
        ]);
        self.double(r);
        self.seq([
            I::LocalGet(r.lo),
            I::LocalGet(a.hi),
            I::I64Const(63),
            I::I64ShrU,
            I::I64Or,
            I::LocalSet(r.lo),
        ]);
        self.double(a);
        self.seq([
            I::LocalGet(r.hi),
            I::LocalGet(b.hi),
            I::I64GtU,
            I::LocalGet(r.hi),
            I::LocalGet(b.hi),
            I::I64Eq,
            I::LocalGet(r.lo),
            I::LocalGet(b.lo),
            I::I64GeU,
            I::I32And,
            I::I32Or,
            I::If(BlockType::Empty),
        ]);
        self.combine(r, b, r, false);
        self.seq([
            I::LocalGet(a.lo),
            I::I64Const(1),
            I::I64Or,
            I::LocalSet(a.lo),
            I::End,
            I::LocalGet(bits),
            I::I64Const(1),
            I::I64Sub,
            I::LocalTee(bits),
            I::I32WrapI64,
            I::BrIf(0),
            I::End,
        ]);
        self.opcode(b'/');
        self.seq([
            I::If(BlockType::Empty),
            I::LocalGet(a.lo),
            I::LocalSet(r.lo),
            I::LocalGet(a.hi),
            I::LocalSet(r.hi),
            I::End,
            I::End,
        ]);
    }

    pub(super) fn native_sqrt(&mut self) {
        let n = self.pair();
        let (prefix, root, next, bits) = (self.slot(), self.slot(), self.slot(), self.slot());
        self.push(I::LocalSet(prefix));
        self.unpack_signed(prefix, n);
        self.seq([I::LocalGet(n.hi), I::I64Const(0), I::I64LtS]);
        self.trap_if();
        // For a single word, Newton gives the final answer. For two words,
        // first find the root of the high word. Handle zero before dividing.
        self.seq([
            I::LocalGet(n.lo),
            I::LocalGet(n.hi),
            I::LocalGet(n.hi),
            I::I64Eqz,
            I::Select,
            I::LocalTee(prefix),
            I::I64Eqz,
            I::If(BlockType::Result(I64)),
            I::I64Const(11),
            I::Else,
            // Start at 2^ceil(bit_length/2), an upper bound. Stop when
            // floor((root + prefix / root) / 2) no longer decreases.
            I::I64Const(1),
            I::I64Const(65),
            I::LocalGet(prefix),
            I::I64Clz,
            I::I64Sub,
            I::I64Const(1),
            I::I64ShrU,
            I::I64Shl,
            I::LocalSet(next),
            I::Loop(BlockType::Empty),
            I::LocalGet(prefix),
            I::LocalGet(next),
            I::LocalTee(root),
            I::I64DivU,
            I::LocalGet(root),
            I::I64Add,
            I::I64Const(1),
            I::I64ShrU,
            I::LocalTee(next),
            I::LocalGet(root),
            I::I64LtU,
            I::BrIf(0),
            I::End,
            I::LocalGet(n.hi),
            I::I64Const(0),
            I::I64Ne,
            I::If(BlockType::Empty),
            I::I64Const(64),
            I::LocalSet(bits),
            I::Loop(BlockType::Empty),
        ]);
        // Append each pair of low-word bits d to prefix p. The next root
        // is 2r + 1 iff 4(p - r²) + d >= 4r + 1, or equivalently
        // p - r² >= r + (d == 0). Before each step p < 2^125, so
        // p - r² <= 2r fits in u64 even though p and r² may wrap.
        self.seq([
            I::LocalGet(root),
            I::LocalGet(root),
            I::I64Add,
            I::LocalGet(prefix),
            I::LocalGet(root),
            I::LocalGet(root),
            I::I64Mul,
            I::I64Sub,
            I::LocalGet(prefix),
            I::I64Const(2),
            I::I64Shl,
            I::LocalGet(n.lo),
            I::LocalGet(bits),
            I::I64Const(2),
            I::I64Sub,
            I::LocalTee(bits),
            I::I64ShrU,
            // Bits above d already match the shifted prefix.
            I::I64Or,
            I::LocalTee(prefix),
            I::I64Const(3),
            I::I64And,
            I::I64Eqz,
            I::I64ExtendI32U,
            I::LocalGet(root),
            I::I64Add,
            I::I64GeU,
            I::I64ExtendI32U,
            I::I64Add,
            I::LocalSet(root),
            I::LocalGet(bits),
            I::I32WrapI64,
            I::BrIf(0),
            I::End,
            I::End,
            // The nonnegative result fits in one word. Use a small i128
            // Val exactly when the top nine bits are clear.
            I::LocalGet(root),
            I::I64Const(55),
            I::I64ShrU,
            I::I64Eqz,
            I::If(BlockType::Result(I64)),
            I::LocalGet(root),
            I::I64Const(8),
            I::I64Shl,
            I::I64Const(11),
            I::I64Or,
            I::Else,
            I::I64Const(0),
            I::LocalGet(root),
        ]);
        self.host("obj_from_i128_pieces");
        self.seq([I::End, I::End]);
    }
}
