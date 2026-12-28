//! Fast path for nonnegative immediate products; use limbs for the full domain.
use super::*;

impl Lower<'_> {
    pub(super) fn fixed(&mut self) {
        let x = self.slot();
        let y = self.slot();
        let d = self.slot();
        let q = self.slot();
        // Each checked i128 has tag 11 (immediate) or 69 (object). Test the
        // object bit and sign bit of all three operands at once.
        self.seq([
            I::LocalGet(0),
            I::LocalGet(1),
            I::I64Or,
            I::LocalGet(2),
            I::I64Or,
            I::I64Const(i64::MIN | 64),
            I::I64And,
            I::I64Eqz,
            I::If(BlockType::Empty),
        ]);
        for (i, slot) in [(0, x), (1, y), (2, d)] {
            self.seq([
                I::LocalGet(i),
                I::I64Const(8),
                I::I64ShrU,
                I::LocalSet(slot),
            ]);
        }
        // Send zero divisors to the same host error as full-width division.
        self.seq([I::LocalGet(d), I::I64Eqz, I::BrIf(0)]);
        self.product(x, y, d, q);
        // Both results are unsigned. Only 55 magnitude bits fit in a
        // nonnegative immediate; larger values need the full product.
        self.seq([
            I::LocalGet(q),
            I::I64Clz,
            I::I64Const(9),
            I::I64LtU,
            I::BrIf(0),
            I::LocalGet(q),
            I::I64Const(8),
            I::I64Shl,
            I::I64Const(11),
            I::I64Or,
            I::Return,
            I::End,
        ]);
        self.native_product();
    }

    fn product(&mut self, x: u32, y: u32, d: u32, q: u32) {
        // Consume a prefix of x whose product fits in 64 bits, then append
        // the remaining bits in chunks. r < d, so each next dividend fits
        // when the chunk leaves room for both r and y.
        let bits = self.slot();
        let r = self.slot();
        let width = self.slot();
        let part = self.slot();
        self.seq([
            I::I64Const(64),
            I::LocalGet(x),
            I::I64Clz,
            I::I64Sub,
            I::LocalTee(bits),
            I::LocalGet(y),
            I::I64Clz,
            I::I64LeU,
            I::If(BlockType::Empty),
            I::LocalGet(x),
            I::LocalGet(y),
            I::I64Mul,
            I::LocalSet(part),
            I::LocalGet(3),
            I::I32WrapI64,
            I::If(BlockType::Result(I64)),
            I::LocalGet(part),
            I::LocalGet(d),
            I::I64RemU,
            I::Else,
            I::LocalGet(part),
            I::LocalGet(d),
            I::I64DivU,
            I::End,
            I::LocalSet(q),
            I::Else,
            I::LocalGet(d),
            I::LocalGet(y),
            I::I64Add,
            I::I64Clz,
            I::LocalSet(width),
            I::Loop(BlockType::Empty),
            I::LocalGet(bits),
            I::LocalGet(bits),
            I::LocalGet(width),
            I::LocalGet(bits),
            I::LocalGet(width),
            I::I64LtU,
            I::Select,
            I::LocalTee(width),
            I::I64Sub,
            I::LocalSet(bits),
            I::LocalGet(r),
            I::LocalGet(width),
            I::I64Shl,
            I::LocalGet(x),
            I::LocalGet(bits),
            I::I64ShrU,
            I::I64Const(1),
            I::LocalGet(width),
            I::I64Shl,
            I::I64Const(1),
            I::I64Sub,
            I::I64And,
            I::LocalGet(y),
            I::I64Mul,
            I::I64Add,
            I::LocalTee(part),
            I::LocalGet(d),
            I::I64RemU,
            I::LocalSet(r),
            I::LocalGet(3),
            I::I64Eqz,
            I::If(BlockType::Empty),
            I::LocalGet(q),
            I::I64Clz,
            I::LocalGet(width),
            I::I64LeU,
            I::BrIf(3),
            I::LocalGet(part),
            I::LocalGet(d),
            I::I64DivU,
            I::LocalTee(part),
            I::I64Const(0),
            I::I64LtS,
            I::BrIf(3),
            I::LocalGet(q),
            I::LocalGet(width),
            I::I64Shl,
            I::LocalGet(part),
            I::I64Add,
            I::LocalTee(q),
            I::I64Const(0),
            I::I64LtS,
            I::BrIf(3),
            I::End,
            I::LocalGet(bits),
            I::I32WrapI64,
            I::BrIf(0),
            I::End,
            I::LocalGet(r),
            I::LocalGet(q),
            I::LocalGet(3),
            I::I32WrapI64,
            I::Select,
            I::LocalSet(q),
            I::End,
        ]);
    }
}
