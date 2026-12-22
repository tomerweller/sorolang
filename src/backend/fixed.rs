//! Fast path for nonnegative immediate products; use limbs for the full domain.
use super::*;

impl Lower<'_> {
    pub(super) fn fixed(&mut self) {
        let x = self.slot();
        let y = self.slot();
        let q = self.slot();
        self.push(I::Block(BlockType::Empty));
        // Only small tagged i128s have a signed 56-bit immediate body.
        for i in 0..3 {
            self.seq([
                I::LocalGet(i),
                I::I64Const(255),
                I::I64And,
                I::I64Const(11),
                I::I64Ne,
                I::BrIf(0),
            ]);
        }
        for (i, slot) in [(0, x), (1, y)] {
            self.seq([
                I::LocalGet(i),
                I::I64Const(8),
                I::I64ShrS,
                I::LocalSet(slot),
            ]);
        }
        let d = self.slot();
        // Only the original shared fast path used a WASM divide by zero.
        // Smaller contracts must take the Object/ArithDomain path instead.
        if self.arithmetic["product"] < 12 {
            self.seq([I::LocalGet(2), I::I64Const(11), I::I64Eq, I::BrIf(0)]);
        }
        self.seq([
            I::LocalGet(2),
            I::I64Const(8),
            I::I64ShrS,
            I::LocalTee(d),
            I::LocalGet(x),
            I::I64Or,
            I::LocalGet(y),
            I::I64Or,
            I::I64Const(0),
            I::I64LtS,
            I::BrIf(0),
        ]);
        self.product(x, y, d, q);
        self.seq([
            I::LocalGet(q),
            I::I64Const(8),
            I::I64Shl,
            I::I64Const(8),
            I::I64ShrS,
            I::LocalGet(q),
            I::I64Ne,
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
            I::LocalGet(x),
            I::I64Clz,
            I::LocalGet(y),
            I::I64Clz,
            I::I64Add,
            I::I64Const(64),
            I::I64GeU,
            I::If(BlockType::Empty),
            I::LocalGet(x),
            I::LocalGet(y),
            I::I64Mul,
            I::LocalSet(part),
            I::LocalGet(3),
            I::I64Eqz,
            I::If(BlockType::Result(I64)),
            I::LocalGet(part),
            I::LocalGet(d),
            I::I64DivU,
            I::Else,
            I::LocalGet(part),
            I::LocalGet(d),
            I::I64RemU,
            I::End,
            I::LocalTee(q),
            I::I64Const(0),
            I::I64LtS,
            I::BrIf(1),
            I::Else,
            I::I64Const(64),
            I::LocalGet(x),
            I::I64Clz,
            I::I64Sub,
            I::LocalSet(bits),
            I::LocalGet(d),
            I::LocalGet(y),
            I::I64Add,
            I::I64Clz,
            I::LocalSet(width),
            I::Loop(BlockType::Empty),
            I::LocalGet(bits),
            I::LocalGet(width),
            I::LocalGet(bits),
            I::LocalGet(width),
            I::I64LtU,
            I::Select,
            I::LocalSet(width),
            I::LocalGet(bits),
            I::LocalGet(width),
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
            I::I64Eqz,
            I::I32Eqz,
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
