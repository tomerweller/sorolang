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
        // Exactly one operation; see `native_op`.
        let [add, sub, mul] =
            [Arithmetic::Add, Arithmetic::Sub, Arithmetic::Mul].map(|op| self.arithmetic.uses(op));
        if add {
            self.combine(a, b, r, true);
            self.less_unsigned(r, a);
            self.trap_if();
        } else if sub {
            self.less_unsigned(a, b);
            // Subtract tagged u256 immediates 0 - 1 on underflow, for the
            // host's Object/ArithDomain error rather than a WASM trap.
            self.seq([I::If(BlockType::Empty), I::I64Const(12), I::I64Const(268)]);
            self.host("u256_sub");
            self.seq([I::Drop, I::End]);
            self.combine(a, b, r, false);
        } else if mul {
            self.multiply_magnitudes(a, b, r);
        } else {
            self.divide_magnitudes(a, b, r);
        }
        self.seq([
            I::LocalGet(r.hi),
            I::LocalGet(r.lo),
            I::I64Const(56),
            I::I64ShrU,
            I::I64Or,
            I::I64Eqz,
        ]);
        self.box_pair(r, 10, "obj_from_u128_pieces");
    }

    /// Consume the test for an immediate. A scope is charged in full when it
    /// starts, so the host call needs its own: most results never reach it.
    fn box_pair(&mut self, r: Pair, tag: i64, host: &'static str) {
        self.seq([
            I::If(BlockType::Result(I64)),
            I::LocalGet(r.lo),
            I::I64Const(8),
            I::I64Shl,
            I::I64Const(tag),
            I::I64Or,
            I::Else,
            I::LocalGet(r.hi),
            I::LocalGet(r.lo),
        ]);
        self.host(host);
        self.push(I::End);
    }

    /// Whether two immediates have an immediate result, computed directly on
    /// the tagged words `x` and `y`. Leaves the test on the stack; `fast_result`
    /// then produces the result. The low byte of each word is its tag, with
    /// bit 6 set for objects, and the value sits above it.
    pub(super) fn fast_test(&mut self, op: u8, signed: bool, x: u32, y: u32, r: u32) {
        let tag = if signed { 11 } else { 10 };
        match (op, signed) {
            (b'+', _) => {
                // The tags cancel to `tag` only when both are immediate.
                self.seq([
                    I::LocalGet(x),
                    I::LocalGet(y),
                    I::I64Add,
                    I::I64Const(tag),
                    I::I64Sub,
                    I::LocalTee(r),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(tag),
                    I::I64Eq,
                ]);
                if signed {
                    self.seq([
                        I::LocalGet(x),
                        I::LocalGet(r),
                        I::I64Xor,
                        I::LocalGet(y),
                        I::LocalGet(r),
                        I::I64Xor,
                        I::I64And,
                        I::I64Const(0),
                        I::I64GeS,
                    ]);
                } else {
                    self.seq([I::LocalGet(r), I::LocalGet(x), I::I64GeU]);
                }
                self.push(I::I32And);
                return;
            }
            (b'-', true) => {
                self.seq([
                    I::LocalGet(x),
                    I::LocalGet(x),
                    I::LocalGet(y),
                    I::I64Sub,
                    I::LocalTee(r),
                    I::I64Xor,
                    I::LocalGet(x),
                    I::LocalGet(y),
                    I::I64Xor,
                    I::I64And,
                    I::I64Const(0),
                    I::I64GeS,
                ]);
            }
            (b'-', false) => self.seq([I::LocalGet(x), I::LocalGet(y), I::I64GeU]),
            (b'*', _) => self.seq([
                I::LocalGet(x),
                I::I64Clz,
                I::LocalGet(y),
                I::I64Clz,
                I::I64Add,
                I::I64Const(if signed { 57 } else { 56 }),
                I::I64GeU,
            ]),
            // A positive divisor cannot trap or overflow.
            (_, true) => self.seq([I::LocalGet(y), I::I64Const(tag), I::I64GtS]),
            (_, false) => self.seq([I::LocalGet(y), I::I64Const(255), I::I64GtU]),
        }
        self.seq([
            I::LocalGet(x),
            I::LocalGet(y),
            I::I64Or,
            I::I64Const(64),
            I::I64And,
            I::I64Eqz,
            I::I32And,
        ]);
    }

    /// The same test when the right operand is a small nonnegative constant.
    pub(super) fn fast_constant(&mut self, op: u8, signed: bool, x: u32, n: i64, r: u32) {
        let tag = if signed { 11 } else { 10 };
        let shr = if signed { I::I64ShrS } else { I::I64ShrU };
        self.seq([I::LocalGet(x), I::I64Const(64), I::I64And, I::I64Eqz]);
        let within = |signed, less| match (signed, less) {
            (true, true) => I::I64LeS,
            (true, false) => I::I64GeS,
            (false, true) => I::I64LeU,
            (false, false) => I::I64GeU,
        };
        match op {
            b'+' | b'-' => self.seq([
                I::LocalGet(x),
                I::I64Const(n << 8),
                if op == b'+' { I::I64Add } else { I::I64Sub },
                I::LocalTee(r),
                I::LocalGet(x),
                within(signed, op == b'-'),
                I::I32And,
            ]),
            // x < 2^k with a k that leaves room for the constant's bits.
            b'*' => {
                let bits = 64 - n.leading_zeros() as i64;
                self.seq([
                    I::LocalGet(x),
                    I::I64Clz,
                    I::I64Const(if signed { 1 + bits } else { bits }),
                    I::I64GeU,
                    I::I32And,
                ]);
            }
            _ => {}
        }
        self.push(I::If(BlockType::Result(I64)));
        match op {
            b'+' | b'-' => self.push(I::LocalGet(r)),
            b'*' => self.seq([
                I::LocalGet(x),
                I::I64Const(tag),
                I::I64Xor,
                I::I64Const(n),
                I::I64Mul,
                I::I64Const(tag),
                I::I64Or,
            ]),
            _ => self.seq([
                I::LocalGet(x),
                I::I64Const(8),
                shr,
                I::I64Const(n),
                match (op, signed) {
                    (b'/', true) => I::I64DivS,
                    (b'/', false) => I::I64DivU,
                    (_, true) => I::I64RemS,
                    (_, false) => I::I64RemU,
                },
                I::I64Const(8),
                I::I64Shl,
                I::I64Const(tag),
                I::I64Or,
            ]),
        }
    }

    pub(super) fn fast_result(&mut self, op: u8, signed: bool, x: u32, y: u32, r: u32) {
        let tag = if signed { 11 } else { 10 };
        let shr = if signed { I::I64ShrS } else { I::I64ShrU };
        match op {
            b'+' => {
                self.push(I::LocalGet(r));
                return;
            }
            b'-' if signed => self.push(I::LocalGet(r)),
            b'-' => self.seq([I::LocalGet(x), I::LocalGet(y), I::I64Sub]),
            b'*' => self.seq([
                I::LocalGet(x),
                I::I64Const(8),
                shr,
                I::LocalGet(y),
                I::I64Const(tag),
                I::I64Xor,
                I::I64Mul,
            ]),
            _ => self.seq([
                I::LocalGet(x),
                I::I64Const(8),
                shr.clone(),
                I::LocalGet(y),
                I::I64Const(8),
                shr,
                match (op, signed) {
                    (b'/', true) => I::I64DivS,
                    (b'/', false) => I::I64DivU,
                    (_, true) => I::I64RemS,
                    (_, false) => I::I64RemU,
                },
                I::I64Const(8),
                I::I64Shl,
            ]),
        }
        self.seq([I::I64Const(tag), I::I64Or]);
    }

    /// One operation on two values, with no dispatch.
    pub(super) fn native_op(&mut self, op: u8, signed: bool) {
        let r = self.slot();
        self.fast_test(op, signed, 0, 1, r);
        self.push(I::If(BlockType::Empty));
        self.fast_result(op, signed, 0, 1, r);
        self.seq([I::Return, I::End]);
        if signed {
            self.native_signed();
        } else {
            self.native_unsigned();
        }
    }

    /// Division or remainder, by the opcode in the third parameter.
    pub(super) fn native_divide(&mut self, signed: bool) {
        self.fast_test(b'/', signed, 0, 1, 0);
        self.push(I::If(BlockType::Empty));
        self.opcode(b'%');
        self.push(I::If(BlockType::Result(I64)));
        self.fast_result(b'%', signed, 0, 1, 0);
        self.push(I::Else);
        self.fast_result(b'/', signed, 0, 1, 0);
        self.seq([I::End, I::Return, I::End]);
        if signed {
            self.native_signed();
        } else {
            self.native_unsigned();
        }
    }

    /// Multiply magnitudes that do not both exceed 64 bits: one full product
    /// of the low words and one cross term, each checked for overflow.
    fn multiply_words(&mut self, a: Pair, b: Pair, r: Pair) {
        let (m, t, p, q) = (self.slot(), self.slot(), self.slot(), self.slot());
        self.seq([I::LocalGet(a.hi), I::I64Const(0), I::I64Ne]);
        self.seq([I::LocalGet(b.hi), I::I64Const(0), I::I64Ne, I::I32And]);
        self.trap_if();
        // Low words: (a1*B + a0) * (b1*B + b0), with B = 2^32.
        self.digit(a.lo, false);
        self.digit(b.lo, false);
        self.seq([I::I64Mul, I::LocalSet(p)]);
        self.digit(a.lo, false);
        self.digit(b.lo, true);
        self.push(I::I64Mul);
        self.digit(p, true);
        self.seq([I::I64Add, I::LocalSet(q)]);
        self.digit(a.lo, true);
        self.digit(b.lo, false);
        self.push(I::I64Mul);
        self.digit(q, false);
        self.seq([I::I64Add, I::LocalSet(t)]);
        self.digit(a.lo, true);
        self.digit(b.lo, true);
        self.push(I::I64Mul);
        self.digit(q, true);
        self.push(I::I64Add);
        self.digit(t, true);
        self.seq([I::I64Add, I::LocalSet(r.hi)]);
        self.seq([I::LocalGet(t), I::I64Const(32), I::I64Shl]);
        self.digit(p, false);
        self.seq([I::I64Or, I::LocalSet(r.lo)]);
        // At most one high word is nonzero; pair it with the other low word.
        self.seq([
            I::LocalGet(a.hi),
            I::LocalGet(b.hi),
            I::I64Or,
            I::LocalTee(m),
            I::I64Const(0),
            I::I64Ne,
            I::If(BlockType::Empty),
            I::LocalGet(a.lo),
            I::LocalGet(b.lo),
            I::LocalGet(a.hi),
            I::I64Eqz,
            I::Select,
            I::LocalTee(t),
            I::LocalGet(m),
            I::I64Mul,
            I::LocalTee(p),
            I::LocalGet(m),
            I::I64DivU,
            I::LocalGet(t),
            I::I64Ne,
            I::LocalGet(r.hi),
            I::LocalGet(p),
            I::I64Add,
            I::LocalTee(r.hi),
            I::LocalGet(p),
            I::I64LtU,
            I::I32Or,
        ]);
        self.trap_if();
        self.push(I::End);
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
        self.unpack_signed(0, a);
        self.unpack_signed(1, b);
        self.push(I::Block(BlockType::Empty));
        for op in [Arithmetic::Add, Arithmetic::Sub] {
            if !self.arithmetic.uses(op) {
                continue;
            }
            let only = self.arithmetic.helper_signed.is_some();
            if !only {
                self.opcode(op as u8);
                self.push(I::If(BlockType::Empty));
            }
            self.combine(a, b, r, op == Arithmetic::Add);
            self.seq([
                I::LocalGet(a.hi),
                I::LocalGet(r.hi),
                I::I64Xor,
                I::LocalGet(b.hi),
                I::LocalGet(if op == Arithmetic::Add { r.hi } else { a.hi }),
                I::I64Xor,
                I::I64And,
                I::I64Const(0),
                I::I64LtS,
            ]);
            self.trap_if();
            if !only {
                self.seq([I::Br(1), I::End]);
            }
        }
        let [mul, div, rem] =
            [Arithmetic::Mul, Arithmetic::Div, Arithmetic::Rem].map(|op| self.arithmetic.uses(op));
        if mul || div || rem {
            self.signed_product_or_quotient(a, b, r, mul, div || rem);
        }
        self.push(I::End);
        self.pack_signed(r);
    }

    fn signed_product_or_quotient(&mut self, a: Pair, b: Pair, r: Pair, mul: bool, divide: bool) {
        let sign = self.slot();
        self.seq([
            I::LocalGet(a.hi),
            I::LocalGet(b.hi),
            I::I64Xor,
            I::LocalSet(sign),
        ]);
        if self.arithmetic.uses(Arithmetic::Rem) {
            if !self.arithmetic.uses(Arithmetic::Div) {
                self.seq([I::LocalGet(a.hi), I::LocalSet(sign)]);
            } else {
                self.opcode(b'%');
                self.seq([
                    I::If(BlockType::Empty),
                    I::LocalGet(a.hi),
                    I::LocalSet(sign),
                    I::End,
                ]);
            }
        }
        for p in [a, b] {
            self.seq([I::LocalGet(p.hi), I::I64Const(0), I::I64LtS]);
            self.negate_if(p);
        }
        if mul && divide {
            self.opcode(b'*');
            self.push(I::If(BlockType::Empty));
        }
        if mul {
            self.multiply_magnitudes(a, b, r);
        }
        if mul && divide {
            self.push(I::Else);
        }
        if divide {
            self.divide_magnitudes(a, b, r);
        }
        if mul && divide {
            self.push(I::End);
        }
        self.apply_sign(r, sign);
    }

    fn apply_sign(&mut self, r: Pair, sign: u32) {
        // Magnitudes above MAX are invalid except exactly 2^127 when negative.
        self.seq([
            I::LocalGet(r.hi),
            I::I64Const(0),
            I::I64LtS,
            I::If(BlockType::Empty),
            I::LocalGet(r.hi),
            // The sign bit is set. Check all remaining bits.
            I::I64Const(1),
            I::I64Shl,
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
        ]);
        self.box_pair(r, 11, "obj_from_i128_pieces");
    }

    fn digit(&mut self, word: u32, upper: bool) {
        self.push(I::LocalGet(word));
        if upper {
            self.seq([I::I64Const(32), I::I64ShrU]);
        } else {
            self.seq([I::I32WrapI64, I::I64ExtendI32U]);
        }
    }

    // Compute a * digit + acc. Each partial sum is at most
    // (2^32-1)^2 + 2*(2^32-1) = 2^64-1, including the incoming carry.
    fn multiply_digit(&mut self, a: Pair, digit: u32, acc: Pair, add: bool) -> u32 {
        let carry = self.slot();
        for (src, dst) in [(a.lo, acc.lo), (a.hi, acc.hi)] {
            for upper in [false, true] {
                self.digit(src, upper);
                self.seq([I::LocalGet(digit), I::I64Mul]);
                if add {
                    self.digit(dst, upper);
                    self.push(I::I64Add);
                }
                if upper || src == a.hi {
                    self.seq([I::LocalGet(carry), I::I64Const(32), I::I64ShrU, I::I64Add]);
                }
                self.push(I::LocalTee(carry));
                if upper {
                    self.seq([I::I64Const(32), I::I64Shl, I::I64Or, I::LocalSet(dst)]);
                } else {
                    self.seq([I::I32WrapI64, I::I64ExtendI32U]);
                }
            }
        }
        self.seq([
            I::LocalGet(carry),
            I::I64Const(32),
            I::I64ShrU,
            I::LocalSet(carry),
        ]);
        carry
    }

    fn multiply_magnitudes(&mut self, a: Pair, b: Pair, r: Pair) {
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
        ]);
        self.multiply_words(a, b, r);
        self.push(I::End);
    }

    fn full_product(&mut self, lo: Pair, a: Pair, hi: Pair) {
        // Consume one digit of lo per iteration, replacing it with one
        // product digit. After four iterations hi:lo is the full product.
        let digit = self.slot();
        let count = self.start_loop(4);
        self.digit(lo.lo, false);
        self.push(I::LocalSet(digit));
        let carry = self.multiply_digit(a, digit, hi, true);
        for (dst, src) in [
            (lo.lo, lo.hi),
            (lo.hi, hi.lo),
            (hi.lo, hi.hi),
            (hi.hi, carry),
        ] {
            self.seq([
                I::LocalGet(dst),
                I::I64Const(32),
                I::I64ShrU,
                I::LocalGet(src),
                I::I64Const(32),
                I::I64Shl,
                I::I64Or,
                I::LocalSet(dst),
            ]);
        }
        self.end_loop(count);
    }

    fn divide_magnitudes(&mut self, a: Pair, b: Pair, r: Pair) {
        self.check_divisor(b, false);
        let div = self.arithmetic.uses(Arithmetic::Div);
        let rem = self.arithmetic.uses(Arithmetic::Rem);
        self.seq([
            I::LocalGet(a.hi),
            I::LocalGet(b.hi),
            I::I64Or,
            I::I64Eqz,
            I::If(BlockType::Empty),
        ]);
        if div && rem {
            self.opcode(b'%');
            self.push(I::If(BlockType::Result(I64)));
        }
        if rem {
            self.seq([I::LocalGet(a.lo), I::LocalGet(b.lo), I::I64RemU]);
        }
        if div && rem {
            self.push(I::Else);
        }
        if div {
            self.seq([I::LocalGet(a.lo), I::LocalGet(b.lo), I::I64DivU]);
        }
        if div && rem {
            self.push(I::End);
        }
        self.seq([I::LocalSet(r.lo), I::Else]);
        self.divide_digits(None, a, b, r);
        if div && rem {
            self.opcode(b'/');
            self.push(I::If(BlockType::Empty));
        }
        if div {
            self.seq([
                I::LocalGet(a.lo),
                I::LocalSet(r.lo),
                I::LocalGet(a.hi),
                I::LocalSet(r.hi),
            ]);
        }
        if div && rem {
            self.push(I::End);
        }
        self.push(I::End);
    }

    // Return x >> shift when the result fits one word and 1 <= shift <= 96.
    // WASM masks shift counts to six bits, including on the high-only path.
    fn prefix(&mut self, x: Pair, shift: u32) {
        self.seq([
            I::LocalGet(shift),
            I::I64Const(64),
            I::I64GeU,
            I::If(BlockType::Result(I64)),
            I::LocalGet(x.hi),
            I::LocalGet(shift),
            I::I64ShrU,
            I::Else,
            I::LocalGet(x.hi),
            I::I64Const(64),
            I::LocalGet(shift),
            I::I64Sub,
            I::I64Shl,
            I::LocalGet(x.lo),
            I::LocalGet(shift),
            I::I64ShrU,
            I::I64Or,
            I::End,
        ]);
    }

    // Shift one base-2^32 digit into the low end of a two-word register.
    fn append_digit(&mut self, x: Pair, digit: u32) {
        self.seq([I::LocalGet(x.hi), I::I64Const(32), I::I64Shl]);
        self.digit(x.lo, true);
        self.seq([
            I::I64Or,
            I::LocalSet(x.hi),
            I::LocalGet(x.lo),
            I::I64Const(32),
            I::I64Shl,
            I::LocalGet(digit),
            I::I64Or,
            I::LocalSet(x.lo),
        ]);
    }

    // Long division in base B=2^32. Shift the dividend out of high:low,
    // replacing the consumed digits with quotient digits. r starts at zero.
    fn divide_digits(&mut self, high: Option<Pair>, low: Pair, d: Pair, r: Pair) {
        let shift = self.slot();
        let divisor = self.slot();
        let digit = self.slot();
        let q = self.slot();
        // For a multi-digit divisor, keep its leading 32 bits and round up.
        self.seq([
            I::LocalGet(d.hi),
            I::I64Eqz,
            I::If(BlockType::Result(I64)),
            I::I64Const(32),
            I::LocalGet(d.lo),
            I::I64Clz,
            I::I64Sub,
            I::Else,
            I::I64Const(96),
            I::LocalGet(d.hi),
            I::I64Clz,
            I::I64Sub,
            I::End,
            I::LocalTee(shift),
            I::I64Const(0),
            I::I64GtS,
            I::If(BlockType::Empty),
        ]);
        self.prefix(d, shift);
        self.seq([I::I64Const(1), I::I64Add, I::LocalSet(divisor), I::End]);
        let Some(h) = high else {
            let count = self.start_loop(4);
            self.digit(low.hi, true);
            self.push(I::LocalSet(digit));
            self.divide_digit(d, r, digit, q, shift, divisor);
            self.append_digit(low, q);
            self.end_loop(count);
            return;
        };
        // A nonzero high quotient cannot narrow. Skip the upper four
        // digits entirely if they are already a valid remainder.
        self.less_unsigned(h, d);
        self.seq([
            I::If(BlockType::Result(I64)),
            I::LocalGet(h.lo),
            I::LocalSet(r.lo),
            I::LocalGet(h.hi),
            I::LocalSet(r.hi),
            I::I64Const(4),
            I::Else,
            I::LocalGet(3),
            I::I64Eqz,
        ]);
        self.trap_if();
        self.seq([I::I64Const(8), I::End]);
        let count = self.slot();
        self.seq([I::LocalSet(count), I::Loop(BlockType::Empty)]);
        self.seq([
            I::LocalGet(count),
            I::I64Const(4),
            I::I64GtU,
            I::If(BlockType::Result(I64)),
        ]);
        self.digit(h.hi, true);
        self.seq([I::I64Const(0), I::LocalSet(q)]);
        self.append_digit(h, q);
        self.push(I::Else);
        self.digit(low.hi, true);
        self.push(I::End);
        self.push(I::LocalSet(digit));
        self.divide_digit(d, r, digit, q, shift, divisor);
        self.seq([
            I::LocalGet(count),
            I::I64Const(4),
            I::I64LeU,
            I::If(BlockType::Empty),
        ]);
        self.append_digit(low, q);
        self.push(I::End);
        self.end_loop(count);
    }

    // Set q and r to the quotient and remainder of (r*B + digit) / d.
    // A zero prefix marks a single-digit divisor, where u64 suffices.
    fn divide_digit(&mut self, d: Pair, r: Pair, digit: u32, q: u32, shift: u32, divisor: u32) {
        let top = self.slot();
        let product = self.pair();
        self.seq([
            I::LocalGet(divisor),
            I::I64Eqz,
            I::If(BlockType::Empty),
            I::LocalGet(r.lo),
            I::I64Const(32),
            I::I64Shl,
            I::LocalGet(digit),
            I::I64Or,
            I::LocalTee(top),
            I::LocalGet(d.lo),
            I::I64DivU,
            I::LocalSet(q),
            I::LocalGet(top),
            I::LocalGet(d.lo),
            I::I64RemU,
            I::LocalSet(r.lo),
            I::Else,
        ]);
        // At scale 2^shift, floor(r / 2^shift) underestimates the exact
        // numerator (r + digit/B) by less than one unit, and divisor
        // overestimates d by at most one. Since d / 2^shift >= B/2 and
        // r < d, the quotient estimate is low by at most four.
        self.prefix(r, shift);
        self.seq([
            I::I64Const(32),
            I::I64Shl,
            I::LocalGet(divisor),
            I::I64DivU,
            I::LocalSet(q),
        ]);
        self.digit(r.hi, true);
        self.push(I::LocalSet(top));
        self.append_digit(r, digit);
        let carry = self.multiply_digit(d, q, product, false);
        self.seq([I::LocalGet(top), I::LocalGet(carry), I::I64Sub]);
        self.less_unsigned(r, product);
        self.seq([I::I64ExtendI32U, I::I64Sub, I::LocalSet(top)]);
        self.combine(r, product, r, false);
        // Retain the extra digit above bit 127 until r < d again. Make
        // the four-correction bound explicit in the emitted loop too.
        self.push(I::Block(BlockType::Empty));
        let corrections = self.start_loop(4);
        // Subtract the borrow first. A negative high digit means the
        // remainder is already less than d; leave the low words intact.
        self.push(I::LocalGet(top));
        self.less_unsigned(r, d);
        self.seq([
            I::I64ExtendI32U,
            I::I64Sub,
            I::LocalTee(top),
            I::I64Const(0),
            I::I64LtS,
            I::BrIf(1),
        ]);
        self.combine(r, d, r, false);
        self.seq([I::LocalGet(q), I::I64Const(1), I::I64Add, I::LocalSet(q)]);
        self.end_loop(corrections);
        self.seq([I::End, I::End]);
    }

    fn check_divisor(&mut self, d: Pair, product: bool) {
        // Preserve the host error identity without sending operands to the
        // host. Only the exceptional path calls the host, with two zeroes.
        self.seq([
            I::LocalGet(d.hi),
            I::LocalGet(d.lo),
            I::I64Or,
            I::I64Eqz,
            I::If(BlockType::Empty),
        ]);
        if !product
            && self
                .arithmetic
                .wide
                .get(&(Arithmetic::Div, true))
                .is_some_and(|&n| n >= 8)
        {
            // The former shared immediate division trapped in WASM.
            if self.arithmetic.helper_signed.is_some() && !self.arithmetic.uses(Arithmetic::Rem) {
                self.seq([I::LocalGet(0), I::I64Const(64), I::I64And, I::I64Eqz]);
            } else {
                self.opcode(b'/');
                self.seq([
                    I::LocalGet(0),
                    I::I64Const(64),
                    I::I64And,
                    I::I64Eqz,
                    I::I32And,
                ]);
            }
            self.push(I::BrIf(0));
        }
        if self.arithmetic.helper_signed == Some(false) {
            self.seq([I::I64Const(12), I::I64Const(268)]);
            self.host("u256_sub");
        } else {
            self.seq([I::I64Const(13), I::I64Const(13)]);
            self.host("i256_div");
        }
        self.seq([I::Unreachable, I::End]);
    }

    fn start_loop(&mut self, count: i64) -> u32 {
        let bits = self.slot();
        self.seq([
            I::I64Const(count),
            I::LocalSet(bits),
            I::Loop(BlockType::Empty),
        ]);
        bits
    }

    fn end_loop(&mut self, bits: u32) {
        self.seq([
            I::LocalGet(bits),
            I::I64Const(1),
            I::I64Sub,
            I::LocalTee(bits),
            I::I32WrapI64,
            I::BrIf(0),
            I::End,
        ]);
    }

    pub(super) fn native_product(&mut self) {
        let (lo, y, d, hi, r) = (
            self.pair(),
            self.pair(),
            self.pair(),
            self.pair(),
            self.pair(),
        );
        let sign = self.slot();
        for (arg, p) in [(0, lo), (1, y), (2, d)] {
            self.unpack_signed(arg, p);
        }
        let divisor_sign = self.slot();
        self.check_divisor(d, true);
        self.seq([
            I::LocalGet(lo.hi),
            I::LocalGet(y.hi),
            I::I64Xor,
            I::LocalSet(sign),
            I::LocalGet(d.hi),
            I::LocalSet(divisor_sign),
        ]);
        for p in [lo, y, d] {
            self.seq([I::LocalGet(p.hi), I::I64Const(0), I::I64LtS]);
            self.negate_if(p);
        }
        self.full_product(lo, y, hi);
        self.divide_digits(Some(hi), lo, d, r);
        self.seq([
            I::LocalGet(3),
            I::I64Eqz,
            I::If(BlockType::Empty),
            I::LocalGet(sign),
            I::LocalGet(divisor_sign),
            I::I64Xor,
            I::LocalSet(sign),
        ]);
        self.apply_sign(lo, sign);
        self.pack_signed(lo);
        self.seq([I::Return, I::End]);
        // Euclidean remainder uses |d| - r for a negative, nonexact product.
        self.seq([
            I::LocalGet(sign),
            I::I64Const(0),
            I::I64LtS,
            I::LocalGet(r.hi),
            I::LocalGet(r.lo),
            I::I64Or,
            I::I64Eqz,
            I::I32Eqz,
            I::I32And,
            I::If(BlockType::Empty),
        ]);
        self.combine(d, r, r, false);
        self.push(I::End);
        self.pack_signed(r);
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
