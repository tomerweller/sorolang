//! Mathematical integers on the rule stack: four little-endian base-2^32
//! digits and a signed extension word (0 or -1), all stored in i64s.
//! Keep a symmetric range so negation and absolute value are always exact.
//! No division, trapping instructions or assumptions in the arithmetic.
use super::{RuleBuilder, ValSort};
use crate::{ir::Type, syntax::BinaryOp};
use wasm_encoder::{Instruction as I, ValType};

const MASK: i64 = u32::MAX as i64;
type Words = [u32; 5]; // WASM local indices

pub(in crate::certora) fn literal(text: &str) -> Option<(bool, u128)> {
    let negative = text.starts_with('-');
    let n = text.strip_prefix('-').unwrap_or(text).parse().ok()?;
    Some((negative && n != 0, n))
}

impl RuleBuilder<'_> {
    pub(super) fn push_integer(&mut self, negative: bool, magnitude: u128) {
        let bits = if negative {
            magnitude.wrapping_neg()
        } else {
            magnitude
        };
        for i in 0..4 {
            self.emit(I::I64Const((bits >> (32 * i)) as u32 as i64));
        }
        self.emit(I::I64Const(-i64::from(negative)));
    }

    // The low 64 bits are on the stack. Only i128 objects supply a high half.
    pub(super) fn extend_integer(&mut self, sort: ValSort, high: Option<u32>) {
        let lo = self.local(ValType::I64);
        self.emit(I::LocalSet(lo));
        let hi = high.unwrap_or_else(|| {
            let hi = self.local(ValType::I64);
            if matches!(sort, ValSort::U32 | ValSort::U64) {
                self.emit(I::I64Const(0));
            } else {
                self.seq(&[I::LocalGet(lo), I::I64Const(63), I::I64ShrS]);
            }
            self.emit(I::LocalSet(hi));
            hi
        });
        for half in [lo, hi] {
            self.seq(&[
                I::LocalGet(half),
                I::I64Const(MASK),
                I::I64And,
                I::LocalGet(half),
                I::I64Const(32),
                I::I64ShrU,
            ]);
        }
        self.seq(&[I::LocalGet(hi), I::I64Const(63), I::I64ShrS]);
    }

    fn words(&mut self) -> Words {
        std::array::from_fn(|_| self.local(ValType::I64))
    }

    pub(super) fn pop_integer(&mut self) -> Words {
        let words = self.words();
        for &w in words.iter().rev() {
            self.emit(I::LocalSet(w));
        }
        words
    }

    pub(super) fn load_integer(&mut self, words: Words) {
        for w in words {
            self.emit(I::LocalGet(w));
        }
    }

    fn compare(&mut self, a: Words, b: Words, op: BinaryOp) {
        if matches!(op, BinaryOp::Eq | BinaryOp::Ne) {
            for i in 0..5 {
                self.seq(&[I::LocalGet(a[i]), I::LocalGet(b[i]), I::I64Eq]);
                if i != 0 {
                    self.emit(I::I32And);
                }
            }
            if op == BinaryOp::Ne {
                self.emit(I::I32Eqz);
            }
            return;
        }
        // More significant unequal digits override the lower comparison.
        let (a, b) = if matches!(op, BinaryOp::Gt | BinaryOp::Ge) {
            (b, a)
        } else {
            (a, b)
        };
        self.emit(I::I32Const(i32::from(matches!(
            op,
            BinaryOp::Le | BinaryOp::Ge
        ))));
        for i in 0..5 {
            self.seq(&[
                I::LocalGet(a[i]),
                I::LocalGet(b[i]),
                I::I64LtS,
                I::LocalGet(a[i]),
                I::LocalGet(b[i]),
                I::I64Eq,
                I::Select,
            ]);
        }
    }

    pub(super) fn integer_fits(&mut self, ty: &Type) -> Option<()> {
        let signed = ty.is_signed();
        let magnitude_bits = ty.integer_bits()? - usize::from(signed);
        let end = 1u128.checked_shl(magnitude_bits as u32)?;
        let x = self.pop_integer();
        self.push_integer(signed, if signed { end } else { 0 });
        let min = self.pop_integer();
        self.compare(min, x, BinaryOp::Le);
        self.push_integer(false, end - 1);
        let max = self.pop_integer();
        self.compare(x, max, BinaryOp::Le);
        self.emit(I::I32And);
        Some(())
    }

    // Split a signed column sum into its low digit and carry (or borrow).
    fn split(&mut self, digit: u32, carry: u32) {
        self.seq(&[
            I::LocalTee(carry),
            I::I64Const(MASK),
            I::I64And,
            I::LocalSet(digit),
            I::LocalGet(carry),
            I::I64Const(32),
            I::I64ShrS,
            I::LocalSet(carry),
        ]);
    }

    fn add_sub(&mut self, a: Words, b: Words, subtract: bool) -> Words {
        let out = self.words();
        let carry = self.local(ValType::I64); // initially zero
        for i in 0..5 {
            self.seq(&[
                I::LocalGet(a[i]),
                I::LocalGet(b[i]),
                if subtract { I::I64Sub } else { I::I64Add },
                I::LocalGet(carry),
                I::I64Add,
            ]);
            if i < 4 {
                self.split(out[i], carry);
            } else {
                self.emit(I::LocalSet(out[i]));
            }
        }
        // Extension must be zero, or -1 with nonzero low bits (exclude -2^128).
        self.seq(&[
            I::LocalGet(out[4]),
            I::I64Eqz,
            I::LocalGet(out[4]),
            I::I64Const(-1),
            I::I64Eq,
            I::LocalGet(out[0]),
            I::LocalGet(out[1]),
            I::I64Or,
            I::LocalGet(out[2]),
            I::I64Or,
            I::LocalGet(out[3]),
            I::I64Or,
            I::I64Const(0),
            I::I64Ne,
            I::I32And,
            I::I32Or,
        ]);
        self.record_check();
        out
    }

    // (x XOR mask) - mask, for a sign mask of zero or -1.
    fn apply_sign(&mut self, x: Words, mask: u32) -> Words {
        let out = self.words();
        let carry = self.local(ValType::I64);
        self.seq(&[
            I::I64Const(0),
            I::LocalGet(mask),
            I::I64Sub,
            I::LocalSet(carry),
        ]);
        for i in 0..5 {
            self.seq(&[I::LocalGet(x[i]), I::LocalGet(mask), I::I64Xor]);
            if i < 4 {
                self.seq(&[I::I64Const(MASK), I::I64And]);
            }
            self.seq(&[I::LocalGet(carry), I::I64Add]);
            if i < 4 {
                self.split(out[i], carry);
            } else {
                self.emit(I::LocalSet(out[i]));
            }
        }
        out
    }

    fn multiply(&mut self, a: Words, b: Words) -> Words {
        let sign = self.local(ValType::I64);
        self.seq(&[
            I::LocalGet(a[4]),
            I::LocalGet(b[4]),
            I::I64Xor,
            I::LocalSet(sign),
        ]);
        let a = self.apply_sign(a, a[4]);
        let b = self.apply_sign(b, b[4]);
        let product = self.words(); // zero-initialized, including sign
        for (i, &x) in a[..4].iter().enumerate() {
            let carry = self.local(ValType::I64);
            for (j, &y) in b[..4].iter().enumerate() {
                // Nonnegative partial products above bit 127 cannot cancel.
                self.seq(&[I::LocalGet(x), I::LocalGet(y), I::I64Mul]);
                if i + j >= 4 {
                    self.emit(I::I64Eqz);
                    self.record_check();
                    continue;
                }
                // MASK² + 2*MASK = u64::MAX. Carry is unsigned here.
                let digit = product[i + j];
                self.seq(&[
                    I::LocalGet(digit),
                    I::I64Add,
                    I::LocalGet(carry),
                    I::I64Add,
                    I::LocalTee(carry),
                    I::I64Const(MASK),
                    I::I64And,
                    I::LocalSet(digit),
                    I::LocalGet(carry),
                    I::I64Const(32),
                    I::I64ShrU,
                    I::LocalSet(carry),
                ]);
            }
            self.seq(&[I::LocalGet(carry), I::I64Eqz]);
            self.record_check();
        }
        self.apply_sign(product, sign)
    }

    pub(super) fn integer_binary(&mut self, op: BinaryOp) -> Option<ValSort> {
        let b = self.pop_integer();
        let a = self.pop_integer();
        let out = match op {
            BinaryOp::Add | BinaryOp::Sub => self.add_sub(a, b, op == BinaryOp::Sub),
            BinaryOp::Mul => self.multiply(a, b),
            BinaryOp::Eq
            | BinaryOp::Ne
            | BinaryOp::Lt
            | BinaryOp::Le
            | BinaryOp::Gt
            | BinaryOp::Ge => {
                self.compare(a, b, op);
                return Some(ValSort::Bool);
            }
            _ => return None,
        };
        self.load_integer(out);
        Some(ValSort::I128)
    }

    pub(super) fn negate_integer(&mut self) {
        let x = self.pop_integer();
        let minus_one = self.local(ValType::I64);
        self.seq(&[I::I64Const(-1), I::LocalSet(minus_one)]);
        let out = self.apply_sign(x, minus_one);
        self.load_integer(out);
    }
}
