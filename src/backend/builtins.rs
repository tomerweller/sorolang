use super::*;
use crate::ir::{Kind, Op as B};

pub(super) fn val(x: usize) -> I<'static> {
    I::I64Const(((x as i64) << 32) | 4)
}

fn mem(offset: usize) -> MemArg {
    MemArg {
        offset: offset as u64,
        align: 0,
        target: MemArgTarget::Memory(0),
        ordering: None,
    }
}

impl Lower<'_> {
    // Reuse the lookup's scratch slots for eager temporaries. Only local
    // reads may move before a binding, never calls, projections or traps.
    fn bound_lookup<'a>(&self, expr: &'a Expr) -> Option<[&'a Expr; 3]> {
        let name = expr.op.strip_prefix("bind:")?;
        let next = &expr.args[1];
        let (table, fallback, body) = if let Some(second) = next.op.strip_prefix("bind:") {
            fn uses(e: &Expr, name: &str) -> bool {
                e.op == name || e.args.iter().any(|a| uses(a, name))
            }
            if uses(&next.args[0], name) {
                return None;
            }
            (
                Some((&expr.args[0], name)),
                (&next.args[0], second),
                &next.args[1],
            )
        } else {
            (None, (&expr.args[0], name), next)
        };
        if body.kind() != Kind::Builtin(B::LookupOr) {
            return None;
        }
        let [map, key, default] = body.args.as_slice() else {
            return None;
        };
        if !body.args.iter().all(|a| a.kind() == Kind::Value)
            || !self.locals.contains_key(&key.op)
            || default.op != fallback.1
        {
            return None;
        }
        let map = match table {
            Some((value, name)) if map.op == name => value,
            None if self.locals.contains_key(&map.op) => map,
            _ => return None,
        };
        Some([map, key, fallback.0])
    }
    fn byte_literal(&mut self, data: impl IntoIterator<Item = u8>) {
        let offset = self.literals.len();
        self.literals.extend(data);
        self.seq([val(offset), val(self.literals.len() - offset)]);
        self.host("bytes_new_from_linear_memory");
    }

    // Most entries of the partial rounds are zero. Materialize those as
    // immediate Vals instead of copying and decoding a dense XDR matrix on
    // every invocation. Keep the canonical table as the only source of data.
    fn bn_rounds(&mut self, data: &[u8]) {
        use soroban_env_common::xdr::{Limits, ReadXdr, ScVal};
        let ScVal::Vec(Some(rows)) = ScVal::from_xdr(data, Limits::none()).unwrap() else {
            unreachable!()
        };
        // The four-argument vector helper uses the first four scratch words.
        // Park each completed row above them until we build the outer vector.
        const WIDTH: usize = 4;
        *self.scratch = (*self.scratch).max((WIDTH + rows.len()) * 8);
        for (i, row) in rows.iter().enumerate() {
            let ScVal::Vec(Some(cols)) = row else {
                unreachable!()
            };
            assert_eq!(cols.len(), WIDTH);
            self.ops.push(Op::Scratch((WIDTH + i) * 8));
            for col in cols.iter() {
                let ScVal::U256(p) = col else { unreachable!() };
                if *p == Default::default() {
                    self.push(I::I64Const(12));
                } else {
                    for limb in [p.hi_hi, p.hi_lo, p.lo_hi, p.lo_lo] {
                        self.push(I::I64Const(limb as i64));
                    }
                    self.host("obj_from_u256_pieces");
                }
            }
            self.ops.push(Op::Convert(Conversion::Key(WIDTH as u32)));
            self.push(I::I64Store(mem(0)));
        }
        self.ops.push(Op::ScratchVal(WIDTH * 8));
        self.push(val(rows.len()));
        self.host("vec_new_from_linear_memory");
    }

    pub(super) fn builtin(&mut self, op: B, e: &Expr) -> Result<()> {
        let a = &e.args;
        match op {
            B::G1Neg => self.negate_y(&a[0])?,
            B::Base64url32 => {
                self.expr(&a[0])?;
                self.base64url32();
            }
            _ if let Some((_, data)) = crate::poseidon::TABLES
                .iter()
                .find(|(name, _)| e.op.strip_prefix('@') == Some(*name)) =>
            {
                // Only include the matrices in contracts using this preset.
                if matches!(op, B::BnRounds4) {
                    self.bn_rounds(data);
                } else {
                    self.byte_literal(data.iter().copied());
                    self.host("deserialize_from_bytes");
                }
            }
            B::Hex => {
                let digits = &a[0].op[1..a[0].op.len() - 1];
                self.byte_literal(
                    (0..digits.len())
                        .step_by(2)
                        .map(|i| u8::from_str_radix(&digits[i..i + 2], 16).unwrap()),
                );
            }
            B::Shl256 | B::Shr256 => {
                self.expr(&a[0])?;
                self.expr(&a[1])?;
                self.host(if matches!(op, B::Shl256) {
                    "u256_shl"
                } else {
                    "u256_shr"
                });
            }
            B::WrappingAdd => {
                let (x, y, sum) = (self.slot(), self.slot(), self.slot());
                for (arg, slot) in a.iter().zip([x, y]) {
                    self.expr(arg)?;
                    self.push(I::LocalTee(slot));
                }
                self.host("u256_checked_add");
                self.seq([
                    I::LocalTee(sum),
                    I::I64Const(2),
                    I::I64Eq,
                    I::If(BlockType::Result(I64)),
                    I::LocalGet(y),
                ]);
                // On overflow y > MAX - x, so y - (MAX - x) - 1 fits.
                for _ in 0..4 {
                    self.push(I::I64Const(-1));
                }
                self.host("obj_from_u256_pieces");
                self.push(I::LocalGet(x));
                self.host("u256_sub");
                self.host("u256_sub");
                self.push(I::I64Const(268));
                self.host("u256_sub");
                self.seq([I::Else, I::LocalGet(sum), I::End]);
            }
            B::Log => self.diagnostic(&a[0].op[1..a[0].op.len() - 1], Some(&a[1]))?,
            B::LeadingZeros => {
                self.expr(&a[0])?;
                self.seq([
                    I::I64Const(32),
                    I::I64ShrU,
                    I::I32WrapI64,
                    I::I32Clz,
                    I::I64ExtendI32U,
                    I::I64Const(32),
                    I::I64Shl,
                    I::I64Const(4),
                    I::I64Or,
                ]);
            }
            B::BitOr | B::BitAnd => {
                // Both u32 operands carry the same tag, so it survives AND/OR.
                self.expr(&a[0])?;
                self.expr(&a[1])?;
                self.push(if op == B::BitOr { I::I64Or } else { I::I64And });
            }
            B::BitXor => {
                self.expr(&a[0])?;
                self.expr(&a[1])?;
                self.seq([I::I64Xor, I::I64Const(4), I::I64Or]);
            }
            B::BitNot => {
                self.expr(&a[0])?;
                self.seq([I::I64Const(-4294967296), I::I64Xor]);
            }
            B::ShiftRight | B::ShiftLeft => {
                let count = self.slot();
                self.expr(&a[0])?;
                if op == B::ShiftLeft {
                    self.seq([I::I64Const(-4294967296), I::I64And]);
                }
                self.expr(&a[1])?;
                self.seq([
                    I::I64Const(32),
                    I::I64ShrU,
                    I::LocalTee(count),
                    I::I64Const(32),
                    I::I64GeU,
                ]);
                self.trap_if();
                self.push(I::LocalGet(count));
                if op == B::ShiftLeft {
                    self.push(I::I64Shl);
                } else {
                    self.seq([I::I64ShrU, I::I64Const(-4294967296), I::I64And]);
                }
                self.seq([I::I64Const(4), I::I64Or]);
            }
            B::IsMap => {
                self.expr(&a[0])?;
                self.seq([
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(76),
                    I::I64Eq,
                    I::I64ExtendI32U,
                ]);
            }
            B::IsBool => {
                self.expr(&a[0])?;
                self.seq([I::I64Const(1), I::I64LeU, I::I64ExtendI32U]);
            }
            B::IsI128 => {
                self.expr(&a[0])?;
                self.tags(11, 69);
                self.seq([I::I32Eqz, I::I64ExtendI32U]);
            }
            B::IsSome => {
                self.expr(&a[0])?;
                self.seq([I::I64Const(2), I::I64Ne, I::I64ExtendI32U]);
            }
            B::Some => {
                self.expr(&a[0])?;
            }
            B::None => self.push(I::I64Const(2)),
            B::Unwrap => {
                let v = self.slot();
                self.expr(&a[0])?;
                self.seq([I::LocalTee(v), I::I64Const(2), I::I64Eq]);
                self.trap_if();
                self.push(I::LocalGet(v));
            }
            B::Wide => {
                self.expr(&a[0])?;
                let t = a[0].ty().as_str();
                if matches!(t, "u32" | "i32") {
                    self.seq([
                        I::I64Const(32),
                        if t == "i32" { I::I64ShrS } else { I::I64ShrU },
                        I::I64Const(8),
                        I::I64Shl,
                        I::I64Const(11),
                        I::I64Or,
                    ]);
                } else if t == "i64" {
                    let v = self.slot();
                    self.push(I::LocalSet(v));
                    self.unbox_word(v, true);
                    self.seq([I::LocalTee(v), I::I64Const(63), I::I64ShrS, I::LocalGet(v)]);
                    self.host("obj_from_i128_pieces");
                } else {
                    let v = self.slot();
                    self.push(I::LocalSet(v));
                    self.unbox_word(v, false);
                    self.seq([
                        I::LocalTee(v),
                        I::I64Const(1 << 55),
                        I::I64LtU,
                        I::If(BlockType::Result(I64)),
                        I::LocalGet(v),
                        I::I64Const(8),
                        I::I64Shl,
                        I::I64Const(11),
                        I::I64Or,
                        I::Else,
                        I::I64Const(0),
                        I::LocalGet(v),
                    ]);
                    self.host("obj_from_i128_pieces");
                    self.push(I::End);
                }
            }
            B::MulDiv | B::MulRem => {
                if self.arithmetic.get("product").is_some_and(|&n| n >= 12) {
                    for arg in a {
                        self.expr(arg)?;
                    }
                    self.push(I::I64Const((op == B::MulRem) as i64));
                    self.ops.push(Op::Convert(Conversion::Product));
                    return Ok(());
                }
                for (i, arg) in a.iter().enumerate() {
                    self.expr(arg)?;
                    self.ops.push(Op::Convert(Conversion::Widen));
                    if i == 1 {
                        self.host("i256_mul");
                    }
                }
                self.host(if op == B::MulDiv {
                    "i256_div"
                } else {
                    "i256_rem_euclid"
                });
                self.ops.push(Op::Convert(Conversion::Narrow));
            }
            B::AsI128 => {
                let value = self.slot();
                let high = self.slot();
                self.expr(&a[0])?;
                // Small unsigned values have one more payload bit than small
                // signed values. Let the host choose the result representation.
                self.seq([
                    I::LocalTee(value),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(10),
                    I::I64Eq,
                    I::If(BlockType::Result(I64)),
                    I::I64Const(0),
                    I::LocalGet(value),
                    I::I64Const(8),
                    I::I64ShrU,
                ]);
                self.host("obj_from_i128_pieces");
                self.seq([I::Else, I::LocalGet(value)]);
                self.host("obj_to_u128_hi64");
                self.seq([I::LocalTee(high), I::I64Const(0), I::I64LtS]);
                self.trap_if();
                self.seq([I::LocalGet(high), I::LocalGet(value)]);
                self.host("obj_to_u128_lo64");
                self.host("obj_from_i128_pieces");
                self.push(I::End);
            }
            B::AsU256 | B::AsI256 | B::NarrowU128 | B::NarrowI128 => {
                self.expr(&a[0])?;
                self.ops.push(Op::Convert(match op {
                    B::AsU256 => Conversion::WidenUnsigned,
                    B::AsI256 => Conversion::Widen,
                    B::NarrowU128 => Conversion::NarrowUnsigned,
                    _ => Conversion::Narrow,
                }));
            }
            B::AsU128 => {
                self.expr(&a[0])?;
                self.ops.push(Op::Convert(Conversion::ToUnsigned));
            }
            B::AsI32 | B::AsI64 => {
                let (v, hi) = (self.slot(), self.slot());
                self.expr(&a[0])?;
                self.seq([
                    I::LocalTee(v),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(11),
                    I::I64Eq,
                    I::If(BlockType::Result(I64)),
                    I::LocalGet(v),
                    I::I64Const(8),
                    I::I64ShrS,
                    I::Else,
                    I::LocalGet(v),
                ]);
                self.host("obj_to_i128_hi64");
                self.seq([I::LocalSet(hi), I::LocalGet(v)]);
                self.host("obj_to_i128_lo64");
                self.seq([
                    I::LocalTee(v),
                    I::I64Const(63),
                    I::I64ShrS,
                    I::LocalGet(hi),
                    I::I64Ne,
                ]);
                self.trap_if();
                self.seq([I::LocalGet(v), I::End]);
                if op == B::AsI64 {
                    self.host("obj_from_i64");
                } else {
                    self.seq([
                        I::LocalTee(v),
                        I::I32WrapI64,
                        I::I64ExtendI32S,
                        I::LocalGet(v),
                        I::I64Ne,
                    ]);
                    self.trap_if();
                    self.seq([
                        I::LocalGet(v),
                        I::I64Const(32),
                        I::I64Shl,
                        I::I64Const(5),
                        I::I64Or,
                    ]);
                }
            }
            B::AsU32 => {
                // Limb conversions can produce an object even for small values.
                let v = self.slot();
                self.expr(&a[0])?;
                self.seq([
                    I::LocalTee(v),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(11),
                    I::I64Eq,
                    I::If(BlockType::Result(I64)),
                    I::LocalGet(v),
                    I::I64Const(8),
                    I::I64ShrS,
                    I::Else,
                    I::LocalGet(v),
                ]);
                self.host("obj_to_i128_hi64");
                self.seq([I::I64Const(0), I::I64Ne]);
                self.trap_if();
                self.push(I::LocalGet(v));
                self.host("obj_to_i128_lo64");
                self.seq([I::End, I::LocalTee(v), I::I64Const(1 << 32), I::I64GeU]);
                self.trap_if();
                self.seq([
                    I::LocalGet(v),
                    I::I64Const(32),
                    I::I64Shl,
                    I::I64Const(4),
                    I::I64Or,
                ]);
            }
            B::AsU64 => {
                let v = self.slot();
                self.expr(&a[0])?;
                self.seq([
                    I::LocalTee(v),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(11),
                    I::I64Eq,
                    I::If(BlockType::Result(I64)),
                    I::LocalGet(v),
                    I::I64Const(0),
                    I::I64LtS,
                ]);
                self.trap_if();
                self.seq([
                    I::LocalGet(v),
                    I::I64Const(5),
                    I::I64Sub,
                    I::Else,
                    I::LocalGet(v),
                ]);
                self.host("obj_to_i128_hi64");
                self.seq([I::I64Const(0), I::I64Ne]);
                self.trap_if();
                self.push(I::LocalGet(v));
                self.host("obj_to_i128_lo64");
                self.push(I::LocalSet(v));
                self.box_u64(v);
                self.push(I::End);
            }
            B::EmptyVec => self.host("vec_new"),
            B::EmptyMap => self.host("map_new"),
            B::Project(index) => {
                // A host tuple is a vector. Check its arity and all fields,
                // including those the caller does not project.
                let fields: Vec<String> = if let crate::ir::Shape::Tuple(fs) = &a[0].ty().shape {
                    fs.iter().map(|t| t.as_str().into()).collect()
                } else if let Some(Schema::Tuple(fs)) =
                    self.contract.schemas.get(a[0].ty().as_str())
                {
                    fs.clone()
                } else {
                    unreachable!()
                };
                let v = self.slot();
                self.expr(&a[0])?;
                self.push(I::LocalTee(v));
                self.host("vec_len");
                self.seq([val(fields.len()), I::I64Ne]);
                self.trap_if();
                for (i, ty) in fields.iter().enumerate() {
                    self.seq([I::LocalGet(v), val(i)]);
                    self.host("vec_get");
                    if i == index {
                        let field = self.slot();
                        self.push(I::LocalTee(field));
                        self.validate(ty);
                        self.push(I::LocalGet(field));
                    } else {
                        self.validate(ty);
                    }
                }
            }
            B::PlusSeconds => {
                let (time, sum) = (self.slot(), self.slot());
                self.expr(&a[0])?;
                self.push(I::LocalSet(time));
                self.unbox_word(time, false);
                self.push(I::LocalTee(time));
                self.expr(&a[1])?;
                self.seq([
                    I::I64Const(32),
                    I::I64ShrU,
                    I::I64Add,
                    I::LocalTee(sum),
                    I::LocalGet(time),
                    I::I64LtU,
                ]);
                self.trap_if();
                self.box_u64(sum);
            }
            B::Bytes | B::Utf8 => {
                self.expr(&a[0])?;
                let (host, fallback) = if op == B::Utf8 {
                    ("bytes_to_string", Conversion::BytesToString)
                } else if a[0].ty().as_str() == "String" {
                    ("string_to_bytes", Conversion::StringToBytes)
                } else {
                    return Ok(());
                };
                if crate::abi::available(host, self.protocol) {
                    self.host(host);
                } else {
                    self.ops.push(Op::Convert(fallback));
                }
            }
            B::Deploy
                if !crate::abi::available("create_contract_with_constructor", self.protocol)
                    && a[2].kind() == crate::ir::Kind::Builtin(B::EmptyVec) =>
            {
                // Only this constructor argument is known empty and effect-free.
                self.host("get_current_contract_address");
                self.expr(&a[0])?;
                self.expr(&a[1])?;
                self.host("create_contract");
            }
            B::Put => {
                for arg in a {
                    self.expr(arg)?;
                }
                self.host("map_put")
            }
            B::HasKey => {
                self.expr(&a[0])?;
                self.expr(&a[1])?;
                self.host("map_has");
            }
            B::OrElse => {
                let v = self.slot();
                self.expr(&a[0])?;
                self.seq([
                    I::LocalTee(v),
                    I::I64Const(2),
                    I::I64Eq,
                    I::If(BlockType::Result(I64)),
                ]);
                self.expr(&a[1])?;
                self.seq([I::Else, I::LocalGet(v), I::End]);
            }
            B::Bind | B::LookupOr => {
                let bound = self.bound_lookup(e);
                if op == B::Bind && bound.is_none() {
                    self.expr(&a[0])?;
                    let name = &e.op[5..];
                    let slot = self.slot();
                    self.push(I::LocalSet(slot));
                    self.locals.insert(name.into(), slot);
                    self.expr(&a[1])?;
                    self.locals.remove(name);
                    return Ok(());
                }
                let a = bound.unwrap_or_else(|| [&a[0], &a[1], &a[2]]);
                let (m, k, d) = (self.slot(), self.slot(), self.slot());
                // An immediate constant can occupy the result slot across
                // map_has. Never hoist a conversion, allocation or host call.
                let immediate = match a[2].kind() {
                    crate::ir::Kind::Builtin(B::None | B::Unit | B::VoidVal) => true,
                    crate::ir::Kind::Value => {
                        matches!(a[2].op.as_str(), "true" | "false")
                            || (matches!(
                                a[2].ty().as_str(),
                                "u32" | "i32" | "u64" | "i64" | "i128" | "u128"
                            ) && a[2]
                                .op
                                .split(['i', 'u'])
                                .next()
                                .unwrap()
                                .parse::<i32>()
                                .is_ok())
                    }
                    _ => false,
                };
                let lazy = bound.is_none() && !immediate;
                for (arg, slot) in a.iter().take(if lazy { 2 } else { 3 }).zip([m, k, d]) {
                    self.expr(arg)?;
                    self.push(I::LocalSet(slot));
                }
                self.seq([I::LocalGet(m), I::LocalGet(k)]);
                self.host("map_has");
                self.seq([
                    I::I32WrapI64,
                    I::If(BlockType::Result(I64)),
                    I::LocalGet(m),
                    I::LocalGet(k),
                ]);
                self.host("map_get");
                self.push(I::Else);
                if lazy {
                    self.expr(a[2])?
                } else {
                    self.push(I::LocalGet(d))
                }
                self.push(I::End);
                self.push(I::LocalTee(d));
                self.validate(e.ty());
                self.push(I::LocalGet(d));
            }
            B::Reverse => {
                let (input, output, index) = (self.slot(), self.slot(), self.slot());
                self.expr(&a[0])?;
                self.push(I::LocalTee(input));
                self.host("bytes_len");
                self.push(I::LocalSet(index));
                self.host("bytes_new");
                self.seq([
                    I::LocalSet(output),
                    I::Block(BlockType::Empty),
                    I::Loop(BlockType::Empty),
                    I::LocalGet(index),
                    I::I64Const(4),
                    I::I64Eq,
                    I::BrIf(1),
                    I::LocalGet(output),
                    I::LocalGet(input),
                    I::LocalGet(index),
                    I::I64Const(1 << 32),
                    I::I64Sub,
                    I::LocalTee(index),
                ]);
                self.host("bytes_get");
                self.host("bytes_push");
                self.seq([
                    I::LocalSet(output),
                    I::Br(0),
                    I::End,
                    I::End,
                    I::LocalGet(output),
                ]);
            }
            B::Unpack => {
                let name = a[0].ty().as_str();
                let index = self
                    .contract
                    .records
                    .keys()
                    .position(|n| n == name)
                    .unwrap();
                self.expr(&a[0])?;
                let source = match self.ops.last() {
                    Some(Op::Wasm(I::LocalGet(slot)))
                        if self.locals.values().any(|i| i == slot)
                            || self.fields.values().any(|(i, _)| i == slot) =>
                    {
                        Some(*slot)
                    }
                    _ => None,
                };
                self.ops.push(Op::Convert(Conversion::Unpack(index)));
                if let Some(slot) = source {
                    let mut fields = self.contract.records[name].iter().collect::<Vec<_>>();
                    fields.sort();
                    for (i, (field, _)) in fields.into_iter().enumerate() {
                        let key = (slot, field.clone());
                        if self.fields.contains_key(&key) {
                            continue;
                        }
                        self.scratch_field(i);
                        let saved = self.slot();
                        self.push(I::LocalSet(saved));
                        self.fields.insert(key, (saved, self.depth));
                    }
                }
            }
            B::Decode | B::Fixed => {
                let v = self.slot();
                self.expr(&a[0])?;
                self.push(I::LocalTee(v));
                self.validate(e.ty());
                self.push(I::LocalGet(v))
            }
            B::Address | B::MuxedId => {
                self.expr(&a[0])?;
                let v = self.slot();
                self.seq([
                    I::LocalTee(v),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(78),
                    I::I64Eq,
                    I::If(BlockType::Result(I64)),
                    I::LocalGet(v),
                ]);
                if op == B::Address {
                    self.host("get_address_from_muxed_address");
                    self.seq([I::Else, I::LocalGet(v)]);
                } else {
                    self.host("get_id_from_muxed_address");
                    self.seq([I::Else, I::I64Const(2)]);
                }
                self.push(I::End);
            }
            B::SelfAddress => self.host("get_current_contract_address"),
            B::LedgerSequence => self.host("get_ledger_sequence"),
            B::MaxLiveUntilLedger => self.host("get_max_live_until_ledger"),
            B::Timestamp => self.host("get_ledger_timestamp"),
            B::Network => self.host("get_ledger_network_id"),
            B::Unit | B::VoidVal => self.push(I::I64Const(2)),
            B::Vec | B::Values => {
                self.host("vec_new");
                for arg in a {
                    self.expr(arg)?;
                    self.host("vec_push_back")
                }
            }
            B::Optional => {
                self.read_data(e, false)?;
            }
            B::Present => {
                let name = a[0].op.trim_start_matches('#');
                self.key(name, &a[0].args)?;
                let k = self.slot();
                self.push(I::LocalTee(k));
                self.push(I::I64Const(self.contract.storage[name].class));
                self.host("has_contract_data");
            }
            B::Sqrt => self.wide(e)?,
            B::Fold | B::Repeat | B::RepeatWhile | B::BufferedRange => {
                let (items, acc, index) = (self.slot(), self.slot(), self.slot());
                self.expr(&a[0])?;
                self.push(I::LocalSet(items));
                self.expr(&a[1])?;
                self.push(I::LocalSet(acc));
                // Vectors are immutable; compute the bound once.
                let bytes = a[0].ty().as_str() == "Bytes";
                let limit = if op == B::Fold {
                    let limit = self.slot();
                    self.push(I::LocalGet(items));
                    self.host(if bytes { "bytes_len" } else { "vec_len" });
                    self.push(I::LocalSet(limit));
                    limit
                } else {
                    items
                };
                let buffer = (op == B::BufferedRange).then(|| self.range_buffer(limit, index));
                if let Some(base) = buffer {
                    let step = self
                        .contract
                        .functions
                        .iter()
                        .find(|f| f.name == a[2].op)
                        .unwrap();
                    if step.output == "u32"
                        && let [ret] = step.body.as_slice()
                        && ret.op == "return"
                        && let [sum] = ret.args.as_slice()
                        && sum.kind() == Kind::Checked
                        && sum.op == "+"
                        && sum
                            .args
                            .iter()
                            .zip(&step.params)
                            .all(|(arg, (name, _))| arg.kind() == Kind::Value && arg.op == *name)
                    {
                        self.sum_buffer(base, limit, acc);
                        return Ok(());
                    }
                }
                self.seq([
                    I::I64Const(4),
                    I::LocalSet(index),
                    I::Block(BlockType::Empty),
                    I::Loop(BlockType::Empty),
                    I::LocalGet(index),
                    I::LocalGet(limit),
                ]);
                self.seq([I::I64GeU, I::BrIf(1)]);
                let callback = |name: &str| {
                    self.contract
                        .functions
                        .iter()
                        .position(|f| f.name == name)
                        .unwrap() as u32
                };
                let idx = callback(&a.last().unwrap().op);
                if op == B::RepeatWhile {
                    let predicate = callback(&a[2].op);
                    self.seq([I::LocalGet(acc), I::LocalGet(index)]);
                    self.ops.push(Op::LocalCall(predicate));
                    self.seq([I::I64Eqz, I::BrIf(1)]);
                }
                self.push(I::LocalGet(acc));
                if bytes {
                    self.fold_byte(items, index, limit);
                } else if op == B::Fold {
                    self.seq([I::LocalGet(items), I::LocalGet(index)]);
                    self.host("vec_get");
                    let item = self.slot();
                    self.push(I::LocalTee(item));
                    self.validate(a[0].ty().item().unwrap());
                    self.push(I::LocalGet(item));
                }
                if let Some(base) = buffer {
                    self.range_address(base, index);
                    self.seq([
                        I::I64Load32U(mem(0)),
                        I::I64Const(32),
                        I::I64Shl,
                        val(0),
                        I::I64Or,
                    ]);
                } else {
                    self.push(I::LocalGet(index));
                }
                self.ops.push(Op::LocalCall(idx));
                self.seq([
                    I::LocalSet(acc),
                    I::LocalGet(index),
                    I::I64Const(1 << 32),
                    I::I64Add,
                    I::LocalSet(index),
                    I::Br(0),
                    I::End,
                    I::End,
                    I::LocalGet(acc),
                ]);
            }
            op => {
                if matches!(op, B::Deploy | B::DeployedAddress) {
                    self.host("get_current_contract_address")
                }
                for arg in a {
                    self.expr(arg)?;
                }
                self.host(match op {
                    B::Get => "vec_get",
                    B::Poseidon => "poseidon_permutation",
                    B::Poseidon2 => "poseidon2_permutation",
                    B::BnFrAdd => "bn254_fr_add",
                    B::BnFrInv => "bn254_fr_inv",
                    B::Slice if a[0].ty().as_str() == "Bytes" => "bytes_slice",
                    B::Slice => "vec_slice",
                    B::ByteAt => "bytes_get",
                    B::SetByte => "bytes_put",
                    B::VecSet => "vec_put",
                    B::FromBe => "u256_val_from_be_bytes",
                    B::ToBe => "u256_val_to_be_bytes",
                    B::BlsHashG2 => "bls12_381_hash_to_g2",
                    B::BlsPairing => "bls12_381_multi_pairing_check",
                    B::BnG1IsOnCurve => "bn254_g1_is_on_curve",
                    B::BnG1Msm => "bn254_g1_msm",
                    B::BnPairing => "bn254_multi_pairing_check",
                    B::BnFrMul => "bn254_fr_mul",
                    B::BnFrSub => "bn254_fr_sub",
                    B::G1Mul if matches!(a[0].ty().shape, crate::ir::Shape::Fixed(64)) => {
                        "bn254_g1_mul"
                    }
                    B::G1Add if matches!(a[0].ty().shape, crate::ir::Shape::Fixed(64)) => {
                        "bn254_g1_add"
                    }
                    B::G1Mul => "bls12_381_g1_mul",
                    B::G1Add => "bls12_381_g1_add",
                    B::Len if a[0].ty().as_str() == "Bytes" => "bytes_len",
                    B::EmptyBytes => "bytes_new",
                    B::DelegatedSigners => "get_delegated_signers_for_current_auth_check",
                    B::DelegateAuth => "delegate_account_auth",
                    B::VerifyMlDsa65 => "verify_sig_ml_dsa_65",
                    B::AuthorizeCalls => "authorize_as_curr_contract",
                    B::Invoke => "call",
                    B::Keys => "map_keys",
                    B::Erase => "map_del",
                    B::Strkey => "address_to_strkey",
                    B::Concat if e.ty().as_str() == "Bytes" => "bytes_append",
                    B::Concat => "vec_append",
                    B::Keccak256 => "compute_hash_keccak256",
                    B::Sha256 => "compute_hash_sha256",
                    B::ToXdr => "serialize_to_bytes",
                    B::FromXdr => "deserialize_from_bytes",
                    B::Remove => "vec_del",
                    B::Len if a[0].ty().entries().is_some() => "map_len",
                    B::Len => "vec_len",
                    B::Push => "vec_push_back",
                    B::Prepend => "vec_push_front",
                    B::Contains | B::IndexOf => "vec_first_index_of",
                    B::Deploy => "create_contract_with_constructor",
                    B::DeployedAddress | B::ContractId => "get_contract_id",
                    B::Upgrade => "update_current_contract_wasm",
                    B::VerifyEd25519 => "verify_sig_ed25519",
                    B::VerifySecp256r1 => "verify_sig_ecdsa_secp256r1",
                    _ => unreachable!(),
                });
                if op == B::Contains {
                    self.seq([I::I64Const(2), I::I64Ne, I::I64ExtendI32U])
                }
                if op == B::Get {
                    let v = self.slot();
                    self.push(I::LocalTee(v));
                    self.validate(e.ty());
                    self.push(I::LocalGet(v));
                }
            }
        }
        Ok(())
    }

    fn range_address(&mut self, base: u32, index: u32) {
        self.seq([
            I::LocalGet(base),
            I::LocalGet(index),
            I::I64Const(32),
            I::I64ShrU,
            I::I64Const(4),
            I::I64Mul,
            I::I64Add,
            I::I32WrapI64,
        ]);
    }

    // Keep a checked u32 reduction unboxed across the loop. Every addend is
    // nonnegative and the buffer fits in wasm32, so even the full sum fits u64.
    fn sum_buffer(&mut self, cursor: u32, limit: u32, acc: u32) {
        self.seq([
            I::LocalGet(acc),
            I::I64Const(32),
            I::I64ShrU,
            I::LocalSet(acc),
            I::LocalGet(limit),
            I::I64Const(32),
            I::I64ShrU,
            I::I64Const(4),
            I::I64Mul,
            I::LocalGet(cursor),
            I::I64Add,
            I::LocalSet(limit),
            I::Block(BlockType::Empty),
            I::Loop(BlockType::Empty),
            I::LocalGet(cursor),
            I::LocalGet(limit),
            I::I64Eq,
            I::BrIf(1),
            I::LocalGet(acc),
            I::LocalGet(cursor),
            I::I32WrapI64,
            I::I64Load32U(mem(0)),
            I::I64Add,
            I::LocalTee(acc),
            I::I64Const(u32::MAX as i64),
            I::I64GtU,
        ]);
        self.trap_if();
        self.seq([
            I::LocalGet(cursor),
            I::I64Const(4),
            I::I64Add,
            I::LocalSet(cursor),
            I::Br(0),
            I::End,
            I::End,
            I::LocalGet(acc),
            I::I64Const(32),
            I::I64Shl,
            val(0),
            I::I64Or,
        ]);
    }

    // Append packed u32s before the first callback. Like Rust Vec<u32>, start
    // at four elements and double when full. Old allocations remain in the
    // invocation arena. A callback can allocate without aliasing the vector.
    fn range_buffer(&mut self, limit: u32, index: u32) -> u32 {
        let (base, end, pages) = (self.slot(), self.slot(), self.slot());
        let (capacity, previous, copied) = (self.slot(), self.slot(), self.slot());
        let count = self.slot();
        self.seq([
            I::LocalGet(limit),
            I::I64Const(32),
            I::I64ShrU,
            I::LocalSet(count),
            I::I64Const(0),
            I::LocalSet(capacity),
            I::I64Const(0),
            I::LocalSet(index),
            I::I64Const(0),
            I::LocalSet(base),
            I::Block(BlockType::Empty),
            I::Loop(BlockType::Empty),
            I::LocalGet(index),
            I::LocalGet(count),
            I::I64GeU,
            I::BrIf(1),
            I::LocalGet(index),
            I::LocalGet(capacity),
            I::I64Eq,
            I::If(BlockType::Empty),
            I::LocalGet(base),
            I::LocalSet(previous),
            I::LocalGet(capacity),
            I::I64Const(2),
            I::I64Mul,
            I::I64Const(4),
            I::LocalGet(capacity),
            I::I64Eqz,
            I::I32Eqz,
            I::Select,
            I::LocalSet(capacity),
            I::GlobalGet(0),
            I::I64ExtendI32U,
            I::LocalTee(base),
            I::LocalGet(capacity),
            I::I64Const(4),
            I::I64Mul,
            I::I64Add,
            I::LocalTee(end),
            I::I64Const(65535),
            I::I64Add,
            I::I64Const(16),
            I::I64ShrU,
            I::I32WrapI64,
            // Request at most the wasm32 address space. Let the host
            // enforce its memory budget before narrowing an arena pointer.
            I::I32Const(65536),
            I::LocalGet(end),
            I::I64Const(u32::MAX as i64),
            I::I64LeU,
            I::Select,
            I::MemorySize(0),
            I::I32Sub,
            I::I64ExtendI32S,
            I::LocalTee(pages),
            I::I64Const(0),
            I::I64GtS,
            I::If(BlockType::Empty),
            I::LocalGet(pages),
            I::I32WrapI64,
            I::MemoryGrow(0),
            I::I32Const(-1),
            I::I32Eq,
        ]);
        self.trap_if();
        self.seq([
            I::End,
            I::LocalGet(end),
            I::I64Const(u32::MAX as i64),
            I::I64GtU,
        ]);
        self.trap_if();
        self.seq([
            I::LocalGet(end),
            I::I32WrapI64,
            I::GlobalSet(0),
            I::LocalGet(index),
            I::I64Const(4),
            I::I64Mul,
            I::LocalSet(end),
            I::I64Const(0),
            I::LocalSet(copied),
            I::Block(BlockType::Empty),
            I::Loop(BlockType::Empty),
            I::LocalGet(copied),
            I::LocalGet(end),
            I::I64Eq,
            I::BrIf(1),
            I::LocalGet(base),
            I::LocalGet(copied),
            I::I64Add,
            I::I32WrapI64,
            I::LocalGet(previous),
            I::LocalGet(copied),
            I::I64Add,
            I::I32WrapI64,
            // Previous capacities are zero or powers of two from four up,
            // so the copied byte count is always a multiple of eight.
            I::I64Load(mem(0)),
            I::I64Store(mem(0)),
            I::LocalGet(copied),
            I::I64Const(8),
            I::I64Add,
            I::LocalSet(copied),
            I::Br(0),
            I::End,
            I::End,
            I::End,
            I::LocalGet(base),
            I::LocalGet(index),
            I::I64Const(4),
            I::I64Mul,
            I::I64Add,
            I::I32WrapI64,
            I::LocalGet(index),
            I::I64Store32(mem(0)),
            I::LocalGet(index),
            I::I64Const(1),
            I::I64Add,
            I::LocalSet(index),
            I::Br(0),
            I::End,
            I::End,
        ]);
        base
    }

    // Before protocol 23 the host can only copy between String and Bytes
    // through guest memory. Both types carry arbitrary octets, not C strings.
    pub(super) fn copy_buffer(&mut self, kind: Conversion) {
        let (len, copy, new) = match kind {
            Conversion::StringToBytes => (
                "string_len",
                "string_copy_to_linear_memory",
                "bytes_new_from_linear_memory",
            ),
            Conversion::BytesToString => (
                "bytes_len",
                "bytes_copy_to_linear_memory",
                "string_new_from_linear_memory",
            ),
            _ => unreachable!(),
        };
        let (size, ptr, pages) = (self.slot(), self.slot(), self.slot());
        self.push(I::LocalGet(0));
        self.host(len);
        self.push(I::LocalSet(size));
        // The argument has already been evaluated. No other guest code runs
        // before the host copies the result, so the buffer can be reused.
        if self.contract.local_records.is_empty() && !self.arithmetic.contains_key("range:buffer") {
            *self.scratch = (*self.scratch).max(1);
            self.ops.push(Op::Scratch(0));
        } else {
            self.push(I::GlobalGet(0));
        }
        // Compute ceil((ptr + length) / 65536) without wrapping at 4 GiB.
        self.seq([
            I::I64ExtendI32U,
            I::LocalTee(ptr),
            I::LocalGet(size),
            I::I64Const(32),
            I::I64ShrU,
            I::I64Add,
            I::I64Const(65535),
            I::I64Add,
            I::I64Const(16),
            I::I64ShrU,
            I::LocalTee(pages),
            I::I32WrapI64,
            I::MemorySize(0),
            I::I32GtU,
            I::If(BlockType::Empty),
            I::LocalGet(pages),
            I::I32WrapI64,
            I::MemorySize(0),
            I::I32Sub,
            I::MemoryGrow(0),
            I::I32Const(-1),
            I::I32Eq,
        ]);
        self.trap_if();
        self.seq([
            I::End,
            I::LocalGet(0),
            val(0),
            I::LocalGet(ptr),
            I::I64Const(32),
            I::I64Shl,
            val(0),
            I::I64Or,
            I::LocalTee(ptr),
            I::LocalGet(size),
        ]);
        self.host(copy);
        self.seq([I::Drop, I::LocalGet(ptr), I::LocalGet(size)]);
        self.host(new);
    }

    // Read a two-byte big-endian window for every sextet. The sentinel
    // byte supplies the final two zero padding bits, never a trailing '='.
    fn base64url32(&mut self) {
        let alphabet = self.literals.len();
        self.literals
            .extend(b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_");
        let input = self.literals.len();
        let output = input + 33;
        self.literals.resize(output + 43, 0xff);
        self.literals[input + 32] = 0;
        let (i, bit, j) = (self.slot(), self.slot(), self.slot());
        self.seq([val(0), val(input), val(32)]);
        self.host("bytes_copy_to_linear_memory");
        self.seq([
            I::Drop,
            I::I64Const(0),
            I::LocalSet(i),
            I::Loop(BlockType::Empty),
            I::LocalGet(i),
            I::I32WrapI64,
            I::LocalGet(i),
            I::I64Const(6),
            I::I64Mul,
            I::LocalTee(bit),
            I::I64Const(3),
            I::I64ShrU,
            I::LocalTee(j),
            I::I32WrapI64,
            I::I64Load8U(mem(input)),
            I::I64Const(8),
            I::I64Shl,
            I::LocalGet(j),
            I::I32WrapI64,
            I::I64Load8U(mem(input + 1)),
            I::I64Or,
            I::I64Const(10),
            I::LocalGet(bit),
            I::I64Const(7),
            I::I64And,
            I::I64Sub,
            I::I64ShrU,
            I::I64Const(63),
            I::I64And,
            I::I32WrapI64,
            I::I64Load8U(mem(alphabet)),
            I::I64Store8(mem(output)),
            I::LocalGet(i),
            I::I64Const(1),
            I::I64Add,
            I::LocalTee(i),
            I::I64Const(43),
            I::I64LtU,
            I::BrIf(0),
            I::End,
            val(output),
            val(43),
        ]);
        self.host("bytes_new_from_linear_memory");
    }

    // Copy immutable input in chunks instead of crossing the host boundary
    // for every byte. Each fold site owns a buffer, including nested folds.
    fn fold_byte(&mut self, items: u32, index: u32, limit: u32) {
        let pos = self.literals.len();
        self.literals.resize(pos + 128, 0xff);
        let offset = self.slot();
        let left = self.slot();
        let chunk = (128i64 << 32) | 4;
        self.seq([
            I::LocalGet(index),
            I::I64Const(32),
            I::I64ShrU,
            I::I64Const(127),
            I::I64And,
            I::LocalTee(offset),
            I::I64Eqz,
            I::If(BlockType::Empty),
            I::LocalGet(items),
            I::LocalGet(index),
            val(pos),
            I::LocalGet(limit),
            I::LocalGet(index),
            I::I64Sub,
            I::I64Const(4),
            I::I64Or,
            I::LocalTee(left),
            I::I64Const(chunk),
            I::LocalGet(left),
            I::I64Const(chunk),
            I::I64LtU,
            I::Select,
        ]);
        self.host("bytes_copy_to_linear_memory");
        self.seq([
            I::Drop,
            I::End,
            I::LocalGet(offset),
            I::I32WrapI64,
            I::I64Load8U(mem(pos)),
            I::I64Const(32),
            I::I64Shl,
            I::I64Const(4),
            I::I64Or,
        ]);
    }

    // SDK affine negation: (x, y) -> (x, p - y), with zero fixed.
    // Reject noncanonical y before it can be mapped into the base field.
    // Pairing still validates the point and its subgroup.
    fn negate_y(&mut self, point: &Expr) -> Result<()> {
        self.expr(point)?;
        let modulus = if matches!(point.ty().shape, crate::ir::Shape::Fixed(64)) {
            "30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47"
        } else {
            "1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab"
        };
        let n = modulus.len() / 2;
        let p = self.literals.len();
        self.literals
            .extend((0..n).map(|i| u8::from_str_radix(&modulus[2 * i..2 * i + 2], 16).unwrap()));
        let buf = p + n;
        self.literals.resize(buf + 2 * n, 0xff);
        let (original, i, diff, any, nonzero) = (
            self.slot(),
            self.slot(),
            self.slot(),
            self.slot(),
            self.slot(),
        );
        self.seq([I::LocalTee(original), val(0), val(buf), val(n * 2)]);
        self.host("bytes_copy_to_linear_memory");
        let result = self.slot();
        self.seq([
            I::Drop,
            I::I64Const(n as i64),
            I::LocalSet(i),
            I::I64Const(0),
            I::LocalSet(diff),
            I::I64Const(0),
            I::LocalSet(any),
            I::I64Const(0),
            I::LocalSet(nonzero),
            I::I64Const(0),
            I::LocalSet(result),
            I::Loop(BlockType::Empty),
            I::LocalGet(i),
            I::I64Const(1),
            I::I64Sub,
            I::LocalTee(i),
            I::I32WrapI64,
            I::LocalGet(i),
            I::I32WrapI64,
            I::I64Load8U(mem(p)),
            I::LocalGet(i),
            I::I32WrapI64,
            I::I64Load8U(mem(buf + n)),
            I::LocalTee(nonzero),
            I::I64Sub,
            I::LocalGet(diff),
            I::I64Const(63),
            I::I64ShrS,
            I::I64Add,
            I::LocalTee(diff),
            I::I64Store8(mem(buf + n)),
            I::LocalGet(result),
            I::LocalGet(diff),
            I::I64Const(255),
            I::I64And,
            I::I64Or,
            I::LocalSet(result),
            I::LocalGet(any),
            I::LocalGet(nonzero),
            I::I64Or,
            I::LocalSet(any),
            I::LocalGet(i),
            I::I32WrapI64,
            I::BrIf(0),
            I::End,
            I::LocalGet(diff),
            I::I64Const(0),
            I::I64LtS,
            I::LocalGet(result),
            I::I64Eqz,
            I::I32Or,
        ]);
        self.trap_if();
        self.seq([
            I::LocalGet(any),
            I::I64Eqz,
            I::If(BlockType::Result(I64)),
            I::LocalGet(original),
            I::Else,
            val(buf),
            val(n * 2),
        ]);
        self.host("bytes_new_from_linear_memory");
        self.push(I::End);
        Ok(())
    }
    // floor(sqrt(n)): greedily set each of the 64 possible result bits once.
    pub(super) fn sqrt_wide(&mut self) {
        let (n, root, bit, trial) = (self.slot(), self.slot(), self.slot(), self.slot());
        self.seq([I::LocalTee(n), I::I64Const(13)]);
        self.compare("i256", "<");
        self.trap_if();
        // A small positive Val is at most 55 bits. Test 28 candidate bits
        // inline: their squares fit in u64 and need no host objects.
        self.seq([
            I::LocalGet(n),
            I::I64Const(255),
            I::I64And,
            I::I64Const(13),
            I::I64Eq,
            I::If(BlockType::Result(I64)),
            I::LocalGet(n),
            I::I64Const(8),
            I::I64ShrU,
            I::LocalSet(n),
            I::I64Const(1 << 27),
            I::LocalSet(bit),
            I::Loop(BlockType::Empty),
            I::LocalGet(root),
            I::LocalGet(bit),
            I::I64Or,
            I::LocalTee(trial),
            I::LocalGet(trial),
            I::I64Mul,
            I::LocalGet(n),
            I::I64LeU,
            I::If(BlockType::Empty),
            I::LocalGet(trial),
            I::LocalSet(root),
            I::End,
            I::LocalGet(bit),
            I::I64Const(1),
            I::I64ShrU,
            I::LocalTee(bit),
            I::I64Const(0),
            I::I64Ne,
            I::BrIf(0),
            I::End,
            I::LocalGet(root),
            I::I64Const(8),
            I::I64Shl,
            I::I64Const(13),
            I::I64Or,
            I::Else,
        ]);
        self.seq([
            I::I64Const(i64::MIN),
            I::LocalSet(bit),
            I::Loop(BlockType::Empty),
            I::I64Const(0),
            I::I64Const(0),
            I::I64Const(0),
            I::LocalGet(root),
            I::LocalGet(bit),
            I::I64Or,
        ]);
        self.host("obj_from_i256_pieces");
        self.seq([I::LocalTee(trial), I::LocalGet(trial)]);
        self.host("i256_mul");
        self.push(I::LocalGet(n));
        self.compare("i256", "<=");
        self.seq([
            I::If(BlockType::Empty),
            I::LocalGet(root),
            I::LocalGet(bit),
            I::I64Or,
            I::LocalSet(root),
            I::End,
            I::LocalGet(bit),
            I::I64Const(1),
            I::I64ShrU,
            I::LocalTee(bit),
            I::I64Const(0),
            I::I64Ne,
            I::BrIf(0),
            I::End,
            I::I64Const(0),
            I::I64Const(0),
            I::I64Const(0),
            I::LocalGet(root),
        ]);
        self.host("obj_from_i256_pieces");
        self.push(I::End);
    }
}
