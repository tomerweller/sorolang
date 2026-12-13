use super::*;

impl Lower<'_> {
    pub(super) fn builtin(&mut self, e: &Expr) -> Result<()> {
        let a = &e.args;
        match e.op.as_str() {
            "@g1_neg" => self.negate_y(&a[0])?,
            "@base64url32" => {
                self.expr(&a[0])?;
                self.base64url32();
            }
            op if let Some((_, data)) = crate::poseidon::TABLES
                .iter()
                .find(|(name, _)| op.strip_prefix('@') == Some(*name)) =>
            {
                // Only include the matrices in contracts using this preset.
                let offset = self.literals.len();
                self.literals.extend_from_slice(data);
                for n in [offset, data.len()] {
                    self.push(I::I64Const(((n as i64) << 32) | 4));
                }
                self.host("bytes_new_from_linear_memory");
                self.host("deserialize_from_bytes");
            }
            "@hex" => {
                let digits = a[0].op.trim_matches('"');
                let offset = self.literals.len();
                self.literals.extend(
                    (0..digits.len())
                        .step_by(2)
                        .map(|i| u8::from_str_radix(&digits[i..i + 2], 16).unwrap()),
                );
                for n in [offset, digits.len() / 2] {
                    self.push(I::I64Const(((n as i64) << 32) | 4));
                }
                self.host("bytes_new_from_linear_memory");
            }
            "@wrapping_add" => {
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
            "@log" => self.diagnostic(&a[0].op[1..a[0].op.len() - 1], Some(&a[1]))?,
            "@leading_zeros" => {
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
            "@bit_or" | "@bit_and" => {
                // Both u32 operands carry the same tag, so it survives AND/OR.
                self.expr(&a[0])?;
                self.expr(&a[1])?;
                self.push(if e.op == "@bit_or" {
                    I::I64Or
                } else {
                    I::I64And
                });
            }
            "@shift_right" => {
                let count = self.slot();
                self.expr(&a[0])?;
                self.expr(&a[1])?;
                self.seq([
                    I::I64Const(32),
                    I::I64ShrU,
                    I::LocalTee(count),
                    I::I64Const(32),
                    I::I64GeU,
                ]);
                self.trap_if();
                self.seq([
                    I::LocalGet(count),
                    I::I64ShrU,
                    I::I64Const(-4294967296),
                    I::I64And,
                    I::I64Const(4),
                    I::I64Or,
                ]);
            }
            "@is_map" => {
                self.expr(&a[0])?;
                self.seq([
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(76),
                    I::I64Eq,
                    I::I64ExtendI32U,
                ]);
            }
            "@is_bool" => {
                self.expr(&a[0])?;
                self.seq([I::I64Const(1), I::I64LeU, I::I64ExtendI32U]);
            }
            "@is_i128" => {
                self.expr(&a[0])?;
                self.tags(11, 69);
                self.seq([I::I32Eqz, I::I64ExtendI32U]);
            }
            "@is_some" => {
                self.expr(&a[0])?;
                self.seq([I::I64Const(2), I::I64Ne, I::I64ExtendI32U]);
            }
            "@some" => {
                self.expr(&a[0])?;
            }
            n if n.starts_with("@none$") => self.push(I::I64Const(2)),
            "@unwrap" => {
                let v = self.slot();
                self.expr(&a[0])?;
                self.seq([I::LocalTee(v), I::I64Const(2), I::I64Eq]);
                self.trap_if();
                self.push(I::LocalGet(v));
            }
            "@wide" => {
                let t = self.expr(&a[0])?;
                if t == "u32" {
                    self.seq([
                        I::I64Const(32),
                        I::I64ShrU,
                        I::I64Const(8),
                        I::I64Shl,
                        I::I64Const(11),
                        I::I64Or,
                    ]);
                } else {
                    let v = self.slot();
                    self.seq([
                        I::LocalTee(v),
                        I::I64Const(255),
                        I::I64And,
                        I::I64Const(6),
                        I::I64Eq,
                        I::If(BlockType::Result(I64)),
                        I::LocalGet(v),
                        I::I64Const(8),
                        I::I64ShrU,
                        I::Else,
                        I::LocalGet(v),
                    ]);
                    self.host("obj_to_u64");
                    self.seq([
                        I::End,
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
            "@mul_div" | "@mul_rem" => {
                if self.arithmetic.get("product").is_some_and(|&n| n >= 12) {
                    for arg in a {
                        self.expr(arg)?;
                    }
                    self.push(I::I64Const((e.op == "@mul_rem") as i64));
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
                self.host(if e.op == "@mul_div" {
                    "i256_div"
                } else {
                    "i256_rem_euclid"
                });
                self.ops.push(Op::Convert(Conversion::Narrow));
            }
            "@empty_map" | "@empty_indices" | "@empty_weights" | "@empty_address_lists" => {
                self.host("map_new")
            }
            "@as_u128" => {
                self.expr(&a[0])?;
                self.ops.push(Op::Convert(Conversion::ToUnsigned));
            }
            "@as_u64" => {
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
                self.seq([
                    I::LocalTee(v),
                    I::I64Const(1 << 56),
                    I::I64LtU,
                    I::If(BlockType::Result(I64)),
                    I::LocalGet(v),
                    I::I64Const(8),
                    I::I64Shl,
                    I::I64Const(6),
                    I::I64Or,
                    I::Else,
                    I::LocalGet(v),
                ]);
                self.host("obj_from_u64");
                self.seq([I::End, I::End]);
            }
            n if n.starts_with("@empty_vec$") => self.host("vec_new"),
            n if n.starts_with("@empty_map$") => self.host("map_new"),
            "@amount" => {
                let v = self.slot();
                self.expr(&a[0])?;
                self.push(I::LocalTee(v));
                self.host("vec_len");
                self.seq([I::I64Const((2 << 32) | 4), I::I64Ne]);
                self.trap_if();
                self.seq([I::LocalGet(v), I::I64Const(4)]);
                self.host("vec_get");
                self.validate("Address");
                self.seq([I::LocalGet(v), I::I64Const((1 << 32) | 4)]);
                self.host("vec_get");
                self.push(I::LocalTee(v));
                self.validate("i128");
                self.push(I::LocalGet(v));
            }
            "@plus_seconds" => {
                let (time, sum) = (self.slot(), self.slot());
                self.expr(&a[0])?;
                self.seq([
                    I::LocalTee(time),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(6),
                    I::I64Eq,
                    I::If(BlockType::Result(I64)),
                    I::LocalGet(time),
                    I::I64Const(8),
                    I::I64ShrU,
                    I::Else,
                    I::LocalGet(time),
                ]);
                self.host("obj_to_u64");
                self.seq([I::End, I::LocalTee(time)]);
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
                self.seq([
                    I::LocalGet(sum),
                    I::I64Const(1 << 56),
                    I::I64LtU,
                    I::If(BlockType::Result(I64)),
                    I::LocalGet(sum),
                    I::I64Const(8),
                    I::I64Shl,
                    I::I64Const(6),
                    I::I64Or,
                    I::Else,
                    I::LocalGet(sum),
                ]);
                self.host("obj_from_u64");
                self.push(I::End);
            }
            "@bytes" => {
                if self.expr(&a[0])? == "String" {
                    self.host("string_to_bytes")
                }
            }
            "@put" => {
                for arg in a {
                    self.expr(arg)?;
                }
                self.host("map_put")
            }
            "@lookup" => {
                let (m, k, d) = (self.slot(), self.slot(), self.slot());
                for (arg, slot) in a.iter().zip([m, k, d]) {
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
                self.seq([I::Else, I::LocalGet(d), I::End]);
                self.push(I::LocalTee(d));
                self.validate(&e.info.as_ref().unwrap().ty);
                self.push(I::LocalGet(d));
            }
            "@reverse" => {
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
            n if n.starts_with("@decode$") || n.starts_with("@fixed$") => {
                let v = self.slot();
                self.expr(&a[0])?;
                self.push(I::LocalTee(v));
                self.validate(&e.info.as_ref().unwrap().ty);
                self.push(I::LocalGet(v))
            }
            "ledger_timestamp" => self.host("get_ledger_timestamp"),
            "network_id" => self.host("get_ledger_network_id"),
            "unit" | "@void_val" => self.push(I::I64Const(2)),
            "@vec" | "@pair" | "@values" => {
                self.host("vec_new");
                for arg in a {
                    self.expr(arg)?;
                    self.host("vec_push_back")
                }
            }
            "no_id" => self.push(I::I64Const(2)),
            "@present" | "@optional" => {
                let name = a[0].op.trim_start_matches('#');
                self.key(name, &a[0].args, e.at)?;
                let k = self.slot();
                self.push(I::LocalTee(k));
                self.push(I::I64Const(self.contract.storage[name].class));
                self.host("has_contract_data");
                if e.op == "@optional" {
                    self.seq([
                        I::I32WrapI64,
                        I::If(BlockType::Result(I64)),
                        I::LocalGet(k),
                        I::I64Const(self.contract.storage[name].class),
                    ]);
                    self.host("get_contract_data");
                    self.push(I::LocalTee(k));
                    self.validate(&self.contract.storage[name].ty);
                    self.seq([I::LocalGet(k), I::Else, I::I64Const(2), I::End]);
                }
            }
            "@sqrt" => self.wide(e)?,
            "@fold" | "@repeat" => {
                let (items, acc, index) = (self.slot(), self.slot(), self.slot());
                self.expr(&a[0])?;
                self.push(I::LocalSet(items));
                self.expr(&a[1])?;
                self.push(I::LocalSet(acc));
                // Vectors are immutable; compute the bound once.
                let bytes = a[0].info.as_ref().unwrap().ty == "Bytes";
                let limit = if e.op == "@fold" {
                    let limit = self.slot();
                    self.push(I::LocalGet(items));
                    self.host(if bytes { "bytes_len" } else { "vec_len" });
                    self.push(I::LocalSet(limit));
                    limit
                } else {
                    items
                };
                self.seq([
                    I::I64Const(4),
                    I::LocalSet(index),
                    I::Block(BlockType::Empty),
                    I::Loop(BlockType::Empty),
                    I::LocalGet(index),
                    I::LocalGet(limit),
                ]);
                self.seq([I::I64GeU, I::BrIf(1), I::LocalGet(acc)]);
                if bytes {
                    self.fold_byte(items, index, limit);
                } else if e.op == "@fold" {
                    self.seq([I::LocalGet(items), I::LocalGet(index)]);
                    self.host("vec_get");
                    let item = self.slot();
                    self.push(I::LocalTee(item));
                    self.validate(crate::ir::element(&a[0].info.as_ref().unwrap().ty).unwrap());
                    self.push(I::LocalGet(item));
                }
                self.push(I::LocalGet(index));
                let idx = self
                    .contract
                    .functions
                    .iter()
                    .position(|f| f.name == a[2].op)
                    .unwrap();
                self.ops.push(Op::LocalCall(idx as u32));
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
            n if n.ends_with("i32") => {
                let v = n[..n.len() - 3].parse::<i32>().unwrap();
                self.push(I::I64Const(((v as i64) << 32) | 5))
            }
            op => {
                if matches!(op, "@deploy" | "@deployed_address") {
                    self.host("get_current_contract_address")
                }
                for arg in a {
                    self.expr(arg)?;
                }
                self.host(match op {
                    "@get" => "vec_get",
                    "@poseidon" => "poseidon_permutation",
                    "@poseidon2" => "poseidon2_permutation",
                    "@bn_fr_add" => "bn254_fr_add",
                    "@bn_fr_inv" => "bn254_fr_inv",
                    "@slice" if a[0].info.as_ref().unwrap().ty == "Bytes" => "bytes_slice",
                    "@slice" => "vec_slice",
                    "@byte_at" => "bytes_get",
                    "@set_byte" => "bytes_put",
                    "@vec_set" => "vec_put",
                    "@from_be" => "u256_val_from_be_bytes",
                    "@to_be" => "u256_val_to_be_bytes",
                    "@bls_hash_g2" => "bls12_381_hash_to_g2",
                    "@bls_pairing" => "bls12_381_multi_pairing_check",
                    "@bn_pairing" => "bn254_multi_pairing_check",
                    "@bn_fr_mul" => "bn254_fr_mul",
                    "@bn_fr_sub" => "bn254_fr_sub",
                    "@g1_mul" if a[0].info.as_ref().unwrap().ty == "Bytes64" => "bn254_g1_mul",
                    "@g1_add" if a[0].info.as_ref().unwrap().ty == "Bytes64" => "bn254_g1_add",
                    "@g1_mul" => "bls12_381_g1_mul",
                    "@g1_add" => "bls12_381_g1_add",
                    "@len" if a[0].info.as_ref().unwrap().ty == "Bytes" => "bytes_len",
                    "@empty_bytes" => "bytes_new",
                    "@utf8" => "bytes_to_string",
                    "@delegated_signers" => "get_delegated_signers_for_current_auth_check",
                    "@delegate_auth" => "delegate_account_auth",
                    "@verify_ml_dsa_65" => "verify_sig_ml_dsa_65",
                    "@authorize_calls" => "authorize_as_curr_contract",
                    "@invoke" => "call",
                    "@keys" => "map_keys",
                    "@erase" => "map_del",
                    "@strkey" => "address_to_strkey",
                    "@concat" => "bytes_append",
                    "@keccak256" => "compute_hash_keccak256",
                    "@sha256" => "compute_hash_sha256",
                    "@to_xdr" => "serialize_to_bytes",
                    "@from_xdr" => "deserialize_from_bytes",
                    "@remove" => "vec_del",
                    "@len" if crate::ir::map_types(&a[0].info.as_ref().unwrap().ty).is_some() => {
                        "map_len"
                    }
                    "@len" => "vec_len",
                    "@push" => "vec_push_back",
                    "@prepend" => "vec_push_front",
                    "@contains" | "@index_of" => "vec_first_index_of",
                    "@deploy" => "create_contract_with_constructor",
                    "@deployed_address" => "get_contract_id",
                    "@upgrade" => "update_current_contract_wasm",
                    "@verify_ed25519" => "verify_sig_ed25519",
                    "@verify_secp256r1" => "verify_sig_ecdsa_secp256r1",
                    _ => unreachable!(),
                });
                if op == "@contains" {
                    self.seq([I::I64Const(2), I::I64Ne, I::I64ExtendI32U])
                }
                if op == "@get" {
                    let v = self.slot();
                    self.push(I::LocalTee(v));
                    self.validate(&e.info.as_ref().unwrap().ty);
                    self.push(I::LocalGet(v));
                }
            }
        }
        Ok(())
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
        let val = |x: usize| I::I64Const(((x as i64) << 32) | 4);
        let mem = |offset: usize| MemArg {
            offset: offset as u64,
            align: 0,
            target: MemArgTarget::Memory(0),
            ordering: None,
        };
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
            I::I64Const(((pos as i64) << 32) | 4),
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
            I::I64Load8U(MemArg {
                offset: pos as u64,
                align: 0,
                target: MemArgTarget::Memory(0),
                ordering: None,
            }),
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
        let modulus = if self.expr(point)? == "Bytes64" {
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
        let val = |x: usize| I::I64Const(((x as i64) << 32) | 4);
        let mem = |offset: usize| MemArg {
            offset: offset as u64,
            align: 0,
            target: MemArgTarget::Memory(0),
            ordering: None,
        };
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
