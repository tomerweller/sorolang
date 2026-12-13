use super::*;
use crate::ir::map_types;

impl Emitter<'_> {
    // A typed field per external signature. Identical calls and try-calls
    // share a model. An unset interpretation reports a missing assumption.
    pub(super) fn host(&mut self, e: &Expr, xs: &[String]) -> Result<String> {
        let op = &e.op;
        let mut sig = "HostState → ".to_owned();
        for arg in &e.args {
            write!(sig, "{} → ", ty(self.c, typ(arg))?).unwrap();
        }
        let (name, ret) = if matches!(e.kind(), Kind::Call | Kind::TryCall) {
            (
                format!("call_{}", op.replace('_', "ₘ").replace('.', "_")),
                self.c.interfaces[op].output.as_str(),
            )
        } else {
            let types = e.args.iter().map(typ).collect::<Vec<_>>().join("_");
            let suffix = id(&types).replace(['<', '>', ','], "_");
            (
                format!(
                    "host_{}_{}",
                    op.trim_start_matches('@').replace(['$', ':'], "_"),
                    suffix
                ),
                typ(e),
            )
        };
        write!(
            sig,
            "Reply {} := {}",
            ty(self.c, ret)?,
            self.interpretation(e, ret)
        )
        .unwrap();
        if let Some(prev) = self.hooks.insert(name.clone(), sig.clone())
            && prev != sig
        {
            return Err((e.at, format!("ambiguous Lean host signature {name}")));
        }
        let handler = match (e.kind() == Kind::TryCall, ret) {
            (true, "void") => "receipt",
            (true, _) => "recover",
            _ => "ordinary",
        };
        let label = match e.kind() {
            Kind::Call => format!("call:{op}"),
            Kind::TryCall => format!("try:{op}"),
            Kind::Builtin(B::Decode) => format!("@decode${ret}"),
            _ => op.clone(),
        };
        Ok(format!(
            "(← {handler} (← dispatch {} {} (fun s => s.hooks.{name} s.toHostState {})))",
            quoted(&label),
            observations(self.c, &e.args, xs),
            xs.join(" ")
        ))
    }

    pub(super) fn compare(&mut self, e: &Expr, xs: &[String]) -> Result<String> {
        let (x, y) = (&xs[0], &xs[1]);
        let op = match e.op.as_str() {
            "==" => "=",
            "!=" => "≠",
            ">=" => "≥",
            "<=" => "≤",
            s => s,
        };
        let t = typ(&e.args[0]);
        if matches!(op, "=" | "≠") {
            return Ok(format!("{x} {} {y}", e.op));
        }
        if t == "Address" {
            return Ok(match op {
                "<" => format!("Wire.addressLT {x} {y}"),
                ">" => format!("Wire.addressLT {y} {x}"),
                "≤" => format!("!(Wire.addressLT {y} {x})"),
                _ => format!("!(Wire.addressLT {x} {y})"),
            });
        }
        if matches!(self.c.schemas.get(t), Some(Schema::Numeric(_))) {
            return Ok(format!("decide ({x}.number {op} {y}.number)"));
        }
        if matches!(ty(self.c, t)?.as_str(), "Int" | "String" | "Bytes" | "Bool") {
            return Ok(format!("decide ({x} {op} {y})"));
        }
        let (lhs, rhs) = if matches!(op, "≤" | ">") {
            (y, x)
        } else {
            (x, y)
        };
        let lt = format!(
            "(← ordered {} {})",
            observe(self.c, t, lhs),
            observe(self.c, t, rhs)
        );
        Ok(if matches!(op, "≤" | "≥") {
            format!("!{lt}")
        } else {
            lt
        })
    }

    pub(super) fn builtin(&mut self, op: B, e: &Expr, xs: &[String]) -> Result<String> {
        let a = &e.args;
        let args = xs.join(" ");
        let t = typ(e);
        let x = xs.first().map_or("", String::as_str);
        let y = xs.get(1).map_or("", String::as_str);
        Ok(match op {
            B::Timestamp => "(← get).timestamp".into(),
            B::Network => "(← get).network".into(),
            B::Unit => "()".into(),
            B::VoidVal => "Val.unit".into(),
            B::Some => format!("some {x}"),
            B::None => "none".into(),
            B::IsSome => format!("{x}.isSome"),
            B::Unwrap => format!("(← readM {x} (throw .trap))"),
            B::IsBool => format!("matchesBool {x}"),
            B::IsMap => format!("{x}.isMap"),
            B::Decode if t == "Map<Symbol,Val>" => format!("(← readM {x}.fields (throw .decode))"),
            B::Decode if t == "Bytes" => format!("(← readM {x}.rawBytes (throw .decode))"),
            B::IsI128 => format!("(asI128 {x}).isSome"),
            B::Decode if t == "i128" => format!("(← readM (asI128 {x}) (throw .decode))"),
            B::Decode if t == "Symbol" => format!("(← readM (asSymbol {x}) (throw .decode))"),
            B::Decode if t == "Vec<Val>" => format!("(← readM {x}.elements (throw .decode))"),
            B::Values => observations(self.c, a, xs),
            B::Vec => format!("[{}]", xs.join(", ")),
            B::Project(i) if let crate::ir::Shape::Tuple(fields) = &a[0].ty().shape => {
                format!(
                    "{x}{}{}",
                    ".2".repeat(i),
                    if i + 1 == fields.len() { "" } else { ".1" }
                )
            }
            B::EmptyBytes => "[]".into(),
            B::EmptyVec | B::EmptyMap => "[]".into(),
            B::Len => format!("Int.ofNat {x}.length"),
            B::Push => format!("{x} ++ [{y}]"),
            B::Prepend => format!("{y} :: {x}"),
            B::Project(i) => format!("{x}.f_{i}"),
            B::Get => format!("(← atIndex {args})"),
            B::Contains => format!("{x}.contains {y}"),
            B::IndexOf => format!("({x}.findIdx? (· == {y})).map Int.ofNat"),
            B::Remove => format!("(← removeAt {args})"),
            B::Slice => format!("(← sliceM {args})"),
            B::VecSet => format!("(← setAt {args})"),
            B::Lookup => format!("(List.lookup {y} {x}).getD {}", xs[2]),
            B::Keys => format!("{x}.map Prod.fst"),
            B::Erase => format!("(← mapErase {args})"),
            B::Put => {
                let (k, _) = map_types(t).unwrap();
                let lt = match k {
                    "Address" => "Wire.addressLT",
                    "Symbol" | "String" | "i32" | "i64" | "i128" | "i256" | "u32" | "u64"
                    | "u128" | "u256" | "bool" | "Bytes" => "(fun a b => decide (a < b))",
                    _ => {
                        return Ok(format!(
                            "mapPut {args} (fun l r => Wire.lt {} {})",
                            observe(self.c, k, "l"),
                            observe(self.c, k, "r")
                        ));
                    }
                };
                format!("mapPut {args} {lt}")
            }
            B::Hex => {
                let digits = a[0].op.trim_matches('"');
                let bytes = (0..digits.len())
                    .step_by(2)
                    .map(|i| format!("0x{}", &digits[i..i + 2]))
                    .collect::<Vec<_>>();
                format!("[{}]", bytes.join(", "))
            }
            // Soroban strings are byte strings, including non-UTF8 host inputs.
            B::Bytes | B::Utf8 | B::Wide => x.into(),
            B::Concat => format!("{x} ++ {y}"),
            B::Reverse => format!("{x}.reverse"),
            B::ByteAt => format!("Int.ofNat (← atIndex {args}).toNat"),
            B::SetByte => format!("(← setByte {x} {y} {})", xs[2]),
            B::Fixed => format!(
                "(← chooseM ({x}.length == {}) (pure {x}) (throw .decode))",
                &t[5..]
            ),
            B::ToBe => format!("beBytes {x}"),
            B::FromBe => format!("(← fromBE {x})"),
            B::Base64url32 => format!("(base64url32 {x})"),
            B::AsU256 | B::AsI256 => x.to_owned(),
            B::AsI32 | B::AsI64 | B::AsI128 | B::NarrowI128 => {
                format!("(← checked {} true {x})", &t[1..])
            }
            B::AsU32 | B::AsU64 | B::AsU128 | B::NarrowU128 => {
                format!("(← checked {} false {x})", &t[1..])
            }
            B::PlusSeconds => format!("(← checked 64 false ({x} + {y}))"),
            B::Sqrt => format!(
                "(← chooseM (decide ({x} < 0)) (throw .arithmetic) (pure (Int.ofNat {x}.toNat.sqrt)))"
            ),
            B::MulDiv | B::MulRem => format!(
                "(← checked 128 true (← quotient ({x} * {y}) {} {}))",
                xs[2],
                op == B::MulRem
            ),
            B::LeadingZeros => format!("if {x} == 0 then 32 else 31 - Int.ofNat {x}.toNat.log2"),
            B::BitAnd => format!("Int.ofNat ({x}.toNat &&& {y}.toNat)"),
            B::BitOr => format!("Int.ofNat ({x}.toNat ||| {y}.toNat)"),
            B::BitXor => format!("Int.ofNat ({x}.toNat ^^^ {y}.toNat)"),
            B::BitNot => format!("4294967295 - {x}"),
            B::ShiftLeft => format!(
                "(← chooseM (decide ({y} < 32)) (pure (Int.ofNat (({x}.toNat <<< {y}.toNat) % (2^32)))) (throw .arithmetic))"
            ),
            B::ShiftRight => format!(
                "(← chooseM (decide ({y} < 32)) (pure (Int.ofNat ({x}.toNat >>> {y}.toNat))) (throw .arithmetic))"
            ),
            B::WrappingAdd => format!("({x} + {y}) % (2^256)"),
            B::Shl256 | B::Shr256 => {
                let shift = if matches!(op, B::Shl256) {
                    "<<<"
                } else {
                    ">>>"
                };
                format!(
                    "(← chooseM (decide ({y} < 256)) (pure (Int.ofNat (({x}.toNat {shift} {y}.toNat) % (2^256)))) (throw .arithmetic))"
                )
            }
            B::I32(n) => n.to_string(),
            B::Log => format!(
                "(← recordObs (.host \"log\" {}))",
                observations(self.c, a, xs)
            ),
            B::Sha256 => format!("Hash.sha256 {x}"),
            B::Keccak256 => format!("Hash.keccak256 {x}"),
            B::FromXdr => format!("(← readM (Wire.decode {x}) (throw .decode))"),
            B::ToXdr => format!(
                "(← readM (Wire.encode {}) (throw .decode))",
                observe(self.c, typ(&a[0]), x)
            ),
            B::Strkey => format!(
                "(← chooseM (Wire.address {x}).isSome (pure {x}.toUTF8.toList) (throw .decode))"
            ),
            B::BnFrMul => format!("({x} * {y}) % Field.bn"),
            B::BnFrAdd => format!("({x} + {y}) % Field.bn"),
            B::BnFrSub => format!("({x} - {y}) % Field.bn"),
            B::BnFrInv => format!("(← readM (Field.inverse {x}) (throw .arithmetic))"),
            B::BlsMds3 | B::BlsRounds3 | B::BnDiag4 | B::BnRounds4 => {
                format!("(← readM Field.{} (throw .decode))", &e.op[1..])
            }
            B::Poseidon | B::Poseidon2 => format!(
                "(← readM (Field.permute {} {args}) (throw .host))",
                op == B::Poseidon2
            ),
            B::AuthorizeCalls => format!("(← authorizeCalls {x})"),
            B::DelegatedSigners | B::DelegateAuth => {
                self.assumptions
                    .insert("authorization: prevalidated delegated signers in __check_auth".into());
                if op == B::DelegateAuth {
                    format!("(← delegateAuth {x})")
                } else {
                    "(← delegatedSigners)".into()
                }
            }
            B::DeployedAddress => {
                format!("(← readM (Network.predicted (← get).toFrame {x}) (throw .decode))")
            }
            B::Upgrade => {
                self.assumptions
                    .insert("lifecycle: uploaded code and compatible storage layout".into());
                format!("(← upgradeCode {x})")
            }
            B::VerifySecp256r1
            | B::VerifyMlDsa65
            | B::Invoke
            | B::Deploy
            | B::ContractId
            | B::VerifyEd25519
            | B::BlsHashG2
            | B::BlsPairing
            | B::G1Add
            | B::G1Mul
            | B::G1Neg
            | B::BnPairing => {
                return self.host(e, xs);
            }
            B::Decode => {
                if let Some(decoder) = codec::decoder(self.c, t, x, &mut vec![]) {
                    format!("(← readM ({decoder}) (throw .decode))")
                } else {
                    return self.host(e, xs);
                }
            }
            _ => return Err((e.at, format!("unsupported Lean builtin {op:?}"))),
        })
    }
}
