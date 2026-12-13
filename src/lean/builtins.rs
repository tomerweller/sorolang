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
        let (name, ret) = if let Some((mode, n)) = op.split_once(':')
            && matches!(mode, "call" | "try")
        {
            (
                format!("call_{}", n.replace('_', "ₘ").replace('.', "_")),
                self.c.interfaces[n].output.as_str(),
            )
        } else {
            let types = e.args.iter().map(typ).collect::<Vec<_>>().join("_");
            let suffix = id(&types).replace(['<', '>', ','], "_");
            (
                format!(
                    "host_{}_{}",
                    op.trim_start_matches('@').replace('$', "_"),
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
        let handler = match (op.starts_with("try:"), ret) {
            (true, "void") => "receipt",
            (true, _) => "recover",
            _ => "ordinary",
        };
        Ok(format!(
            "(← {handler} (← dispatch {} {} (fun s => s.hooks.{name} s.toHostState {})))",
            quoted(op),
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

    pub(super) fn builtin(&mut self, e: &Expr, xs: &[String]) -> Result<String> {
        let op = e.op.as_str();
        let a = &e.args;
        let args = xs.join(" ");
        let t = typ(e);
        let x = xs.first().map_or("", String::as_str);
        let y = xs.get(1).map_or("", String::as_str);
        Ok(match op {
            "ledger_timestamp" => "(← get).timestamp".into(),
            "network_id" => "(← get).network".into(),
            "no_id" => "none".into(),
            "unit" => "()".into(),
            "@void_val" => "Val.unit".into(),
            "@some" => format!("some {x}"),
            n if n.starts_with("@none$") => "none".into(),
            "@is_some" => format!("{x}.isSome"),
            "@unwrap" => format!("(← readM {x} (throw .trap))"),
            "@is_bool" => format!("matchesBool {x}"),
            "@is_map" => format!("{x}.isMap"),
            "@decode$Fields" => format!("(← readM {x}.fields (throw .decode))"),
            "@decode$Bytes" => format!("(← readM {x}.rawBytes (throw .decode))"),
            "@is_i128" => format!("(asI128 {x}).isSome"),
            "@decode$i128" => format!("(← readM (asI128 {x}) (throw .decode))"),
            "@decode$Symbol" => format!("(← readM (asSymbol {x}) (throw .decode))"),
            "@decode$Values" => format!("(← readM {x}.elements (throw .decode))"),
            "@values" => observations(self.c, a, xs),
            "@vec" | "@pair" => {
                let vs = xs.join(", ");
                if op == "@vec" {
                    format!("[{vs}]")
                } else {
                    format!("({vs})")
                }
            }
            "@amount" => format!("{x}.2"),
            "@empty_bytes"
            | "@empty_map"
            | "@empty_indices"
            | "@empty_weights"
            | "@empty_address_lists" => "[]".into(),
            n if n.starts_with("@empty_vec$") || n.starts_with("@empty_map$") => "[]".into(),
            "@len" => format!("Int.ofNat {x}.length"),
            "@push" => format!("{x} ++ [{y}]"),
            "@prepend" => format!("{y} :: {x}"),
            "@get" if matches!(self.c.schemas.get(typ(&a[0])), Some(Schema::Tuple(_))) => format!(
                "{x}.f_{}",
                a[1].op.replace('_', "").parse::<usize>().unwrap()
            ),
            "@get" => format!("(← atIndex {args})"),
            "@contains" => format!("{x}.contains {y}"),
            "@index_of" => format!("({x}.findIdx? (· == {y})).map Int.ofNat"),
            "@remove" => format!("(← removeAt {args})"),
            "@slice" => format!("(← sliceM {args})"),
            "@vec_set" => format!("(← setAt {args})"),
            "@lookup" => format!("(List.lookup {y} {x}).getD {}", xs[2]),
            "@keys" => format!("{x}.map Prod.fst"),
            "@erase" => format!("(← mapErase {args})"),
            "@put" => {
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
            "@hex" => {
                let digits = a[0].op.trim_matches('"');
                let bytes = (0..digits.len())
                    .step_by(2)
                    .map(|i| format!("0x{}", &digits[i..i + 2]))
                    .collect::<Vec<_>>();
                format!("[{}]", bytes.join(", "))
            }
            // Soroban strings are byte strings, including non-UTF8 host inputs.
            "@bytes" | "@utf8" | "@wide" => x.into(),
            "@concat" => format!("{x} ++ {y}"),
            "@reverse" => format!("{x}.reverse"),
            "@byte_at" => format!("Int.ofNat (← atIndex {args}).toNat"),
            "@set_byte" => format!("(← setByte {x} {y} {})", xs[2]),
            n if n.starts_with("@fixed$") => format!(
                "(← chooseM ({x}.length == {}) (pure {x}) (throw .decode))",
                &t[5..]
            ),
            "@to_be" => format!("beBytes {x}"),
            "@from_be" => format!("(← fromBE {x})"),
            "@base64url32" => format!("(base64url32 {x})"),
            "@as_u64" | "@as_u128" => format!("(← checked {} false {x})", &t[1..]),
            "@plus_seconds" => format!("(← checked 64 false ({x} + {y}))"),
            "@sqrt" => format!(
                "(← chooseM (decide ({x} < 0)) (throw .arithmetic) (pure (Int.ofNat {x}.toNat.sqrt)))"
            ),
            "@mul_div" | "@mul_rem" => format!(
                "(← checked 128 true (← quotient ({x} * {y}) {} {}))",
                xs[2],
                op == "@mul_rem"
            ),
            "@leading_zeros" => format!("if {x} == 0 then 32 else 31 - Int.ofNat {x}.toNat.log2"),
            "@bit_and" => format!("Int.ofNat ({x}.toNat &&& {y}.toNat)"),
            "@bit_or" => format!("Int.ofNat ({x}.toNat ||| {y}.toNat)"),
            "@shift_right" => format!(
                "(← chooseM (decide ({y} < 32)) (pure (Int.ofNat ({x}.toNat >>> {y}.toNat))) (throw .arithmetic))"
            ),
            "@wrapping_add" => format!("({x} + {y}) % (2^256)"),
            n if n.ends_with("i32") && n.as_bytes()[0].is_ascii_digit() => n[..n.len() - 3].into(),
            "@log" => format!(
                "(← recordObs (.host \"log\" {}))",
                observations(self.c, a, xs)
            ),
            "@sha256" => format!("Hash.sha256 {x}"),
            "@keccak256" => format!("Hash.keccak256 {x}"),
            "@from_xdr" => format!("(← readM (Wire.decode {x}) (throw .decode))"),
            "@to_xdr" => format!(
                "(← readM (Wire.encode {}) (throw .decode))",
                observe(self.c, typ(&a[0]), x)
            ),
            "@strkey" => format!(
                "(← chooseM (Wire.address {x}).isSome (pure {x}.toUTF8.toList) (throw .decode))"
            ),
            "@bn_fr_mul" => format!("({x} * {y}) % Field.bn"),
            "@bn_fr_add" => format!("({x} + {y}) % Field.bn"),
            "@bn_fr_sub" => format!("({x} - {y}) % Field.bn"),
            "@bn_fr_inv" => format!("(← readM (Field.inverse {x}) (throw .arithmetic))"),
            "@bls_mds3" | "@bls_rounds3" | "@bn_diag4" | "@bn_rounds4" => {
                format!("(← readM Field.{} (throw .decode))", &op[1..])
            }
            "@poseidon" | "@poseidon2" => format!(
                "(← readM (Field.permute {} {args}) (throw .host))",
                op == "@poseidon2"
            ),
            "@authorize_calls" => format!("(← authorizeCalls {x})"),
            "@delegated_signers" | "@delegate_auth" => {
                self.assumptions
                    .insert("authorization: prevalidated delegated signers in __check_auth".into());
                if op == "@delegate_auth" {
                    format!("(← delegateAuth {x})")
                } else {
                    "(← delegatedSigners)".into()
                }
            }
            "@deployed_address" => {
                format!("(← readM (Network.predicted (← get).toFrame {x}) (throw .decode))")
            }
            "@upgrade" => {
                self.assumptions
                    .insert("lifecycle: uploaded code and compatible storage layout".into());
                format!("(← upgradeCode {x})")
            }
            "@verify_secp256r1" | "@verify_ml_dsa_65" | "@invoke" | "@deploy"
            | "@verify_ed25519" | "@bls_hash_g2" | "@bls_pairing" | "@g1_add" | "@g1_mul"
            | "@g1_neg" | "@bn_pairing" => {
                return self.host(e, xs);
            }
            n if n.starts_with("@decode$") => {
                if let Some(decoder) = codec::decoder(self.c, t, x, &mut vec![]) {
                    format!("(← readM ({decoder}) (throw .decode))")
                } else {
                    return self.host(e, xs);
                }
            }
            _ => return Err((e.at, format!("unsupported Lean builtin {op}"))),
        })
    }
}
