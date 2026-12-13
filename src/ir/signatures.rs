//! Fixed signatures share argument checking and effect tracking. Keep
//! polymorphic operations and literal constraints in the expression checker.
type Signature = (&'static [&'static str], &'static str, Option<&'static str>);

pub(super) fn signature(op: &str) -> Option<Signature> {
    let arithmetic = Some("trap:arithmetic");
    Some(match op {
        "@bn_fr_inv" => (&["u256"], "u256", None),
        "@bn_fr_mul" | "@bn_fr_sub" | "@bn_fr_add" => (&["u256", "u256"], "u256", None),
        "@bls_mds3" | "@bls_rounds3" | "@bn_diag4" | "@bn_rounds4" => (&[], "Vec<Val>", None),
        "@poseidon" | "@poseidon2" => (
            &[
                "Vec<u256>",
                "Symbol",
                "u32",
                "u32",
                "u32",
                "u32",
                "Vec<Val>",
                "Vec<Val>",
            ],
            "Vec<u256>",
            None,
        ),
        "@delegated_signers" => (&[], "Vec<Address>", Some("read:delegates")),
        "@delegate_auth" => (&["Address"], "void", Some("delegate_auth")),
        "@verify_ml_dsa_65" => (
            &["Bytes1952", "Bytes32", "Bytes3309", "Bytes"],
            "void",
            Some("trap:signature"),
        ),
        "@authorize_calls" => (&["Vec<Val>"], "void", Some("authorize_calls")),
        "@invoke" => (
            &["Address", "Symbol", "Vec<Val>"],
            "Val",
            Some("call:dynamic"),
        ),
        "@deployed_address" => (&["Bytes32"], "Address", None),
        "@as_u128" => (&["i128"], "u128", arithmetic),
        "@as_u64" => (&["i128"], "u64", arithmetic),
        "@leading_zeros" => (&["u32"], "u32", None),
        "@bit_or" | "@bit_and" => (&["u32", "u32"], "u32", None),
        "@shift_right" => (&["u32", "u32"], "u32", arithmetic),
        "@mul_div" | "@mul_rem" => (&["i128", "i128", "i128"], "i128", arithmetic),
        "@plus_seconds" => (&["u64", "u32"], "u64", arithmetic),
        "@amount" => (&["AddressAmount"], "i128", None),
        "@utf8" => (&["Bytes"], "String", Some("trap:decode")),
        "@from_xdr" => (&["Bytes"], "Val", Some("trap:decode")),
        "@is_map" | "@is_i128" | "@is_bool" => (&["Val"], "bool", None),
        "@sha256" | "@keccak256" => (&["Bytes"], "Bytes32", None),
        "@reverse" => (&["Bytes"], "Bytes", None),
        "@base64url32" => (&["Bytes32"], "Bytes", None),
        "@byte_at" => (&["Bytes", "u32"], "u32", None),
        "@set_byte" => (&["Bytes", "u32", "u32"], "Bytes", None),
        "@from_be" => (&["Bytes"], "u256", None),
        "@to_be" => (&["u256"], "Bytes", None),
        "@wrapping_add" => (&["u256", "u256"], "u256", None),
        "@bls_hash_g2" => (&["Bytes", "Bytes"], "Bytes192", None),
        "@bls_pairing" => (&["Vec<Bytes96>", "Vec<Bytes192>"], "bool", None),
        "@bn_pairing" => (&["Vec<Bytes64>", "Vec<Bytes128>"], "bool", None),
        "@upgrade" => (&["Bytes32"], "void", Some("upgrade")),
        "@strkey" => (&["Address"], "String", None),
        "@concat" => (&["Bytes", "Bytes"], "Bytes", None),
        "@sqrt" => (&["i128"], "i128", arithmetic),
        "@empty_bytes" => (&[], "Bytes", None),
        "@void_val" => (&[], "Val", None),
        _ => return None,
    })
}
