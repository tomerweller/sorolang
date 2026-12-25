//! Resolve source spellings once. Backends dispatch on the checked operation;
//! generic arguments are carried by the expression type.
macro_rules! operations {
    ($($variant:ident => $name:literal),* $(,)?) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
        pub enum Builtin { $($variant,)* Project(usize), Bind(super::LocalId) }
        impl Builtin {
            pub(super) const ALL: &'static [(&'static str, Self)] = &[$(($name, Self::$variant),)*];
            pub fn parse(name: &str) -> Option<Self> {
                Some(match name {
                    $($name => Self::$variant,)*
                    _ => return None,
                })
            }
        }
    };
}
operations! {
    HasKey => "has-key:",
    OrElse => "or-else:",
    LookupOr => "lookup-or:",
    Address => "@address",
    AsU128 => "@as_u128",
    AsI128 => "@as_i128",
    AsU256 => "@as_u256",
    AsI256 => "@as_i256",
    NarrowU128 => "@narrow_u128",
    NarrowI128 => "@narrow_i128",
    AsU64 => "@as_u64",
    AsI64 => "@as_i64",
    AsI32 => "@as_i32",
    AsU32 => "@as_u32",
    AuthorizeCalls => "@interop::authorize_calls",
    Base64url32 => "@base64url32",
    BitAnd => "@bit_and",
    BitXor => "@bit_xor",
    BitNot => "@bit_not",
    BitOr => "@bit_or",
    BlsHashG2 => "@bls_hash_g2",
    BlsMds3 => "@bls_mds3",
    BlsPairing => "@bls_pairing",
    BlsRounds3 => "@bls_rounds3",
    BnDiag4 => "@bn_diag4",
    BnFrAdd => "@bn_fr_add",
    BnFrInv => "@bn_fr_inv",
    BnFrMul => "@bn_fr_mul",
    BnFrSub => "@bn_fr_sub",
    BnG1IsOnCurve => "@bn_g1_is_on_curve",
    BnG1Msm => "@bn_g1_msm",
    BnPairing => "@bn_pairing",
    BnRounds4 => "@bn_rounds4",
    ByteAt => "@byte_at",
    Bytes => "@bytes",
    Concat => "@concat",
    Contains => "@contains",
    Decode => "@decode",
    Unpack => "@unpack",
    DelegateAuth => "@delegate_auth",
    DelegatedSigners => "@delegated_signers",
    Deploy => "@host::deploy",
    DeployedAddress => "@deployed_address",
    ContractId => "@contract_id",
    EmptyBytes => "@empty_bytes",
    EmptyMap => "empty-map:",
    EmptyVec => "empty-vec:",
    Erase => "@erase",
    Fixed => "@fixed",
    Fold => "@fold",
    BufferedRange => "@buffered_range",
    FromBe => "@from_be",
    FromXdr => "@interop::from_xdr",
    G1Add => "@g1_add",
    G1Mul => "@g1_mul",
    G1Neg => "@g1_neg",
    Get => "@get",
    Hex => "@hex",
    IndexOf => "@index_of",
    Invoke => "@interop::invoke",
    IsBool => "@is_bool",
    IsI128 => "@is_i128",
    IsMap => "@is_map",
    IsSome => "@is_some",
    Keccak256 => "@keccak256",
    Keys => "@keys",
    LeadingZeros => "@leading_zeros",
    Len => "@len",
    Log => "@log",
    MulDiv => "@mul_div",
    MulRem => "@mul_rem",
    MuxedId => "@muxed_id",
    None => "none:",
    Optional => "read:",
    PlusSeconds => "@plus_seconds",
    Poseidon => "@poseidon",
    Poseidon2 => "@poseidon2",
    Prepend => "@prepend",
    Present => "exists:",
    Push => "@push",
    Put => "@put",
    Remove => "@remove",
    Repeat => "@repeat",
    RepeatWhile => "@repeat_while",
    Reverse => "@reverse",
    SetByte => "@set_byte",
    Sha256 => "@sha256",
    ShiftRight => "@shift_right",
    ShiftLeft => "@shift_left",
    Shl256 => "@shl256",
    Shr256 => "@shr256",
    Slice => "@slice",
    Some => "@some",
    Sqrt => "@sqrt",
    Strkey => "@strkey",
    ToBe => "@to_be",
    ToXdr => "@interop::to_xdr",
    Unwrap => "unwrap:",
    Upgrade => "upgrade:",
    Utf8 => "@utf8",
    Values => "@interop::values",
    Vec => "vec:",
    VecSet => "@vec_set",
    VerifyEd25519 => "@verify_ed25519",
    VerifyMlDsa65 => "@verify_ml_dsa_65",
    VerifySecp256r1 => "@verify_secp256r1",
    VoidVal => "@interop::void_val",
    Wide => "@wide",
    WrappingAdd => "@wrapping_add",
    Timestamp => "ledger_timestamp",
    Network => "network_id",
    Unit => "unit",
    SelfAddress => "self",
    LedgerSequence => "ledger_sequence",
    MaxLiveUntilLedger => "max_live_until_ledger",
}
use super::{Effect, Environment, Trap, Type};
use Builtin as B;

// Fixed signatures share argument checking and effect tracking. Keep
// polymorphic operations and literal constraints in the expression checker.
type Signature = (Vec<Type>, Type, Option<Effect>);

pub(super) fn signature(op: B) -> Option<Signature> {
    let vector = |t: &str| Type::from(t).vector();
    let host = Some(Effect::Trap(Trap::Host));
    Some(match op {
        B::MuxedId => (
            vec!["MuxedAddress".into()],
            Type::from("u64").optional(),
            None,
        ),
        B::BlsMds3 | B::BlsRounds3 | B::BnDiag4 | B::BnRounds4 => (vec![], vector("Val"), None),
        B::Poseidon | B::Poseidon2 => (
            vec![
                vector("u256"),
                "Symbol".into(),
                "u32".into(),
                "u32".into(),
                "u32".into(),
                "u32".into(),
                vector("Val"),
                vector("Val"),
            ],
            vector("u256"),
            host,
        ),
        B::DelegatedSigners => (
            vec![],
            vector("Address"),
            Some(Effect::Env(Environment::DelegatedSigners)),
        ),
        B::AuthorizeCalls => (
            vec![vector("Val")],
            "void".into(),
            Some(Effect::AuthorizeCalls),
        ),
        B::Invoke => (
            vec!["Address".into(), "Symbol".into(), vector("Val")],
            "Val".into(),
            Some(Effect::Invoke),
        ),
        B::BlsPairing => (
            vec![vector("Bytes96"), vector("Bytes192")],
            "bool".into(),
            host,
        ),
        B::BnG1Msm => (
            vec![vector("Bytes64"), vector("u256")],
            "Bytes64".into(),
            host,
        ),
        B::BnPairing => (
            vec![vector("Bytes64"), vector("Bytes128")],
            "bool".into(),
            host,
        ),
        _ => {
            let (params, result, effect) = scalar_signature(op)?;
            (
                params.iter().copied().map(Type::from).collect(),
                result.into(),
                effect,
            )
        }
    })
}

type ScalarSignature = (&'static [&'static str], &'static str, Option<Effect>);
fn scalar_signature(op: B) -> Option<ScalarSignature> {
    let arithmetic = Some(Effect::Trap(Trap::Arithmetic));
    let bounds = Some(Effect::Trap(Trap::Bounds));
    let host = Some(Effect::Trap(Trap::Host));
    Some(match op {
        B::Address => (&["MuxedAddress"], "Address", None),
        B::Timestamp => (&[], "u64", Some(Effect::Env(Environment::LedgerTimestamp))),
        B::Network => (&[], "Bytes32", Some(Effect::Env(Environment::NetworkId))),
        B::Unit => (&[], "Unit", None),
        B::SelfAddress => (&[], "Address", Some(Effect::Env(Environment::SelfAddress))),
        B::LedgerSequence => (&[], "u32", Some(Effect::Env(Environment::LedgerSequence))),
        B::MaxLiveUntilLedger => (
            &[],
            "u32",
            Some(Effect::Env(Environment::MaxLiveUntilLedger)),
        ),
        B::BnFrInv => (&["u256"], "u256", arithmetic),
        B::BnFrMul | B::BnFrSub | B::BnFrAdd => (&["u256", "u256"], "u256", None),
        B::DelegateAuth => (&["Address"], "void", Some(Effect::DelegateAuth)),
        B::VerifySecp256r1 => (
            &["Bytes65", "Bytes32", "Bytes64"],
            "void",
            Some(Effect::Trap(Trap::Signature)),
        ),
        B::VerifyMlDsa65 => (
            &["Bytes1952", "Bytes32", "Bytes3309", "Bytes"],
            "void",
            Some(Effect::Trap(Trap::Signature)),
        ),
        B::DeployedAddress => (
            &["Bytes32"],
            "Address",
            Some(Effect::Env(Environment::SelfAddress)),
        ),
        B::ContractId => (&["Address", "Bytes32"], "Address", None),
        B::AsU128 => (&["i128"], "u128", arithmetic),
        B::AsI128 => (&["u128"], "i128", arithmetic),
        B::AsU256 => (&["u128"], "u256", None),
        B::AsI256 => (&["i128"], "i256", None),
        B::NarrowU128 => (&["u256"], "u128", arithmetic),
        B::NarrowI128 => (&["i256"], "i128", arithmetic),
        B::AsU64 => (&["i128"], "u64", arithmetic),
        B::AsI64 => (&["i128"], "i64", arithmetic),
        B::AsI32 => (&["i128"], "i32", arithmetic),
        B::AsU32 => (&["i128"], "u32", arithmetic),
        B::LeadingZeros => (&["u32"], "u32", None),
        B::BitOr | B::BitAnd | B::BitXor => (&["u32", "u32"], "u32", None),
        B::BitNot => (&["u32"], "u32", None),
        B::ShiftRight | B::ShiftLeft => (&["u32", "u32"], "u32", arithmetic),
        B::Shl256 | B::Shr256 => (&["u256", "u32"], "u256", arithmetic),
        B::MulDiv | B::MulRem => (&["i128", "i128", "i128"], "i128", arithmetic),
        B::PlusSeconds => (&["u64", "u32"], "u64", arithmetic),
        B::Utf8 => (&["Bytes"], "String", Some(Effect::Trap(Trap::Decode))),
        B::FromXdr => (&["Bytes"], "Val", Some(Effect::Trap(Trap::Decode))),
        B::IsMap | B::IsI128 | B::IsBool => (&["Val"], "bool", None),
        B::Sha256 | B::Keccak256 => (&["Bytes"], "Bytes32", None),
        B::Reverse => (&["Bytes"], "Bytes", None),
        B::Base64url32 => (&["Bytes32"], "Bytes", None),
        B::ByteAt => (&["Bytes", "u32"], "u32", bounds),
        B::SetByte => (&["Bytes", "u32", "u32"], "Bytes", bounds),
        B::FromBe => (&["Bytes"], "u256", Some(Effect::Trap(Trap::Decode))),
        B::ToBe => (&["u256"], "Bytes", None),
        B::WrappingAdd => (&["u256", "u256"], "u256", None),
        B::BlsHashG2 => (&["Bytes", "Bytes"], "Bytes192", host),
        B::BnG1IsOnCurve => (&["Bytes64"], "bool", host),
        B::Upgrade => (&["Bytes32"], "void", Some(Effect::Upgrade)),
        B::Strkey => (&["Address"], "String", None),
        B::Sqrt => (&["i128"], "i128", arithmetic),
        B::EmptyBytes => (&[], "Bytes", None),
        B::VoidVal => (&[], "Val", None),
        _ => return None,
    })
}
