//! Resolve source spellings once. Backends dispatch on the checked operation;
//! generic arguments are carried by the expression type.
macro_rules! operations {
    ($($variant:ident => $name:literal),* $(,)?) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
        pub enum Builtin { $($variant,)* Bind(super::LocalId) }
        impl Builtin {
            pub(super) const ALL: &'static [(&'static str, Self)] = &[$(($name, Self::$variant),)*];
            pub fn name(self) -> &'static str {
                match self {
                    $(Self::$variant => $name,)*
                    Self::Bind(_) => "bind:",
                }
            }
            pub fn parse_call(name: &str) -> Option<Self> {
                if name.contains("::") {
                    return None;
                }
                Self::ALL
                    .iter()
                    .find_map(|&(raw, op)| (raw.strip_prefix('@') == Some(name)).then_some(op))
            }
            pub fn parse_ns(ns: crate::syntax::Namespace, name: &str) -> Option<Self> {
                use crate::syntax::Namespace::*;
                Some(match (ns, name) {
                    (Host, "deploy") => Self::Deploy,
                    (Interop, "authorize_calls") => Self::AuthorizeCalls,
                    (Interop, "from_xdr") => Self::FromXdr,
                    (Interop, "invoke") => Self::Invoke,
                    (Interop, "to_xdr") => Self::ToXdr,
                    (Interop, "values") => Self::Values,
                    (Interop, "void_val") => Self::VoidVal,
                    _ => return None,
                })
            }
            pub fn parse_ident(name: &str) -> Option<Self> {
                Some(match name {
                    "ledger_timestamp" => Self::Timestamp,
                    "network_id" => Self::Network,
                    "unit" => Self::Unit,
                    "self" => Self::SelfAddress,
                    "ledger_sequence" => Self::LedgerSequence,
                    "max_live_until_ledger" => Self::MaxLiveUntilLedger,
                    _ => return None,
                })
            }
        }
    };
}
operations! {
    In => "in:",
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
    let arithmetic = Some(Effect::Trap(Trap::Arithmetic));
    let bounds = Some(Effect::Trap(Trap::Bounds));
    let host = Some(Effect::Trap(Trap::Host));
    Some(match op {
        B::MuxedId => (vec![Type::MuxedAddress], Type::U64.optional(), None),
        B::BlsMds3 | B::BlsRounds3 | B::BnDiag4 | B::BnRounds4 => {
            (vec![], Type::Val.vector(), None)
        }
        B::Poseidon | B::Poseidon2 => (
            vec![
                Type::U256.vector(),
                Type::Symbol,
                Type::U32,
                Type::U32,
                Type::U32,
                Type::U32,
                Type::Val.vector(),
                Type::Val.vector(),
            ],
            Type::U256.vector(),
            host,
        ),
        B::DelegatedSigners => (
            vec![],
            Type::Address.vector(),
            Some(Effect::Env(Environment::DelegatedSigners)),
        ),
        B::AuthorizeCalls => (
            vec![Type::Val.vector()],
            Type::Void,
            Some(Effect::AuthorizeCalls),
        ),
        B::Invoke => (
            vec![Type::Address, Type::Symbol, Type::Val.vector()],
            Type::Val,
            Some(Effect::Invoke),
        ),
        B::BlsPairing => (
            vec![Type::Fixed(96).vector(), Type::Fixed(192).vector()],
            Type::Bool,
            host,
        ),
        B::BnG1Msm => (
            vec![Type::Fixed(64).vector(), Type::U256.vector()],
            Type::Fixed(64),
            host,
        ),
        B::BnPairing => (
            vec![Type::Fixed(64).vector(), Type::Fixed(128).vector()],
            Type::Bool,
            host,
        ),
        B::Address => (vec![Type::MuxedAddress], Type::Address, None),
        B::Timestamp => (
            vec![],
            Type::U64,
            Some(Effect::Env(Environment::LedgerTimestamp)),
        ),
        B::Network => (
            vec![],
            Type::Fixed(32),
            Some(Effect::Env(Environment::NetworkId)),
        ),
        B::Unit => (vec![], Type::Unit, None),
        B::SelfAddress => (
            vec![],
            Type::Address,
            Some(Effect::Env(Environment::SelfAddress)),
        ),
        B::LedgerSequence => (
            vec![],
            Type::U32,
            Some(Effect::Env(Environment::LedgerSequence)),
        ),
        B::MaxLiveUntilLedger => (
            vec![],
            Type::U32,
            Some(Effect::Env(Environment::MaxLiveUntilLedger)),
        ),
        B::BnFrInv => (vec![Type::U256], Type::U256, arithmetic),
        B::BnFrMul | B::BnFrSub | B::BnFrAdd => (vec![Type::U256, Type::U256], Type::U256, None),
        B::DelegateAuth => (vec![Type::Address], Type::Void, Some(Effect::DelegateAuth)),
        B::VerifySecp256r1 => (
            vec![Type::Fixed(65), Type::Fixed(32), Type::Fixed(64)],
            Type::Void,
            Some(Effect::Trap(Trap::Signature)),
        ),
        B::VerifyMlDsa65 => (
            vec![
                Type::Fixed(1952),
                Type::Fixed(32),
                Type::Fixed(3309),
                Type::Bytes,
            ],
            Type::Void,
            Some(Effect::Trap(Trap::Signature)),
        ),
        B::DeployedAddress => (
            vec![Type::Fixed(32)],
            Type::Address,
            Some(Effect::Env(Environment::SelfAddress)),
        ),
        B::ContractId => (vec![Type::Address, Type::Fixed(32)], Type::Address, None),
        B::AsU128 => (vec![Type::I128], Type::U128, arithmetic),
        B::AsI128 => (vec![Type::U128], Type::I128, arithmetic),
        B::AsU256 => (vec![Type::U128], Type::U256, None),
        B::AsI256 => (vec![Type::I128], Type::I256, None),
        B::NarrowU128 => (vec![Type::U256], Type::U128, arithmetic),
        B::NarrowI128 => (vec![Type::I256], Type::I128, arithmetic),
        B::AsU64 => (vec![Type::I128], Type::U64, arithmetic),
        B::AsI64 => (vec![Type::I128], Type::I64, arithmetic),
        B::AsI32 => (vec![Type::I128], Type::I32, arithmetic),
        B::AsU32 => (vec![Type::I128], Type::U32, arithmetic),
        B::LeadingZeros => (vec![Type::U32], Type::U32, None),
        B::BitOr | B::BitAnd | B::BitXor => (vec![Type::U32, Type::U32], Type::U32, None),
        B::BitNot => (vec![Type::U32], Type::U32, None),
        B::ShiftRight | B::ShiftLeft => (vec![Type::U32, Type::U32], Type::U32, arithmetic),
        B::Shl256 | B::Shr256 => (vec![Type::U256, Type::U32], Type::U256, arithmetic),
        B::MulDiv | B::MulRem => (
            vec![Type::I128, Type::I128, Type::I128],
            Type::I128,
            arithmetic,
        ),
        B::PlusSeconds => (vec![Type::U64, Type::U32], Type::U64, arithmetic),
        B::Utf8 => (
            vec![Type::Bytes],
            Type::String,
            Some(Effect::Trap(Trap::Decode)),
        ),
        B::FromXdr => (
            vec![Type::Bytes],
            Type::Val,
            Some(Effect::Trap(Trap::Decode)),
        ),
        B::IsMap | B::IsI128 | B::IsBool => (vec![Type::Val], Type::Bool, None),
        B::Sha256 | B::Keccak256 => (vec![Type::Bytes], Type::Fixed(32), None),
        B::Reverse => (vec![Type::Bytes], Type::Bytes, None),
        B::Base64url32 => (vec![Type::Fixed(32)], Type::Bytes, None),
        B::ByteAt => (vec![Type::Bytes, Type::U32], Type::U32, bounds),
        B::SetByte => (vec![Type::Bytes, Type::U32, Type::U32], Type::Bytes, bounds),
        B::FromBe => (
            vec![Type::Bytes],
            Type::U256,
            Some(Effect::Trap(Trap::Decode)),
        ),
        B::ToBe => (vec![Type::U256], Type::Bytes, None),
        B::WrappingAdd => (vec![Type::U256, Type::U256], Type::U256, None),
        B::BlsHashG2 => (vec![Type::Bytes, Type::Bytes], Type::Fixed(192), host),
        B::BnG1IsOnCurve => (vec![Type::Fixed(64)], Type::Bool, host),
        B::Upgrade => (vec![Type::Fixed(32)], Type::Void, Some(Effect::Upgrade)),
        B::Strkey => (vec![Type::Address], Type::String, None),
        B::Sqrt => (vec![Type::I128], Type::I128, arithmetic),
        B::EmptyBytes => (vec![], Type::Bytes, None),
        B::VoidVal => (vec![], Type::Val, None),
        _ => return None,
    })
}
