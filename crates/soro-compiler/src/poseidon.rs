//! Canonical serialized Poseidon parameters for Soroban host calls.
use crate::ir::Op;
pub(crate) const TABLES: &[(Op, &[u8])] = &[
    (
        Op::BlsMds3,
        include_bytes!("../../../stdlib/poseidon-mds.xdr"),
    ),
    (
        Op::BlsRounds3,
        include_bytes!("../../../stdlib/poseidon-rc.xdr"),
    ),
    (
        Op::BnDiag4,
        include_bytes!("../../../stdlib/poseidon2-mat_diag.xdr"),
    ),
    (
        Op::BnRounds4,
        include_bytes!("../../../stdlib/poseidon2-rc.xdr"),
    ),
];
