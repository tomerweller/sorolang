//! Canonical serialized parameters shared by WASM emission and Lean models.
pub(crate) const TABLES: &[(&str, &[u8])] = &[
    ("bls_mds3", include_bytes!("../stdlib/poseidon-mds.xdr")),
    ("bls_rounds3", include_bytes!("../stdlib/poseidon-rc.xdr")),
    (
        "bn_diag4",
        include_bytes!("../stdlib/poseidon2-mat_diag.xdr"),
    ),
    ("bn_rounds4", include_bytes!("../stdlib/poseidon2-rc.xdr")),
];
