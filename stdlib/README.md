# Standard library

Language-level cryptographic tables live here. See [packages](../packages/) for contract components and Stellar interfaces.

The four `.xdr` files hold Poseidon and Poseidon2 constants. After Cargo has
cached `soroban-poseidon` 28.0.0, run `python3 stdlib/poseidon.py` from the
root. The [generator](poseidon.py) verifies the crate archive checksum and
rewrites the tables and [license](poseidon.LICENSE).
