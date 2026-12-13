# Standard library

The compiler embeds [Stellar interfaces](stellar/) and cryptographic constants. Run `soro modules` to list the standard imports. Use `use "stellar/token"` for SEP-41, `use "stellar/asset"` for Stellar Asset Contract administration and `use "stellar/auth"` for typed authentication contexts. See [packages](../packages/) for project-local libraries.

The four `.xdr` files hold Poseidon and Poseidon2 constants. After Cargo has
cached `soroban-poseidon` 28.0.0, run `python3 stdlib/poseidon.py` from the
root. The [generator](poseidon.py) verifies the crate archive checksum and
rewrites the tables and [license](poseidon.LICENSE).
