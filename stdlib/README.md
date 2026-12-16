# Standard library

The compiler embeds [Stellar interfaces](stellar/) and cryptographic constants. Run `soro modules` to list the standard imports.

- `use "stellar/token"` provides `Token` for SEP-41 operations.
- `use "stellar/sac_admin"` provides `SacAdmin` for Stellar Asset Contract administration and authorization checks.
- `use "stellar/auth"` provides typed authentication contexts.

See [packages](../packages/) for project-local libraries.

The four `.xdr` files hold Poseidon and Poseidon2 constants. After Cargo has
cached `soroban-poseidon` 28.0.0, run `python3 stdlib/poseidon.py` from the
root. The [generator](poseidon.py) verifies the crate archive checksum and
rewrites the tables and [license](poseidon.LICENSE).
