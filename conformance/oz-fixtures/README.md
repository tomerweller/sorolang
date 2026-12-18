# Confidential verifier fixtures

These are test inputs for the [OpenZeppelin confidential circuits](https://github.com/OpenZeppelin/stellar-contracts/tree/ddc327eb92d63709436da3a8455f641c2d5476c5/packages/confidential/circuits)
(MIT, [license](../../examples/openzeppelin/LICENSE)). They use synthetic
accounts and keys. `proofs/` contains only the public inputs and proofs.
`*_fixture` follows each upstream circuit test. `*_token` follows a single
token lifecycle, with `register_operator` for the second account. The
two-key and six-key graphs keep distinct setup and balance assertions.

Run `python3 conformance/replay.py oz` first. The [gate](../oz_gate.py)
checks the 13 pairs against a pinned aggregate digest, checks both
independently generated key encodings in `gen/` against the six upstream
keys and verifies the proofs through the registry. No prover is needed
to run this gate.

For independent regeneration, use the upstream Noir toolchain: Nargo
1.0.0-beta.11 and Barretenberg 0.87.0. Under `target/oz-upgrade/tools/home/`
place `.nargo/bin/nargo`, `.bb/bb`, and the `bn254_g1.dat` and
`bn254_g2.dat` CRS files in `.bb-crs/`. [oz_proofs.py](../oz_proofs.py)
pins each file's digest. From a clean `target/oz-upgrade` build without
`circuits-work` or `derive`, run `python3 conformance/oz_proofs.py`.
The script derives synthetic inputs with [the Noir helper](../oz_witness.nr)
in a disposable copy, compiles unmodified circuits, generates default
and Keccak keys, proves and verifies in UltraHonk Keccak mode, and checks
the resulting bytes. It never updates checked-in fixtures. Changed
fixtures require a new parity review.
