# UltraKeccak verifier

This experimental Soro implementation verifies **non-ZK, non-recursive**
BN254 UltraKeccak proofs. The deployer supplies the 1,760-byte packed key
once. Check `vk_bytes()` against the expected circuit. `verify_proof` takes
the concatenated canonical 32-byte public inputs and the 14,592-byte proof.
Success returns void. A wrong proof length raises error 3; verification
failure raises error 4. Neither proof bytes nor the contract address alone
identify a trusted statement.

The [Soro source](../../packages/ultrahonk/) implements Keccak Fiat–Shamir,
public input delta, sumcheck with all 26 subrelations, Gemini, Shplonk and
KZG. Only the underlying cryptographic operations use Soroban host calls.
The port uses the [MIT license](../../packages/ultrahonk.LICENSE) offered by
[Nethermind](https://github.com/NethermindEth/rs-soroban-ultrahonk/tree/f512c202db5cadf564e79cb07319aea43f3aac8b).

## Reproduce

Use Rust 1.95.0 with `wasm32v1-none`, Stellar CLI 30.0.1 and Python 3.11+.
Run from the repository root:

```sh
cargo run --locked -j2 -- test examples/ultrahonk/ultrahonk.soro
python3 conformance/ultrahonk.py
cargo test --locked -j2 --lib meter::ultrahonk::nethermind -- --ignored --nocapture --test-threads=1
```

The script checks the annotated `ultrahonk_soroban_verifier-v0.1.1` tag,
the crates.io checksum, VCS metadata and packaged sources. The independent
wrapper package is version **0.1.0**; its locked verifier library is **0.1.1**.
The release adds rejection of infinity and non-default pairing-point objects.
Its committed `circuits/*/fixtures` use Noir 1.0.0-beta.9 and Barretenberg
0.87.0. To regenerate them in a separate checkout at the same revision, use
`./circuits/scripts/build_all.sh` and compare against the committed files.

`WASM_BYTES` reports full and core byte counts and SHA-256 digests for the
two modules actually invoked, Soro first. Neither count may exceed the
reference. The tests compare the published spec, raw function signatures,
deployment, return values and errors, auth, events, storage and TTLs. Each `HONK` line
lists Soro and reference costs separately: CPU, memory, disk and memory read
entries, write entries, disk read and write bytes, event bytes, persistent
and temporary rent ledger-bytes and bumps, total fee, persistent and temporary
rent fees, and persistent rent divided by 12. Fees use the repository's
SDK snapshot. The protocol 28 modules run on the same protocol 30 host.

## Open parity failure

The strict comparison fails at depths 27 and 28. `depth_case` sets the
header of the tagged `simple_circuit` key to a power-of-two circuit size,
its log, the number of inputs plus 16, and a legal offset. Both constructors
accept it. The test preserves the pairing object and curve commitments but
zeros all sumcheck polynomials, evaluation claims and Gemini evaluations.
The resulting proof is structurally valid, **not** a valid opening. It
exercises every round before failing at the pairing.

With no caller inputs and offset 1, both contracts report error 4 at depths
25 and 26. At depths 27 and 28, the reference exceeds the stock 100-million
instruction limit; Soro reports error 4. This difference affects callers.
The strict test also exercises offset equal to the circuit size and 128
public inputs. To isolate CPU exhaustion, run the separate diagnostic:

```sh
cargo test --locked -j2 --lib meter::ultrahonk::raised_cpu_diagnostic -- --ignored --nocapture
```

At 200 million instructions both contracts return error 4. The diagnostic
does not count toward parity.
