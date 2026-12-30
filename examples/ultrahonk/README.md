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
evidence=$(mktemp -d target/ultrahonk.XXXXXXXX)
SORO_STOCK_EVIDENCE="$evidence" cargo test --locked -j2 -p soro-conformance --lib ultrahonk::nethermind_ -- --ignored --test-threads=1
python3 conformance/ultrahonk_evidence.py "$evidence"
```

The script checks the annotated `ultrahonk_soroban_verifier-v0.1.1` tag,
the crates.io checksum, VCS metadata and packaged sources. The independent
wrapper package is version **0.1.0**; its locked verifier library is **0.1.1**.
The release adds rejection of infinity and non-default pairing-point objects.
Its committed `circuits/*/fixtures` use Noir 1.0.0-beta.9 and Barretenberg
0.87.0. To regenerate them in a separate checkout at the same revision, use
`./circuits/scripts/build_all.sh` and compare against the committed files.

All four `inventory` records must match the pinned SHA-256 digests and
byte counts: Soro **14,495 full / 13,281 core** and Nethermind **22,320
full / 20,871 core**. For these two modules, `wasm-tools objdump` shows
that all custom sections follow the data section, so its end offset gives
the core size. Neither Soro count may exceed the reference.

The tests compare the published spec, raw function signatures,
deployment, return values and errors, auth, events, storage and TTLs. Each `call` record
lists Soro and reference costs separately: CPU, memory, disk and memory read
entries, write entries, disk read and write bytes, event bytes, persistent
and temporary rent ledger-bytes and bumps, total fee, persistent and temporary
rent fees, and persistent rent divided by 12. Fees use the repository's
SDK snapshot. The protocol 30 Soro module and protocol 28 Nethermind module run
on the same protocol 30 host.

## Stock budget differences

The comparison distinguishes **97 exact results** from **four approved
differences** in `verify_proof`. `depth_case` sets the
header of the tagged `simple_circuit` key to a power-of-two circuit size,
its log, the number of inputs plus 16, and a legal offset. Both constructors
accept it. The test preserves the pairing object and curve commitments but
zeros all sumcheck polynomials, evaluation claims and Gemini evaluations.
The resulting proof is structurally valid, **not** a valid opening. It
exercises every round before failing at the pairing.

With no caller inputs and offset 1, both contracts report error 4 at depths
25 and 26. At depths 27 and 28, the reference exceeds the stock 100-million
instruction limit; Soro reports error 4. This difference affects callers.
Both calls must reject: Soro with `Error(Contract(4))` within budget and
Nethermind with `Error(Budget(ExceededLimit))` above the CPU limit. Only
these four pinned calls can receive `APPROVED_DIFFERENCE`:

| Depth | Caller inputs | Offset | Soro CPU | Nethermind CPU |
|---:|---:|---:|---:|---:|
| 27 | 0 | 1 | 64,553,575 | 100,694,399 |
| 28 | 0 | 1 | 65,486,959 | 102,481,742 |
| 28 | 0 | 268,435,456 | 65,486,959 | 102,503,714 |
| 28 | 128 | 1 | 72,465,103 | 100,489,314 |

CI retains `target/ultrahonk/*.jsonl` as `ultrahonk-costs`. Each suite writes
a fresh version 1 JSONL file, starting with its `inventory` and ending with
a `summary` of the call count and approved cases and input digests.
Each `call` identifies a suite, case, operation and one-based suite ordinal.
The input digest covers the key, followed for verification by the public
inputs and proof. Each record includes both modules' identities, expected
and actual results, success flags, cost vectors and effect checks. The
checker pins the ordered identities and expected results for every suite.
Missing, duplicate or extra observations, `MISMATCH`, changes in effects
or rollback, and any individual cost increase fail the check. Negative
controls modify copies of the records without rerunning the contracts.

To isolate CPU exhaustion, run the separate diagnostic:

```sh
cargo test --locked -j2 -p soro-conformance --lib ultrahonk::raised_cpu_diagnostic -- --ignored --nocapture
```

At 200 million instructions both contracts return error 4. The diagnostic
does not count toward parity.
