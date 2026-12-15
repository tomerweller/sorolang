# Checking Soro WASM with Certora Sunbeam

Certora's open-source prover 8.22.0 checked a [persistent counter](counter.soro)
locally without a Rust contract, cloud account or API key. The [probe](check.py)
adds a handwritten WASM rule to the compiler output. It uses symbolic inputs
and Certora's Soroban host model.

| Case | Observed result |
| --- | --- |
| Original | Verified |
| Append a false assertion after all checks | Violated (at least one path reaches the end) |
| Substitute subtraction for addition | Violated |
| Remove the authorization call | Violated |
| Remove the persistent write | Violated |

The rule reads an existing counter, calls `increment` and reads it again.
On paths reaching the assertions, the numeric result equals the old value
plus the input, the getter returns that result, and the address is authorized
in the model. The authorization check observes a predicate, not invocation
scope or the exact sequence of requests. A witness does not establish that
all valid calls succeed. The rule does not check rollback, other keys, or
whether the getter itself reads the intended key.

The probe records the original WASM hash, requires a byte-exact round trip
through WAT after removing synthesized names, then adds two imports and one
rule. It compares the reprinted original function bodies and exports after
accounting for index relocation. This is a fixture-specific check of the
instrumented copy, not a proof about the unmodified binary or the live host.

## Reproduce

Use Java 21, Python 3.11+, wasm-tools 1.264.0, rustfilt 0.2.1, Z3 4.13.4
and cvc5 1.5.0 on PATH. From the repository root:

```sh
cargo build --locked
gh release download 8.22.0 -R Certora/CertoraProver \
  -p certora-prover-8.22.0.jar -D target
python3 correctness/sunbeam/check.py target/certora-prover-8.22.0.jar
```

The [release JAR](https://github.com/Certora/CertoraProver/releases/tag/8.22.0)
tested had SHA-256 `8eaaaf21017e9a58697d55d7a4c3a470736771a85325a21988d568ff67e9091c`.
If the Java proxy parser fails on `::1`, prefix the Python command with
`env -u NO_PROXY -u no_proxy`. Each run writes fresh artifacts and reports
under `target/sunbeam/`. The script requires both the expected rule verdict
and exit status. A timeout or prover error fails the experiment.

## Blocker: Tallies

Append `--tallies` to run the same experiment with the existing
[Tallies example](../../examples/tallies/tallies.soro). Its `read_or` emits
an `if` with an `i64` result. Version 8.22.0 stops before solving with
“The `havocify` pass should convert havoc exprs to havoc cmds before trying
to generate tac.” This is inconclusive. The same error occurs without
Soroban or Soro in this standalone `join.wat`:

```wat
(module
  (import "env" "CERTORA_assert_c" (func $assert (param i32)))
  (func $choose (param i32) (result i64)
    local.get 0
    if (result i64) i64.const 4 else i64.const 5 end)
  (func (export "check") (param i32)
    local.get 0 call $choose i64.const 6 i64.lt_u call $assert))
```

```sh
wasm-tools parse join.wat -o join.wasm
java -jar target/certora-prover-8.22.0.jar join.wasm -rule check
```

Address-keyed storage also needs investigation. In a separate trial, changing
Tallies to trap on a missing entry got past translation but the prover reported
a violation on the unmutated contract. That result has not been replayed on
the official host. The single-key result above does not establish support
for token balance maps.
