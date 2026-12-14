# Checking arithmetic WASM against the entry model

`soro verify` checks a translation theorem for these two protocol-30 programs.
The source matcher trims surrounding whitespace. Even a different local name
or internal line break puts a program outside this fragment.

```text
contract Arithmetic { pub fn calc(a: u32, b: u32) -> u32 { return a + b } }
contract Arithmetic { pub fn calc(a: u32, b: u32) -> u32 { return a - b } }
```

## Reproduce and replay

With Lean 4.36.0, Python 3 and Rust on `PATH`, run from the repository root:

```sh
cargo build --locked
mkdir -p target/calc
echo 'contract Arithmetic { pub fn calc(a: u32, b: u32) -> u32 { return a + b } }' > target/calc/main.soro
target/debug/soro build target/calc/main.soro --out target/calc/add.wasm
target/debug/soro verify target/calc/main.soro --artifact target/calc/add.wasm
hash=$(sha256sum target/calc/add.wasm | cut -d' ' -f1)
lean -DwarningAsError=true "target/verification/Arithmetic/calc-$hash.lean"
```

The last command checks the self-contained certificate without running Soro.
For independent review, compare `CalcCertificate.bytes` with the file (e.g.
`python3 -c 'print(list(open("target/calc/add.wasm","rb").read()))'`), check
the operation and entry definition, and compare the semantics and theorem
statements with the sources below. A filename alone authenticates nothing.
`cargo test --locked --test lean arithmetic_certificates -- --ignored` checks
both operations and tries to replay certificates with tampered bytes.

In `target/verification/Arithmetic/report.json`, `proof` describes the contract
claims. `artifacts.semantic_equivalence` describes the translation proof;
`artifacts.certificate` names the file on success. `artifact` and `deployment`
under `artifacts` record separate identity checks. `--quick` only runs the
template screen for these programs. Other programs and protocol 28 have no
translation theorem. A missing or failed proof for a recognized program
fails full verification. `soro build` does not require a proof.

## What Lean establishes

1. [WasmCalc.preservation](../lean/WasmCalc.lean) assumes byte equality with
   the module for the selected operation. The [certificate](../lean/CalcCertificate.lean.in)
   discharges that premise by kernel reduction on the **entire emitted file**,
   including export, lengths, environment and contract metadata. The machine
   executes the instruction bytes sliced out of that file. It has a separate
   `unsupported` outcome for unhandled code or exhausted interpreter fuel.
2. `CalcCertificate.binary` covers every pair of unsigned 64-bit words.
   Each low 32-bit field must be exactly 4; otherwise the function traps.
   The high halves are unsigned operands. The mathematical sum or difference
   outside `[0, 2^32)` traps, including subtraction that wraps at 64 bits.
   Every in-range result `n` returns `n * 2^32 + 4`. Thus the interpreter
   always finishes within 53 steps and cannot always trap.
3. `CalcCertificate.transfer` checks the generated `entry_calc` with the
   rollback-aware `step` used by contract proofs. For every state and pair of
   `u32` inputs it equates the pair of model and machine outcomes to the
   specified pair. Success changes only entry-frame bookkeeping; arithmetic
   failure preserves the initial state. Neither module imports host functions
   or has any means to change ledger state.

## Assumptions and limits

The trusted specification includes the source-to-operation mapping, the
generated model as the meaning of checked IR, the fixed module layout, ABI
and instruction semantics, and Lean's kernel. The checker rejects unexpected
axioms. The Rust parser, type checker, model generator and certificate assembly
are unverified. The theorem checks outputs of lowering and serialization;
it does not prove the Rust implementation correct. Execution on a network
assumes the protocol-30 host instantiates the checked module, dispatches
`calc` with the same words, implements these instructions and provides
enough budget. The interpreter bound is not a Soroban fee estimate.
No cryptographic facts, external behavior or developer assumptions are
needed for these two functions.

[WasmCert-Rocq](https://github.com/WasmCert/WasmCert-Coq) provides a broader
WASM 2.0 semantics with interpreter and instantiation soundness results.
[WasmCert-Isabelle](https://github.com/WasmCert/WasmCert-Isabelle) provides
type soundness and executable definitions. Either would require a connection
to Lean's entry semantics and a separate Soroban import model. The small
interpreter here has no mechanized refinement proof to either or to the
production VM.

For general preservation, related initial states must agree on typed ledger
entries, durability, expiration, installed code, call frames, credentials,
invocation and environment. The two executions must terminate under stated
resource bounds with matching encoded returns, contract errors or traps.
Compare ordered authorization trees, event and call traces (including failed
children), resulting storage, TTLs and upgrades, distinguishing attempted
effects from committed state after rollback. External responses must be
coupled on matching requests; developer-selected assumptions must hold
separately. These obligations, general control flow, helpers and other ABI
types remain open in [#25](https://github.com/tomerweller/sorolang/issues/25).
