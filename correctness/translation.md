# Checking arithmetic WASM against the entry model

`soro build --prove-translation` requires a Lean proof before writing WASM.
It emits a sibling `.wasm.lean` certificate and fails if the program is
outside coverage. This checks compilation, not a user-specified invariant.
`soro verify` checks the same fragment alongside the contract proofs, but
allows programs outside coverage and reports `not established` for them.

The expression checker works from protocol-30 checked IR. It covers one
public entry and private helpers with two `u32` parameters and a `u32`
result each. Bodies consist of a single return expression with parameters,
constants, `+`, `-`, `*`, `/`, `%`, private calls and `if` expressions
testing two such expressions with `==`, `!=`, `<`, `>`, `<=` or `>=`.
The checker excludes modules, storage, events, error declarations and
documentation metadata. Names must be Soroban symbols. For example:

```text
contract Distance {
    fn diff(x: u32, y: u32) -> u32 { return x - y }
    pub fn distance(a: u32, b: u32) -> u32 {
        return if a >= b { diff(a, b) } else { diff(b, a) }
    }
}
```

For these two exact sources (ignoring surrounding whitespace), `soro verify`
also has a separate template screen and uses a raw byte interpreter:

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
target/debug/soro build target/calc/main.soro --prove-translation --out target/calc/add.wasm
lean -DwarningAsError=true target/calc/add.wasm.lean
target/debug/soro verify target/calc/main.soro --artifact target/calc/add.wasm
hash=$(sha256sum target/calc/add.wasm | cut -d' ' -f1)
lean -DwarningAsError=true "target/verification/Arithmetic/calc-$hash.lean"
```

Both `lean` commands replay self-contained certificates without running Soro.
For independent review, compare `ExprCertificate.wasm` or `CalcCertificate.bytes` with the file (e.g.
`python3 -c 'print(list(open("target/calc/add.wasm","rb").read()))'`), check
the operation and entry definition, and compare the semantics and theorem
statements with the sources below. A filename alone authenticates nothing.
`cargo test --locked --test lean arithmetic_certificates -- --ignored` checks
both operations and tries to replay certificates with tampered bytes.

In `target/verification/Arithmetic/report.json`, `proof` describes the contract
claims. `artifacts.semantic_equivalence` describes the translation proof;
`artifacts.certificate` names the file on success. `artifact` and `deployment`
under `artifacts` record separate identity checks. `--quick` only runs the
template screen for the two exact sources. Protocol 28 has no
translation theorem. A missing or failed proof for a recognized program
fails full verification. `soro build` does not require a proof.

## What Lean establishes for expressions

[WasmExpr.expression](../lean/WasmExpr.lean) proves by structural induction
that evaluating the lowered stack code for **any expression** either pushes
the encoded IR result above an arbitrary initial stack or traps exactly on
IR failure. Both branches and each private call are covered. Division and
remainder trap on zero. Overflow and underflow trap even in nested operands.
An invalid target stack or unresolved call has a separate outcome.

The [certificate](../lean/ExprCertificate.lean.in) checks two connections:

* `binary` supplies a structured decoding witness. Lean re-encodes it and
  checks equality to every emitted byte, including section lengths, signed
  constants, local declarations, export and function indices, helpers and
  XDR metadata. Each private call carries a finite execution tree; the link
  check matches its callee to the bytes at the actual function index. The
  export rejects malformed argument tags.
* `transfer` also proves that the generated entry has the same success or
  arithmetic failure for every initial state and both inputs. On failure
  `step` rolls back to the initial state. On success only the call frame
  changes. Since these modules have no host imports there are no ledger
  effects. The target semantics uses structured blocks for argument checks,
  scratch-local arithmetic, comparisons and calls. Their correspondence to
  the WASM instruction sequences is trusted.

## Additional raw interpreter for the two exact sources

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
needed for this arithmetic fragment.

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
separately. These obligations, general control flow, arbitrary helpers and other ABI
types remain open in [#25](https://github.com/tomerweller/sorolang/issues/25).
