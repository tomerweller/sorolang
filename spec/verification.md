# Semantics for verification

Write specifications directly in Lean 4. Keep the generated model disposable and
version the companion proof. No annotations or proof runtime are added to Soro.
From the repository root, with Lean 4.36.0 on `PATH`:

```sh
cargo run --locked -- emit-lean examples/tallies.soro > Tallies.lean
lean -DwarningAsError=true -o Tallies.olean Tallies.lean
LEAN_PATH=. lean -DwarningAsError=true lean/TalliesSpec.lean
```

[TalliesSpec.lean](../lean/TalliesSpec.lean) imports `Tallies` and opens
`Soro_Tallies`. It proves denial for every in-range increment by a user
outside the allow-list under that policy, and rollback for every failed
increment. Regenerate the model and `.olean` whenever the source changes.
`lean Model.lean` alone checks definitions, not properties of your contract.

## Execution

1. Validate public arguments in declaration order. Evaluate statements in source order, operands and arguments strictly left to right, exactly once. For writes evaluate the key before the value. For scoped authorization evaluate the principal before the listed arguments. Execute the operation only after its inputs succeed.
2. Evaluate only the selected `if`/`match` branch, the needed right operand of `&&`/`||`, or the fallback of `??` on absence. Malformed data and archival are not absence. A failed `check` raises its numbered error only after its condition evaluates successfully to false.
3. Stop at the first failure. Checked arithmetic never wraps. Preserve the distinction between a trap, a contract rejection, authorization failure and host failure. Roll back the failed invocation's changes. A caught child failure rolls back that child; a successful child with an unreadable return has **not** rolled back. Keep `Ok`, `ContractError`, `InvokeError` and `DecodeError` distinct. Unrecoverable failures escape.
4. Reject direct and mutual function recursion after specialization. Only structured, finitely bounded iteration is admissible. External invocations use host semantics, not local recursion.
5. The pure total subset consists of validated inputs, literals, pure bindings, total comparisons, Boolean operations and exhaustive conditionals over pure total terms. No reads, host interactions, unchecked projections, partial operators, authorization or possible arithmetic traps. A `view` is weaker: it can read and fail. Do not infer purity from `view`.

## IR and effects

Keep typed expression trees and ordered statements with source sites. Preserve branch structure, nominal schemas, storage class and stable keys. Distinguish host effects from local calls. An effect summary is a **may** set, unioned over branches and callees: read/write/delete by storage declaration, TTL separately, full/scoped auth, events, failures, and external calls. It is neither a count nor a must-execute guarantee. Instance renewal affects instance/code lifetime, not functional balances. Unknown external effects invalidate external frame assumptions.

Storage is private to its declaring module. Resolve module identities before inlining. Parent and sibling modules must not reference private state, alias its physical keys, export private primitives, or reach mutation implementations except through guarded operations. Apply guards on internal and forwarded paths. Reject missing/overlapping classifications. For example `approve` may update allowances but must not modify balances or owner. Reuse a module invariant only if all construction and mutation paths satisfy its assumptions.

## Reading the model

Each standalone file imports `Std` and defines `Soro_<contract>`. Use different
contract names when importing multiple models. `entry_<name>` establishes
invocation identity and argument scope; `f_<name>` denotes an internal call.
The constructor, when present, is `entry___constructor`. State fields have
prefix `s_`, records `R_`, fields `f_`, variants `c_`; `ₘ` separates expanded
module names. `errorCode` recovers numeric contract errors.

For an action `a := entry_increment user amount` and a state `s`:

- `a.run s` returns `.ok (value, post)` or `.error reason`.
- `step a s` returns `(outcome, committedState)`, restoring `s` on failure.
  Chain steps to study transaction sequences, or reuse `s` for two alternatives.
- `a.attempted s` returns just this invocation's ordered observations, including
  those before failure. Compare with `post.trace` for committed observations.
  An authorization observation records a **successful check**, its principal,
  contract, entry point, full/scoped flag and ordered arguments.
- Derive invariants from construction and preservation separately. Prove or
  exhibit a success case as well as implications about successful calls.
  Inspect `#print axioms` for each theorem.

## Interpreting Soroban

`Hooks` lists the typed operations the contract needs from its environment:
interface methods, dynamic invocation, deployment, upgrades, delegation,
cryptography and XDR. Common record decoders are generated structurally;
recursive or unsupported field layouts, or inline decoders exceeding 32 levels
or 32 KiB, require an explicit decoder hook. Supply functions in `s.hooks`
or quantify over them. An omitted hook returns `.unmodeled`, **not a possible
Soroban rejection**. Exclude this outcome explicitly in claims about real
executions. A hook receives `HostState` followed by its evaluated arguments;
the first argument of an interface call is the callee address. `World`
represents external effects. For pure operations return the original
`s.toWorld`. To assume the toy transfer model for Swap, use
`hooks := { call_Token_transfer := trustedTransfer }` as in [the tests](../tests/lean.rs).
The interface name alone gives no such guarantee.

| Hook reply | Ordinary call | Void `try call` | Scalar `try call` |
|---|---|---|---|
| `.ok x world` | return `x` | `Ok` | `some x` |
| `.rejection code` | fail | `ContractError` | `none` |
| `.invocation` | fail | `InvokeError` | `none` |
| `.unreadable world` | fail | `DecodeError`, retain world | fail decoding |
| `.abort` | fail | fail | fail |

Only `.ok` and `.unreadable` install a child world. Enclosing failure still
rolls it back. `permit` interprets authorization by contract, entry, principal,
scope mode and arguments; `none` uses `allowed`. The model does not verify
signatures, replay protection, nested authorization trees or host budgets.

Use well-formed decoded inputs, states and hook results. Integers are `Int`
with checked operators and public scalar range checks; fixed byte parameters
have length checks. Nested values must already satisfy their bounds. `Bytes`
and Soroban strings are lists of bytes. Addresses are logical names. Maps
are unique, ordered association lists; provide `addressOrder` for a specific
host address ordering and `valueOrder` for complex keys. `Val` observations
are logical, not XDR: some composite values use tagged `Repr` descriptions.
Do not infer wire identity or canonical serialization from them.

Indexed storage is a function into `Option`. Set `sequence`, `timestamp`,
`maxLive`, `minPersistent`, `minTemporary`, `access` and `liveUntil` consistently
with the initial ledger. Class 0 is temporary, 1 persistent, 2 instance.
Instance and code lifetime locations use keys `"instance"` and `"code"`.
Expired temporary entries read absent; archived or malformed reads fail.
Storage metadata is distinct from raw `s_` values. Use reads to reason about
visibility after advancing time. Ledger progression, restoration, deployment
eligibility and one-time initialization are environment responsibilities.

## Reproduction and scope

`python3 lean/check.py` regenerates and elaborates every example independently,
then checks the companion theorems against the fresh model. Run
`cargo test --locked --test lean -- --ignored` for executable comparisons
against Soroban and targeted model tests. See the [manifest](lean-manifest.md).
These tests cover particular traces. Proofs quantify over the generated IR
model, not the Rust frontend, lowering to WASM, or the actual Soroban host.
