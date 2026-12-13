# Semantics for verification

These rules constrain the compiler from M1 onward. The Lean prototype checks selected executable traces, not proofs. The specification language is planned work.

## Execution

1. Validate public arguments in declaration order. Evaluate statements in source order, operands and arguments strictly left to right, exactly once. For writes evaluate the key before the value. For scoped authorization evaluate the principal before the listed arguments. Execute the operation only after its inputs succeed.
2. Evaluate only the selected `if`/`match` branch, the needed right operand of `&&`/`||`, or the fallback of `??` on absence. Malformed data and archival are not absence. A failed `check` raises its numbered error only after its condition evaluates successfully to false.
3. Stop at the first failure. Checked arithmetic never wraps. Preserve the distinction between a trap, a contract rejection, authorization failure and host failure. Roll back the failed invocation's changes. A caught child failure rolls back that child; a successful child with an unreadable return has **not** rolled back. Keep `Ok`, `ContractError`, `InvokeError` and `DecodeError` distinct. Unrecoverable failures escape.
4. Reject direct and mutual recursion after specialization. Only structured, finitely bounded iteration is admissible. Reserve `decreases` for future termination measures and `invariant` for loops; no unrestricted `while`. External invocations use host semantics, not local recursion.
5. The pure total subset consists of validated inputs, literals, pure bindings, total comparisons, Boolean operations and exhaustive conditionals over pure total terms. No reads, host interactions, unchecked projections, partial operators, authorization or possible arithmetic traps. A `view` is weaker: it can read and fail. Do not infer purity from `view`.

## IR and effects

Keep typed expression trees and ordered statements with source sites. Preserve branch structure, nominal schemas, storage class and stable keys. Distinguish host effects from local calls. An effect summary is a **may** set, unioned over branches and callees: read/write/delete by storage declaration, TTL separately, full/scoped auth, events, failures, and external calls. It is neither a count nor a must-execute guarantee. Instance renewal affects instance/code lifetime, not functional balances. Unknown external effects invalidate external frame assumptions.

Storage is private to its declaring module. Resolve module identities before inlining. Parent and sibling modules must not reference private state, alias its physical keys, export private primitives, or reach mutation implementations except through guarded operations. Apply guards on internal and forwarded paths. Reject missing/overlapping classifications. For example `approve` may update allowances but must not modify balances or owner. Reuse a module invariant only if all construction and mutation paths satisfy its assumptions.

## Lean prototype (after M6)

`soro emit-lean examples/tallies.soro > Tallies.lean` emits a standalone file. `lean Tallies.lean` checks it; `cargo test --locked --test lean -- --ignored` runs all three executable comparisons with Lean 4.36 on PATH. The emitter walks the typed IR before WASM lowering. It models indexed storage as optional functions and writes as functional updates. It assumes decoded, in-range inputs, an explicit allow-list for authorization, and trusted transfers for the `Token.transfer` interface. It does not model the host budget, TTL, signature verification, XDR or malicious callees. Unsupported operations such as `try call` fail generation.

The [parity tests](../tests/lean.rs) compare Tallies results, authorization counts and overflow; Swap balances, authorization-root and transfer counts; and Harbor's pause rejection, balances and remaining allowance. Logs in the model are abstract, not byte-for-byte event or authorization trees. These checks do not establish equivalence on other traces.

Emit `State` with optional values and indexed functions such as `Address → Option UInt32`, an inductive `ContractError`, and shallow `SoroM State α` functions with ledger environment and ordered authorization/event logs. Model success with value, new state and effects; model failure with its category and rollback boundary. Separate functional state from TTL. Use explicit checked operators, not wrapping `UInt32` arithmetic. Run Tallies, Swap and Harbor with shared initial states and vectors on Lean and Soroban. Compare results, failures, state and logs; report assumptions and mismatches. Executable agreement is not a proof of compiler correctness.

## Specification language (after M8)

Optional `invariant`, `requires`, `ensures`, `old`, `authorized` and `ghost` terms are type-checked then erased before WASM lowering. Require constructor establishment and public-transition preservation of invariants, including failure outcomes. Ghost maps and mathematical `Int` express `total_supply == ghost_sum(balances)` without enumerating ledger entries. Ghost values cannot affect executable control flow, data, costs or ABI.

Default to adversarial external contracts. Only an explicit assumption may select a trusted interface with ghost state and pre/postconditions. Surface assumptions in proof reports. An interface name at a runtime address is not evidence. Distinguish erased specifications from executable constraints such as `type Amount = i128 where self >= 0`: enforce the latter at construction, public decoding and mutations and translate them as Lean predicates.

`soro verify` should discharge simple obligations with Lean tactics and link user proof files for the rest. Missing or admitted obligations are not successes. Later validate lowering of checked arithmetic, XDR boundaries and storage independently; proofs about IR alone do not certify emitted WASM.
