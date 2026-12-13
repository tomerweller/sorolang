# Lean emitter work manifest

At `47a22eb`, the original emitter returned a model for only 9 of 95 examples.
It rejected entire IR categories, read some types with the wrong arithmetic
width and silently gave `Token.transfer` trusted behavior. The implementation
also tracks the additions through `81a874e` (typed maps, address prediction,
union constructors, XDR decoding and WebAuthn).

Scope: the checked Soro IR and logical host boundary, not a proof of WASM
lowering or a second implementation of Soroban.

- [x] Replace the inline-spec roadmap with hand-written, importable Lean specs.
- [x] Cover scalar widths, bytes, options, maps, vectors, tuples, nominal schemas,
      declaration ordering, module names and pattern bindings.
- [x] Model signed division, checked bounds, wide operations and collection
      failures. Preserve strict evaluation, lazy defaults, matches and folds.
- [x] Model storage presence, defaults, deletes, key ordering, TTL, clock,
      archived/malformed reads, numbered errors, traps, events and auth scopes.
- [x] Replace implicit trusted transfers with explicit typed host parameters.
      Distinguish abort, failed child and committed unreadable receipt.
      Expose host dependencies for crypto, dynamic values, deployment and calls.
- [x] Give proof authors rollback-aware transitions and an actual companion
      theorem checked against a regenerated model.
- [x] Make emission coverage, Lean elaboration, semantic checks and host parity
      reproducible in CI. Document assumptions and residual limits.

## Evidence

| Check | What it establishes |
|---|---|
| `python3 lean/check.py` | 99/99 example models, 1,116 public wrappers including constructors, elaborated with Lean 4.36.0 and warnings as errors. |
| [TalliesSpec](../lean/TalliesSpec.lean) | Two theorems against a fresh import: unauthorized increments fail under the allow-list policy; a failed increment commits no state. |
| `cargo test --locked --test lean -- --ignored` | Four Soroban comparisons (Tallies, Swap, Harbor, arithmetic/iteration) and four model tests covering recursive data, record decoding, child outcomes and ledger semantics. |

Of the 99 models, 58 declare at least one typed hook: 34 use an interface,
38 use a host primitive, and 14 use both. The presence of a hook does not
mean every path calls it. A missing interpretation produces `.unmodeled`;
it must not be counted as a contract rejection. Review [the proof
boundary](verification.md#interpreting-soroban) before drawing conclusions.

When adding an IR operation, implement its semantics or give a host operation
a typed hook, add a representative contract, then rerun both commands.
Unrecognized builtins are emission errors, not uninterpreted successes.
