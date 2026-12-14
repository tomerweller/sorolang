# Formal verification in Soro

Start with the [single-contract walkthrough](../spec/verification.md). The
compiler emits Lean definitions from checked Soro code. Keep the specification
and proof in a companion module so regeneration cannot overwrite them.

| If you want to… | Read |
| --- | --- |
| Prove a property of a public entry point | [Tallies](../examples/tallies/tallies.soro) and [its inferred guarantees](../examples/tallies/tallies.spec.lock) |
| Prove a supply invariant | [OpenZeppelin's pausable token](../examples/openzeppelin/fungible_pausable/fungible_pausable.spec.lean) |
| Reuse a proof across contracts | [Swap](../examples/swap/swap.spec.lean) and its [transfer interface](Interfaces/Fungible.lean) |
| Apply an assumed method guarantee | [SingleOffer.withdraw](../examples/single_offer/single_offer.spec.lean) |
| Prove that an installed hash selects verified code | [Deployment bindings](Proofs/Binding.lean) |
| Check emitted WASM against the entry model | [Translation certificates and coverage](../correctness/translation.md) |
| Connect several contracts | [NetworkSpec](NetworkSpec.lean), including credential replay and token allowance checks |
| Inspect assumptions and failure modes | [Host semantics](../spec/verification.md#interpreting-soroban) |
| Compare Soro + Lean with Certora Sunbeam | [Working notes and proposed experiments](sunbeam.md) |
| Compare Lean with the official host | [Rust integration tests](../tests/lean.rs) and [coverage notes](../spec/lean-manifest.md) |

## Run the checks

From the repository root with Rust, Python 3 and Lean 4.36.0 on `PATH`:

```sh
cargo build --locked
python3 tests/verify_ci.py
python3 lean/check.py
cargo test --locked --test lean -- --ignored
```

`tests/verify_ci.py` uses the debug CLI to verify every locked contract under
`examples/` and `packages/` and exercise failure reporting. Inspect
`target/verification/` locally or the `contract-verification` artifact in CI.
`lean/check.py` writes generated modules to `target/lean/` and checks the
shared host, each example model and the companion files. To
iterate on a proof after generation:

```sh
LEAN_PATH=target/lean lean -DwarningAsError=true examples/swap/swap.spec.lean
```

If an import is missing, check `LEAN_PATH` and the case of the module name.
If a property still passes after the contract changes, regenerate the `.olean`
files before trusting that result. `#guard` checks one computation; `theorem`
checks a proposition for all inputs satisfying its hypotheses.

## Inspect a checked proof

The checker writes `target/lean/proofs.json`. The proofs job also publishes
it as `lean-proof-dependencies`. For example:

```sh
jq '.[] | select(.name == "Swap.network_exchange")' target/lean/proofs.json
```

`statement` is the Lean type. `premises` lists its propositional inputs,
including successful execution when required. `uses` lists direct project
theorem references in the checked proof term; follow the names to see the
chain through private lemmas. `axioms` is transitive. Compare `Swap.fair_exchange`
with `Swap.network_exchange`: the latter uses `OzFungible.Linked.conforms`
and `Soro.Fungible.routed_spec` to discharge the two transfer laws.
Model definitions and their interpretation still matter. For the source
contract's host operations, also run `soro lean-assumptions PATH`.

## Where the definitions come from

The `.lean` runtime files here are source fragments. The [emitter](../src/lean/host.rs)
assembles them and the bundled field tables into `soro lean-host`. Use that
output as `SoroHost.lean`, rather than compiling the same-named fragment here.

- [Host types](SoroHost.lean) define `Val`, `World`, `Frame` and `Reply`.
  [Wire](Wire.lean) implements value ordering, StrKeys and XDR.
- [Network](Network.lean) dispatches calls. [Authorization](Authorization.lean)
  checks permissions. [Assets](Assets.lean) supplies opt-in token models and
  lemmas such as `Token.conservation` and `Token.transfer_frame` about `moveFunds`.
- [Hashes](Hashes.lean) and [Fields](Fields.lean) implement deterministic
  operations. `HostState.signature_requires_fact` relates the default signature
  check to the configured fact lookup.
- [Operations](Operations.lean) is emitted inside each contract namespace
  because it depends on the contract's typed `State` and `ContractError`.
  It defines `SoroM.run`, `step`, storage operations and proof rules.

When extending the emitter, add a successful example and exercise failures.
If an operation needs a developer assumption, expose it in `lean-assumptions`
and preserve `.unmodeled` when the assumption is missing.
