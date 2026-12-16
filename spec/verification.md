# Formal verification with Lean 4

Start with the implementation alone. Use an optional `spec` block or
`NAME.spec.lean` beside `NAME.soro` for additional requirements.
From the repository root with Rust, Python 3 and Lean 4.36.0 on `PATH`:

```sh
cargo run --locked -- verify examples/tallies/tallies.soro
python3 lean/check.py
```

If an older generated model contains a `check` inside an `if` arm followed
by more statements in that arm, regenerate the model and rerun its proofs.
Older output could parse those statements as part of the failure path,
so the model skipped them when the check passed. This affected the Lean
model, including writes and calls after the check, rather than WASM lowering.

## Inferred guarantees

[Tallies](../examples/tallies/tallies.soro) has no handwritten specification.
The compiler follows local variables, getter calls, checked arithmetic and
storage updates. Lean checks the proof obligations against the generated model.
The [baseline](../examples/tallies/tallies.spec.lock) shows the checked
guarantees in Soro notation. To try this on another contract:

```sh
soro verify main.soro --infer
soro verify main.soro --lock
soro verify main.soro
```

In the unified report, `proof: checked` with `spec_lock: changed` means
the new obligations passed but the comparison failed. Review the diff;
the existing lock remains intact. A failed proof or missing Lean instead
reports `incomplete` and `not checked`. Both failures return nonzero and
retain completed host results. The [CI regression suite](../tests/verify_ci.py)
checks these cases separately.

`--infer` prints the same `spec ContractName { ... }` text that `--lock`
saves. The lock is a generated report, not another source file to maintain.
For example, `ensures unchanged_except(totals, user)` means all other
addresses retain their stored entries, including absence. A direct comparison
like `totals[user] == result` requires the entry to be present. `old(read_or(...))`
can supply a default for a missing pre-state entry.

Read the additional lock notation as follows:

* `invariant` combines the empty-state check and preservation by every entry.
  `forall` ranges over all keys of the specified type.
* `on_failure rollback` applies on failure. `rejects ... when ...` names a
  specific failure under explicit conditions. `root_allowlist_denies(user)`
  requires a root call using the simple allow-list, without a custom policy.
* `ensures` applies on success. `when` makes a clause conditional, and
  `fits` checks a mathematical result against a machine integer range.
* Inferred `authorized` clauses list local authorizations in order. An
  explicit or standard `authorized(who)` requires a matching local request
  without fixing the scope. `for invocation`
  covers the full invocation; a tuple lists scoped arguments. Counts refer
  to the current call's local log. `external_calls() == 0` means no external
  dispatch appears in its trace.
* `partial` marks methods without an automatic success summary or a checked
  method postcondition. Contract invariants still apply. `// Fungible` marks
  standard requirements and `// explicit` marks clauses from the source.

These report forms extend the smaller set of expressions accepted in a
handwritten `spec` block. The final checksum covers the underlying inferred
theorem statements and native propositions, so a change can trigger review even if the shorthand stays
the same. To inspect the proof code, use `soro emit-lean main.soro --proofs`.

Review the statements before saving. An implementation that adds an extra unit
can have a perfectly valid proof that it adds an extra unit. After locking,
that change produces a diff and fails verification. `--lock` replaces the
baseline only after checking the proofs. Commit the lock alongside the source.
Comparison is textual on generated claims, not a semantic equivalence test:
parameter renames can require review, and changes outside the recorded claims
can pass. Lock contents are never executed or used as proof premises.

The automatic fragment covers bounded straight-line summaries with local
helpers, scalar or address-keyed reads and at most one write, simple guards,
authorization and local events. Ordinary calls allow arbitrary child-world
effects. For constructorless counters whose writers all increment by
nonnegative amounts, the checker proves nonnegativity from empty storage
and preservation by each entry. A leading full-argument authorization check
can also yield a denial theorem under the root allow-list policy. Unsupported
methods are marked partial and still get a rollback theorem. Successful-call
claims alone do not imply that a call can succeed.

The repository checker checks reachable guarded module boundaries across
all examples. It runs the full generated checker for examples with locks or
explicit blocks. It also checks adjacent Lean proofs. For other examples,
it reports generated standard obligations as unchecked; invoke `soro verify`
to attempt them. In particular, the larger CappedToken and Harbor examples
do not have companion proofs discharging the fungible profile.
`lean Model.lean` alone checks definitions, not properties of your contract.

## Core guarantees and static review

`standard Core_v1` records the common rollback guarantee, backed by a
Lean proof for **each** public entry. The compiler separately checks
storage types and keys, arithmetic, acyclic calls and transitive `view` rules.
The common `on_failure rollback` line says `step` returns the pre-state on
failure. It does not cover transaction fees, resource consumption or a
successful caller that recovers from a child failure. Arithmetic can trap.
These language checks are not a proof of the compiler or of arbitrary WASM.

In `soro audit`, `may` is the checked IR's transitive set of possible local effects.
It includes helpers, callbacks and guards, even on branches that may never
run. It does not expand remote code, budget failures or all host errors.
The following lines explain individual sites; two listed events might be
mutually exclusive. A TTL renewal site is an attempt, not a promise that an
entry survives. `stored(x)` refers to the read at that point, unlike `old(x)`.
Static observations stay out of `.spec.lock`. To review changes to effect
sites separately, opt in with `soro audit FILE --lock`. This saves a sibling
`.audit.lock` without source coordinates or advisory messages. Subsequent
`soro audit FILE` runs fail on a changed snapshot and show the first difference.
Review the report before refreshing. Unified `verify` runs compare the snapshot;
proof-only `--infer` and `--lock` ignore it. See the [testing guide](../docs/src/content/docs/testing.md)
for host observations, generated scenarios and artifact checks.

```sh
soro analyze examples/swap/swap.soro
soro audit examples/swap/swap.soro
soro audit examples/upgrade/old_contract.soro
```

The audit lists possible writers and
renewal sites, then reports each public entry at its declaration (the module
import for expanded methods). It follows parameters through helpers and
forgets conditional authorizations at joins. `after` lists preceding local
requests, not proof of sufficient authority. A missing request may reflect
permissionless design, governance, delegation or a missed check. `?` means
unknown; `partial_sites` means the bounded explanation stopped. The `may`
set survives truncation. A `try` site marked `recover` can recover some
failures; it can still abort. No external behavior is assumed.

Iteration estimates count local source operations, adding both branches and
multiplying callback sites by their enclosing iteration limits. Key counts
bound possible additions, not net growth. Unknown factors need manual review.
They do not predict Soroban resource charges. Findings about TTL, rounding,
initialization, handover, event coverage, spending and authority are advisory.
The [Scout Soroban cases](https://github.com/CoinFabrik/scout-audit/tree/main/test-cases/soroban)
inspired these checks. Findings do not fail `audit`; a source error does.

## Module policies and standard profiles

For `policy token.transfer when !paused() else EnforcedPause`, Lean checks
the operation at its own boundary, including calls through local helpers.
Predicate failure propagates; a disallowed result produces exactly
`EnforcedPause`. Success therefore requires an allowed result. An outer
guard may fail first, and argument validation precedes the operation.
`always` imposes no guard. `unreachable` means the expanded operation was
pruned from the public call graph. This does not rule out a different
operation modifying the same storage.

Profiles generate requirements independently of the body. When selected,
they must be proved for `verify` to succeed:

* `Ownable`: with a single non-temporary scalar address named `owner`,
  `admin` or `next_owner`, `set_admin(Address)` and `set_owner(Address)`
  must authorize the previous principal for the invocation and store the
  successor. See [MintLock](../examples/mint_lock/mint_lock.spec.lock).
* `Upgradeable`: with the same authority convention, `upgrade(Bytes32)`
  must record full authorization before an upgrade of the supplied hash
  and leave that hash installed. See [Old](../examples/upgrade/old_contract.spec.lock).
  Other governance patterns remain subject to static review.
* `Pausable`: for `paused()` projecting `read_or(flag, false)`, `pause`
  and `unpause` with no arguments or one address must transition from
  the opposite state. These three profiles match void mutations.
* `Fungible`: in addition to the requirements below, compatible approvals,
  transfers, burns and mints check nonnegative amounts and single-event
  topics. `single_event` also requires the indicated payload for recognized
  record shapes; `single_event_topics` leaves data unconstrained. Burns
  subtract supply. Delegated operations require spender authorization;
  delegated transfers preserve supply. For the OZ temporary allowance schema,
  `spends_live_allowance` checks both storage expiry and the grant deadline,
  sufficient allowance, and the stored decrement with unchanged deadline
  for positive spending. Zero spending preserves the stored grant. This
  does not prove an approved transaction will succeed.

## Native specifications

Use a block to state independent intent. For example, a tally capped at 100:

```soro
spec {
    increment(user, value) { ensures result <= 100 }
}
```

`check` and `build` validate syntax and types. A false but well-typed property
still builds. The uncapped Tallies implementation fails this requirement.
`soro test` checks observable conditions on recorded calls after each
non-discarded test. A successful increment above 100 exposes this violation
even if every explicit assertion passes. A rejection does not exercise the
postcondition. [Parameterized tests and `assume`](https://tomerweller.com/sorolang/testing/#turn-an-example-into-a-property)
select concrete inputs; they do not constrain the Lean theorem.

`soro verify --quick` adds bounded boundary sequences and static review,
without checking Lean proofs or the specification lock. Full `soro verify`
also explores randomized histories with the default budget. Its proof step
regenerates the model in a fresh
directory, checks the optional companion and proves each obligation. Run it
from the project root so Lean imports match source paths.
An unresolved goal can mean either a defect or a limitation of automation.

* Put at most one [source block](https://tomerweller.com/sorolang/language/syntax/#native-specifications)
  in the root contract. Match public method parameter names and order
  exactly, without types. `result` is reserved. Neither `init` nor
  `__constructor` accepts a method specification. `ensures` clauses are conjoined and must hold on every
  successful standalone call (`s.linked = false`), even in states that violate
  the invariant. They do not establish reachability or an error policy.
* `invariant` clauses are conjoined. Prove them after successful construction
  from the default empty state (or directly there without a constructor), then
  prove preservation from invariant states for every successful public method,
  including views. Failure rollback follows separately from `step`. Upgrades,
  linked storage and changes between invocations need separate reasoning.
* `result` is the successful return value. `old` selects the pre-state;
  observations otherwise use the post-state. Use integer, Boolean and address
  values, comparisons, `!`, `&&`, `||`, `+`, `-` and `*`. Integers are
  mathematical, including in expressions involving fixed-width arguments.
  List `MuxedAddress` parameters in the header but do not reference them
  in clauses. Use a host test or Lean for the optional ID.
* `read_or` projects typed instance or persistent storage with a default for
  absence. A public getter returning such a read with a literal default and
  parameters as keys can stand for the projection. An optional guarded TTL
  renewal is ignored. Observations never run the getter, check host access or
  extend lifetimes. Use Lean for temporary storage and expiry.
* `authorized(a)` tests whether the local authorization log gained a record
  for `a` during the call. `authorized(old(admin))` requires an existing
  pre-state administrator. This does not specify scope, ordering, signatures
  or how a missing credential fails.

`soro emit-lean FILE --shared` exposes the propositions in
`Soro_ContractName.Native`. `--proofs` prints the checker body. For each
`post_METHOD`, `initial` or `keep_METHOD`, the checker tries the corresponding
`prove_` theorem in that namespace, then automatic execution rules and
arithmetic. It rejects transitive axioms outside `propext`, `Classical.choice`
and `Quot.sound`. `python3 lean/check.py` includes these checked theorems in
`target/lean/proofs.json`.

[Swap](../examples/swap/swap.soro) proves its local amount checks and
authorization records automatically without assuming honest tokens. Settlement
needs the [companion's token laws](../examples/swap/swap.spec.lean).
For fresh deployments exporting the `SEP41` group with a compatible transfer
and observable `total_supply`, Soro generates obligations for sender
authorization, transfer supply preservation and nonnegative supply. When the
contract also exposes `mint(Address, i128)` returning no value and an observable
`balance(Address) -> i128`, the fungible profile requires a successful mint to
increase both the recipient balance and supply by the requested amount.
This is an optional mint extension, not a SEP-41 requirement. The public
signature selects the obligations independently of the mint implementation.
The [pausable token](../examples/openzeppelin/fungible_pausable/fungible_pausable.soro)
specifies only administrator authorization and pause policy. Its
[lock](../examples/openzeppelin/fungible_pausable/fungible_pausable.spec.lock)
shows these alongside the accounting requirements. Its ledger proofs discharge the two
combined method specifications, initialization and fifteen preservation
obligations. Pause, unpause and simple getter summaries are inferred directly.

## Adapt the example

The checker discovers `examples/**/*.spec.lean` recursively and rejects a
companion without a matching contract. It emits shared models under
`target/lean/`, mirroring the source paths. For `examples/payments/vault.soro`
declaring `contract Vault`, start `examples/payments/vault.spec.lean` with:

```lean
import examples.payments.vault
open Soro Soro_Vault
```

The import follows the file path; the namespace follows the declaration.
Import additional generated modules the same way for linked calls. Shared
host checks such as [NetworkSpec](../lean/NetworkSpec.lean) stay in `lean/`.

Start with a concrete check, then replace the example inputs with theorem
parameters. For Tallies, this line after the `open` declaration demonstrates a
successful increment from an empty state:

```lean4
#guard (step (entry_increment "alice" 3) {allowed := ["alice"]}).1 == .ok 3
```

For general proofs, use `SoroM.run_bind` to expose intermediate states and
`failed_step_preserves` to reuse rollback. See the [runtime guide](../lean/README.md)
for other proof rules and how to rerun one companion file.

## OpenZeppelin fungible token

[fungible_pausable.spec.lean](../examples/openzeppelin/fungible_pausable/fungible_pausable.spec.lean) verifies the generated
[PausableToken](../examples/openzeppelin/fungible_pausable/fungible_pausable.soro) model, including
the [OzFungible ledger](../packages/openzeppelin/fungible.soro) expanded by the compiler.
The parent chooses mint authority and pause rules. Those claims do not apply
to other compositions or to the module's internal untracked operations.

`Sound s` means every balance is nonnegative and there exists a finite list
of distinct addresses covering all nonzero balances whose sum equals supply.
No particular list or number of holders is assumed. `deployment_sound`
establishes this on successful construction from the empty state.
`preserves_supply` proves it for the committed result of each of the eight
mutations below, including failures. Mint and burn **change** supply; they
preserve its equality to the sum. `Sound.bounds` bounds each account by supply.

| Successful call | Required behavior |
|---|---|
| `transfer`, `transfer_from` | Debit and credit the same amount, including self-transfers. Preserve supply. Use the underlying address for muxed recipients and include the ID in the event. |
| `burn`, `burn_from` | Debit the source and decrease supply by exactly the same amount. Neither may underflow. |
| `transfer_from`, `burn_from` | Authenticate the spender. Require sufficient live allowance. Positive spends reduce only the owner/spender grant and retain its expiry, even on self-transfer. Zero spends leave grants unchanged. |
| `approve` | Authenticate the owner. Replace only the selected grant, respecting ledger bounds. Approval is permitted while paused. |
| `mint` | Authenticate the stored administrator. Increase the recipient balance and supply together. |
| `pause`, `unpause` | Authenticate the administrator and flip only the pause flag in the business ledger. While paused no mint, burn or transfer can succeed. |

Each mutation theorem checks the authorization arguments and event appended
to the existing logs. Getter theorems preserve the business ledger, allowing
TTL renewal. The allowance getter accounts for both temporary storage expiry
and the grant's inclusive last ledger.

These ledger proofs use standalone typed storage (`linked = false`). `Ensures` states
what must hold **if** a call succeeds. It does not guarantee that every valid
request succeeds or specify every failure code. A separate `#guard` trace
exercises all eight mutations, including rollback after a delegated debit
fails. Signatures and host execution remain subject to the model assumptions
below. This specification is for Soro's port, not a certification of upstream Rust.

Run `python3 lean/check.py` to regenerate and check the proofs. To iterate
after generation, run `LEAN_PATH=target/lean lean -DwarningAsError=true examples/openzeppelin/fungible_pausable/fungible_pausable.spec.lean`.
For the corresponding host tests use `soro test examples/openzeppelin/fungible_pausable/fungible_pausable.soro`.

## Composing proofs: Swap and two tokens

[Swap](../examples/swap/swap.soro) makes six transfers. Each seller
deposits an offer, the buyer gets their minimum, and the seller gets the
remainder back. A successful call alone doesn't tell us what a token did.
[The Swap proof](../examples/swap/swap.spec.lean) separates four cases:

* **Arbitrary tokens.** `Swap.atomic` proves that failure restores the
  entire pre-state, even on the last call. A successful trade can still
  be unfair. In `Witness.dishonest`, Alice pays 7 X and receives 0 Y
  because Y acknowledges transfers without moving balances.
* **Assumed transfer behavior.** `Swap.fair_exchange` takes a
  [Fungible.Spec](../lean/Interfaces/Fungible.lean) for each token.
  A successful transfer must be nonnegative and funded, record source
  authorization, and change the observed balances by exactly the debit
  and credit, leaving every other balance alone. Both tokens must use a
  common observation of balances. This is the fragment of SEP-41 needed
  here, not a claim about every method or every world field.
* **Verified implementations.** `OzFungible.Linked.conforms` proves that
  rule from the generated pausable token's ABI decoder and transfer body
  using shared ledger cells. `Swap.openzeppelin` binds both addresses to
  that implementation with `via`, which enters a child frame directly.
  This version uses fixed code.
  The checked example gives Alice 5 Y for 7 X; pausing Y restores both
  original balances.
* **Network selection.** `Swap.network_exchange` uses the default generated
  hooks and `Network.route`. Both addresses must resolve to the verified
  contract, without an asset override. An installed hash takes precedence
  over registration. `upgrade_bound` reduces the new proof obligation to
  looking up the uploaded implementation and excluding an asset override.
  An unknown hash gives `.unmodeled`; the checked dishonest upgrade shows
  why a previous registration alone is insufficient.

On success, `Fair` gives both scoped authorization records, bounds on
both payments and the exact net change for every asset and account.
For distinct assets, traders and escrow, this leaves no net deposit in
Swap. When addresses coincide the deltas add. The three destination
addresses must decode as ordinary, unmuxed addresses. The proof doesn't
promise success, authenticate signatures or establish market prices.

`python3 lean/check.py` builds [shared proof rules](../lean/Proofs/Execution.lean)
and companions in import order. To reuse a companion, import its path
with the dotted filename quoted, for example
`import examples.openzeppelin.fungible_pausable.«fungible_pausable.spec»`.
Rerun the checker after changing an imported proof to refresh its `.olean`.

### Reusing the rules

1. Define a `Soro.Proof.Method α` in Lean for the result type `α`. Close
   over the method arguments. `pre` describes the required caller state;
   `post` describes a successful reply; `frame` constrains the changes to
   the world. Split failure policies by rejection code, invocation failure,
   host abort, unreadable receipt and missing interpretation. The defaults
   permit each failure, so a success proof alone says nothing about liveness.
2. Prove `Method.models` for a particular hook, or take it as an explicit
   premise. `soro_steps` handles ordinary monadic steps. At an external
   call use `soro_call ordinary_rule using ...` with the specialized law
   and proof of its precondition. The continuation gets the result, child
   world, pending calls, postcondition and frame. See
   [SingleOffer.withdraw](../examples/single_offer/single_offer.spec.lean).
   The rule is for ordinary calls only: a caught unreadable reply can retain
   writes and requires separate reasoning.
3. For linked storage, define a [View](../lean/Proofs/Storage.lean) with
   distinct keys, decoder and default. `View.read_write` requires successful
   decoding. `View.disjoint` protects unrelated keys and contracts;
   `View.update` carries a typed-field correspondence through a write.
   The observation does not grant access to archived data.
4. Express a state invariant with `Preserves`. `Preserves.bind` passes it
   through a sequence and `Preserves.commit` covers rollback.
   `Swap.repeat_ready` shows that the same transfer laws remain applicable
   across two trades even when one fails. Inspect the
   [proof report](../lean/README.md#inspect-a-checked-proof) to see which
   obligations remain assumptions.

## Execution

1. Validate public arguments in declaration order. Evaluate statements in source order, operands and arguments strictly left to right, exactly once. For writes evaluate the key before the value. For scoped authorization evaluate the principal before the listed arguments. Execute the operation only after its inputs succeed.
2. Evaluate only the selected `if`/`match` branch, the needed right operand of `&&`/`||`, or the fallback of `read_or` on absence. Malformed data and archival are not absence. A failed `check` raises its numbered error only after its condition evaluates successfully to false.
3. Stop at the first failure. Checked arithmetic never wraps. Preserve the distinction between a trap, a contract rejection, authorization failure and host failure. Roll back the failed invocation's changes. A caught child failure rolls back that child; a successful child with an unreadable return has **not** rolled back. Keep `Ok`, `ContractError`, `InvokeError` and `DecodeError` distinct. Unrecoverable failures escape.
4. Reject direct and mutual function recursion after module expansion. Only structured, finitely bounded iteration with `fold` and `repeat` is admissible. External invocations use host semantics, not local recursion.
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

Run `soro lean-assumptions examples/swap/swap.soro` for a static inventory, also
included in the emitted source. This lists dependencies across all branches;
it does not certify which assumptions a particular proof uses. Record your
bindings and economic hypotheses in Lean and inspect the theorem statement
as well as `#print axioms`.

`--shared` imports the same `SoroHost` module for each contract. Without it,
the emitter inlines the runtime for single-file use. See
[NetworkSpec.lean](../lean/NetworkSpec.lean) for a three-contract invocation,
scoped descendant authorization, persisted writes and nonce replay.

Choose the environment **per address**:

- Register a generated `contractModel` with `Network.register`. Use
  `net.invoke frame target method args` and carry the returned `World` into
  the next frame on success. Linked storage uses `cells` keyed by address and
  location, not the standalone `s_` fields. `history` includes committed child
  observations. Recursive calls to an active contract are rejected. Exhausting
  the model's call depth (default 32) reports `.unmodeled`.
- When a `let` binds a required record and an `if` expression selects a
  field from it, the model retains the map from the original read. It
  decodes the selected field on use. The `lazy_v2` upgrade can therefore
  read `points` from a V1 score before writing the new `level` field.
  A branch using the whole record still requires all current fields.
  The model reports `.decode` for missing or ill-typed projected fields.
  Other record reads can still decode eagerly; this is not a general
  guarantee of compatibility between storage schemas.
- Set `assets := fun t => if t == "x" then some {sac := true} else none`
  and seed `funds` to assume the standard token model. This takes precedence
  over registered code. SEP-41 operations include transfer, allowance, approval,
  burn and metadata. SAC adds configurable administration, mint, freeze and
  clawback. These are balance abstractions with model-specific errors; they
  omit classic trustlines, reserves, issuer rules and token event details.
- Quantify over a typed `Hooks` field or a `Contract` for adversarial behavior.
  Constrain its effects explicitly: a replacement hook can return any `World`.
  A missing destination is `.unmodeled`, never an assumed successful transfer.

`Network.upload` associates a code hash with a model; supply `uploaded` in
the frame as the eligible hashes. Deployment derives the address from the
network ID, canonical deployer and salt, and runs the constructor. Model
existing deployments in `installed`; upgrades assume compatible storage.

Common record decoders are generated structurally;
recursive or unsupported field layouts, or inline decoders exceeding 32 levels
or 32 KiB, require an explicit decoder hook. Supply functions in `s.hooks`
or quantify over them. A missing interpretation is `.unmodeled`, **not a possible
Soroban rejection**. Exclude this outcome explicitly in claims about real
executions. A hook receives `HostState` followed by its evaluated arguments;
the first argument of an interface call is the callee address. `World`
represents external effects. For pure operations return the original
`s.toWorld`. See [the executable comparisons](../tests/lean.rs).

| Hook reply | Ordinary call | Void `try call` | Scalar `try call` |
|---|---|---|---|
| `.ok x world` | return `x` | `Ok` | `some x` |
| `.rejection code` | fail | `ContractError` | `none` |
| `.invocation` | fail | `InvokeError` | `none` |
| `.unreadable world` | fail | `DecodeError`, retain world | fail decoding |
| `.abort` | fail | fail | fail |

Only `.ok` and `.unreadable` install a child world. Enclosing failure still
rolls it back. `permit` interprets authorization by contract, entry, principal,
scope mode and arguments. Otherwise `allowed` grants blanket access, the
immediate caller can authorize itself, and `credentials` are preauthenticated
roots with nonce, expiration and exact descendant paths. Use `Network.invoke`
for fresh transaction boundaries. This path model does not implement the full
host authorization tracker or authenticate account signatures. `signers`
assumes validated delegation. Budgets are outside the model.

SHA-256, Keccak-256, BN254 scalar arithmetic and Poseidon presets execute in
Lean. Signature checks, pairings and group operations require `facts` matching
operation and exact arguments or a hook. For signatures use `.boolean true`
or `.boolean false`; absence is unknown. Validity is separate from any
unforgeability assumption.

Use well-formed decoded inputs, states and hook results. Integers are `Int`
with checked operators and public scalar range checks; fixed byte parameters
have length checks. Nested values must already satisfy their bounds. `Bytes`
and Soroban strings are lists of bytes. Use canonical G/C/M StrKeys at wire
boundaries; abstract names have a fallback lexical order. Maps are unique,
ordered association lists. `Wire` implements logical SCVal ordering and
canonical XDR for supported numeric, Boolean, void, bytes, string, symbol,
address, vector and map values. Restrict wire claims to these types and
depth at most 100; host-only tags and opaque `composite` values are outside
the domain and cannot be round-tripped.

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
against Soroban and targeted model tests. See the [verification evidence](lean-manifest.md).
These tests cover particular traces. Proofs quantify over the generated IR
model, not the Rust frontend, lowering to WASM, or the actual Soroban host.
