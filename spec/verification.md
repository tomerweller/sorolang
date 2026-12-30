# Formal verification with Certora Prover

Soro verifies compiled Soroban WebAssembly directly using Certora Prover 8.22.0-soro.4
(Sunbeam Soroban backend, `-smt_useBV`). Ordinary `soro build`, `soro test` and
`soro verify --quick` runs require no proof tools.

## Quick workflow

From the repository root, with Java 21, `z3`, `cvc5` and `rustfilt` on `PATH` and
`SORO_CERTORA_JAR` pointing to `certora-prover-8.22.0-soro.4.jar`:

```sh
cargo build --locked
export PATH="$PWD/target/debug:$PATH"
export SORO_CERTORA_JAR="$PWD/target/certora-prover-8.22.0-soro.4.jar"
soro verify examples/tallies/tallies.soro
soro verify examples/tallies/tallies.soro --infer
soro verify examples/tallies/tallies.soro --lock
```

Use `soro emit-certora FILE.soro --out FILE.certora.wasm` to write the
verification WASM bundle and inspect its rule summary, domain bounds and
unmodeled claims without invoking Certora Prover.

## Architecture

The contract defines obligations; the execution backend determines what
evidence it can provide. Tests and fixtures describe concrete host scenarios.
Their assertions do not become proof premises. The host also checks native
predicates on recorded calls, while named `rule` scenarios run only in the
symbolic model. A successful host call is a witness for that input, not a
substitute for a prover reachability check.

The host checks inferred `rejects Unauthorized` requirements on invocations
with the declared arity and argument types and an enforced empty authorization
list. Only a failed invocation with `Auth(InvalidAction)` satisfies this check.
Recording mode, supplied entries and deployments contribute no denial evidence.
The host can wrap constructor errors in `Context(InvalidAction)`, which does
not identify an authorization failure.

1. **[Guarantee extraction](../crates/soro-compiler/src/guarantees/)** derives a
   guarantee set from the type-checked contract IR and classifies proof
   support in the selected arithmetic domain:
   - Explicit [`spec { ... }` invariants, method `ensures` clauses and named rules](../crates/soro-compiler/src/spec.rs).
   - Module-boundary `policy` guards (`when pred() else Error`).
   - The `Fungible` profile for contracts that export the `SEP41` group,
     declare a constructor and expose a compatible transfer and supply getter.
   - Bounded straight-line symbolic inference (storage updates, monotonicity,
     framing `unchanged`/`unchanged_except`, arithmetic bounds, ordered
     authorization requests, event counts and inferred nonnegativity invariants).
   - Canonical `.spec.lock` rendering with a semantic SHA-256 obligations digest.
2. **[WASM rule compilation](../crates/soro-compiler/src/certora/compile/)** checks
   [model coverage](../crates/soro-compiler/src/certora/support.rs) and appends
   exported Certora rules to the release module. The [linker](../crates/soro-compiler/src/certora/wasm.rs)
   adds verifier imports, relocates function references and checks that the
   decoded sections and original instructions agree after relocation:
   - `__certora_policy_<idx>_<fn>`: assumes the policy predicate fails, invokes
     the guarded function and asserts `0` (proving the call traps or returns an error).
     For the first guard with a named error the rule sets `expect_error`
     before the call. A different code, ordinary trap or normal return fails
     the rule. Earlier guards can supersede a later guard, so later rules
     prove non-return and keep the named error under runtime requirements.
     `else trap` and quoted diagnostic messages have only a non-return claim.
   - `__certora_method_<fn>`: constrains input encodings (object tags alone
     do not guarantee live handles or fixed-length byte contents), snapshots
     `old(...)` storage reads, calls `<fn>` and asserts every supported claim.
     The symbolic ledger can supply byte patterns that a Soroban host cannot
     return. For `i64`, `u64`, `i128` and `Symbol` entries, methods, scenarios
     and invariant steps bound the initial tag below `Tag::ObjectCodeUpperBound`.
     The [key resolver](../crates/soro-compiler/src/certora/compile/initial.rs)
     follows release reads through helpers and aliases and includes storage
     observers. Later calls can use symbolic inputs and aliases of parameters
     and immediate literals. Keys that depend on a later result or an unresolved
     computation remain unconstrained and can produce spurious counterexamples.
     The bound admits other types' tags. Post-state checks still require the
     exact tags of the declared type.
     Constructor rules additionally assume empty initial storage for every
     unindexed field and every storage slot read or extended through
     `init` and its local helpers, failing closed when a read key cannot be
     resolved to constructor parameters or supported literals. This includes
     reads in iteration callbacks. For example, a callback can read a fixed
     key, but a key derived from its loop index leaves initialization uncovered.
   - `__certora_reach_<fn>`: companion reachability witness (`assert(0)` after a
     successful return) that must report `FAIL`, preventing vacuous method rules.
   - `__certora_inv_<idx>_step_<fn>`: preservation step for a supported entry point.
     The `step` segment keeps methods named `sat` or `init_reach` distinct
     from the invariant's witnesses.
     Missing entries or an unproved domain-closure condition limit coverage.
3. **[Prover execution](../crates/soro-compiler/src/certora/runner.rs) and
   [lock comparison](../src/test_runner/verification.rs).** Full-width `i128` is the default.
   `--bounded-i128` selects the smaller input and snapshot domain recorded
   in the lock. Only that mode can use the immediate-only sum optimization.
   The runner launches `java -Dcvt.soroban.wholeQuery=true -jar certora-prover-8.22.0-soro.4.jar <bundle.wasm> -smt_useBV -multiAssertCheck -loopIter 4 -t 45 -rule <rules>`
   in an isolated temporary directory. For bundles with full-width `i128` and invariant rules,
   the CLI enables `-Dcvt.soroban.scalarDefs=true` and replaces `-t 45`
   with `-t 150 -lowTimeout 150 -smt_BVSolvers z3:def -smt_overrideSolvers true`.
   One Z3 configuration avoids repeated sequential retries. The fork
   exposes single-definition scalar equations for substitution.
   For full-width scenarios with two or more `i128` let bindings, an
   `i128` input, snapshot and final read, Soro partitions the assertion
   by the small-tag test on each of those three values. All eight branches
   check the same result, including presence, tag and arithmetic checks.
   The complement includes invalid tags; no assumption discards them.
   Both transfer rules passed in isolation with the longest subquery taking
   42 seconds, while the unsplit delegated query timed out at 230 seconds.
   Exchange
   contracts without invariants keep the shorter schedule so that variable
   division can split early.
   The runner rejects duplicate `rules` fields and
   repeated rule names in `Reports/output.json`, and checks
   that every safety rule and native `satisfy` witness returns `SUCCESS`.
   The two token jobs also try a small-ledger search. Only a satisfying
   assignment from that search counts; proving safety always requires the
   unrestricted query.
   Method, policy and invariant reachability witnesses use a deliberate
   `assert(0)` and must return `FAIL`. A complete run exits with 100 if it
   reports any `FAIL` and zero otherwise. Only after all rules pass does
   `soro verify` compare the regenerated
   guarantees against an adjacent `.spec.lock` file.

Identical typed predicates within one method or invariant scope count once,
even when both authored and inferred. The explicit origin takes precedence.
Proof and host evidence follow the checked expression, including its storage
keys and quantifiers. A getter called `auth_count()` can share the spelling
of a runtime counter without sharing its observations or proof status.

The prover unrolls loops four times to cover the four 32-bit digits of
checked `i128` arithmetic. It still checks that no further iteration is
needed. The prover defaults to 45 seconds per query and a separate one-hour
wall-clock limit per invocation. Set `SORO_CERTORA_WALL_SECS` to a positive
number of seconds to change the latter. A timeout leaves the lock unchecked.
Set `SORO_KEEP_CERTORA=1` to retain each run's WASM, log and any generated
reports. Soro prints the directory path on stderr; remove it after review.

## Native specifications

`spec { ... }` blocks inside `.soro` contracts are erased from production WASM
and have three kinds of clauses. Named `rule` scenarios run only in the prover.
The local host runner and Certora Prover can both check supported forms of
the other two:

- `invariant <expr>` must hold after initialization and every successful public
  entry point.
- `<method>(params...) { ensures <expr> ... }` checks postconditions using
  parameters, `result`, `old(...)` pre-state reads, `read location ?? fallback`, `authorized(...)`,
  storage getters, `exists ...`, contract constants, `if` expressions,
  arithmetic (`+`, `-`, `*`) and Boolean logic (`!`, `&&`, `||`).
  Bare `result` refers to the return value. A constant cannot use that name.
  Access storage named `result` with `read result` or `exists result`.
  A specification cannot select a field such as `result.seller`.
  Bind parameters by position. A spec may use different names from the
  method, for example `id(x) { ensures result == x }` for `id(result: u32)`.
  Both evaluators select only one arm of `if` and short-circuit `&&` and `||`
  from left to right. An explicit integer suffix constrains the literal's
  range. Predicates use mathematical arithmetic, so for `const LIMIT = 5u32`,
  `-LIMIT` equals `-5`. As a `u32` argument or storage key, `-LIMIT` is out
  of range.
  `authorized(owner)` requires a stored address at return and checks its
  request. Deleting `owner` makes this predicate false, even when the
  previous owner authorized the call. Use `authorized(old(owner))` to check
  that previous owner. `authorized(old(current.seller))` checks an `Address` field
  of an unindexed instance or persistent record. The rule snapshots the
  named field before calling the entry point, assuming typed storage when
  present. `authorized(current.seller)` instead uses the field at return.
  Absence makes the predicate false. `authorized` checks for a successful
  request. Separate inferred conditions check scope, order and count.
  Storage indices use the field's declared Soroban tag. Direct parameters,
  results, storage reads and explicitly suffixed integers must match the
  index type. Unsuffixed literals must fit it. Certora rejects computed
  indices and literals outside its supported encoding. Use a named rule
  with a typed storage observer for computed keys.
- Temporary storage reads are rejected in `spec` blocks because expiry depends on
  ledger sequence advancement.

## Named Sunbeam rules

A `rule` inside `spec` describes a separate symbolic execution. Ordinary builds
check types and erase it. Only formal verification runs it; `test` and `--quick`
do not count it as host evidence. For a method `add(n: u32) -> u32` returning
the updated `total`:

```soro
rule twice(x: u32) {
    assume x > 0
    let first = call add(x)
    call add(x)
    assert result == first + x && first == old(read total ?? 0) + x
}
rule possible(x: u32) {
    call add(x)
    satisfy result == 42
}
rule overflow(x: u32) {
    assume read total ?? 0 == 4294967295
    assume x > 0
    call add(x)
    rejects
}
```

- Parameters are independent symbolic values. Include unused call arguments as
  observer keys to quantify over unrelated addresses. An `assume` restricts
  only its own rule, never an ordinary postcondition or another rule.
  In named rules, use `authorized(...)` only as the final assertion of a
  single call. Assumptions, bindings and arguments cannot depend on it.
- Calls take typed expressions. A direct binding of type `Address`
  also fits a `MuxedAddress` argument without conversion (tag 77 only);
  the reverse is invalid. Calls share one module and
  symbolic ledger, and use the release exports. This is a bounded sequence in
  one harness, not a sequence of network transactions. `old` reads before the
  first call, so it cannot reference call results. `result` is the last return.
  Parameters and bindings cannot shadow reserved names (including `true`,
  `false` and `result`), constants or storage. The name `init` is reserved
  for the constructor. `call init(...)` may appear first
  for a constructor with an enumerable, unindexed storage layout and no
  string keys. Otherwise
  the initial ledger is symbolic, not necessarily reachable from deployment.
- Finish with exactly one goal. `assert` holds on all returning paths and
  requires a successful witness. `satisfy` requires one returning execution
  meeting the condition, plus a check that evaluation is defined. `rejects`
  requires the prefix to reach the last call and that call never to return;
  it cannot identify a specific error. A witness shows possibility in the
  model, not a transaction replay. The trace covers requests in the current rule.
- Each goal produces `__certora_rule_NAME` and `__certora_witness_NAME`.
  Sunbeam forbids mixing assertions and satisfiability in one export. Both
  must succeed. Missing results, contradictory assumptions, unsupported ABI
  shapes and timeouts prevent promotion of the lock.

### Local values and storage observers

Use `let name: Type = expression` to save an immutable value before, between
or after calls. For a `persistent n[id: u32]: u32 key ['n', id]` field and a `put(k, v)` method
that writes one slot, this rule checks even an unrelated symbolic slot:

```soro
rule frame(x: u32, probe: u32) {
    let k: u32 = if x == 0 { 1 } else { x - 1 }
    let existed: bool = exists n[probe]
    let before: u32 = read n[probe] ?? x
    call put(k, if x == 0 { 7 } else { x - 1 })
    let seen: bool = exists n[probe]
    let after: u32 = read n[probe] ?? x
    let expected: u32 = if k == probe { result } else { before }
    assert after == expected && seen == (existed || k == probe)
}
```

`let name = expression` infers a type from parameters, constants, storage,
operators and earlier calls. `old(...)` retains its operand's type. An
unsuffixed integer literal or constant can take its type from the other
arithmetic operand or conditional arm. For example, if `x` is an `i64`,
`let y = if x < 0 { -1 } else { x }` also binds an `i64`. A minus sign
preserves the explicit suffix and the signed value must fit the type.
Use `let name: Type = expression` to specify
the destination type of a computed value. `let name = call method(...)`
binds the declared return type.

Local initializers and call arguments accept `if` values, `exists` and
`read location ?? fallback` with computed indices and typed fallbacks. Only the selected arm
or missing-slot fallback runs. Bind these values to names for use in goals.
`result` tracks the last call; `old` sees only original parameters and
initial storage. Point observations do not enumerate the ledger or prove a
sum over all keys. Use separate `satisfy` rules to demand both branch outcomes;
the ordinary witness covers one execution.

Direct parameters and prior returns keep their tagged representation.
A rule can forward a `u128`, `u256` or `i256` return to another call of
the same argument type. Use host tests to compute or compare those values.
Storage observers can forward `Bytes`, `Bytes32`, `String`, `Symbol` and
`MuxedAddress` using a fallback of the same type. They check the Soroban
tag, including both plain and multiplexed addresses for `MuxedAddress`.
An object tag alone cannot establish the contents or length of the object.
Computed integers must fit the destination type and the harness encoding
(56-bit immediate for `u64`/`i64`, full-width `i128` unless `--bounded-i128` is set).
Storage keys and fallbacks encoded as literal `i128` values in proof conditions
must fit the signed 56-bit immediate range `[-2^55, 2^55 - 1]`, or
`[-2^48, 2^48]` in bounded mode.
Range and evaluation failures are proof failures even for `rejects`, whose
witness must reach the final call with defined arguments.

### Conditional paths and fresh inputs

After any step, `assume` restricts the remaining execution using the current
state. Before the first call, storage reads use the declared types and
pre-state bounds, including in branch conditions and after local bindings.
After a call, the proof checks the representation of each value it reads.

`let n = symbolic<u32>()` introduces an independent input at that
point. It has the same domain as a rule parameter and cannot be referenced
before the binding or inside `old`. The harness allocates an independent
WASM parameter and binds its tagged value at the declaration for scalar
inputs. `symbolic<Bytes32>()` calls Sunbeam's `CVT_nondet_bytes_n_32`
to construct a byte object. `symbolic<[Any: Any]>()` uses `CVT_nondet_map`
to allocate a map handle. The map has no typed key or value guarantees.
These object constructors differ from ordinary tag-constrained parameters.

A terminal `if` must have an `else`. Each path ends with its own goal and
gets a separate rule and witness, with `__then` or `__else` appended to
the name. Both paths must be feasible. Branches can nest up to 16 levels.
Use a conditional value expression instead when one goal covers both cases.

```soro
rule choose(x: u32) {
    let first = call echo(x)
    let amount = symbolic<u32>()
    assume amount <= first
    if amount > 0 {
        let y = call positive(amount)
        let tag = wasm_low(y)
        let value = wasm_high(y)
        assert tag == 4 && value == amount && value <= first
    } else {
        call positive(amount)
        rejects
    }
}
```

Here `echo` returns its input and `positive` rejects zero. `wasm_low` and
`wasm_high` extract the low and high 32-bit words of a rule binding's tagged
Soroban value as `u32`. For a u32 the low word is 4. For an object the words
describe its handle, which cannot establish equality of the underlying data.
These names are reserved for helpers in specification expressions. Bind the
word before using it in arithmetic. Use `call wasm_low(x)` to invoke a public
method of that name.

### Low-level Sunbeam access

For WASM-level specifications outside the typed fragment, Rust callers can use
`certora::instrument_sunbeam(release, imports, build)`. Supply function import
signatures and build `wasm_encoder::Function` bodies with the relocated public
entry indices and import IDs. Use this for custom control flow between calls,
CVT nondeterministic data, map/byte helpers and calltrace imports supported by
the pinned JAR. `tests/certora.rs` demonstrates a real nondeterministic input,
a release call and both passing and failing assertions. The API validates the
module and checks structural preservation; it cannot establish that arbitrary
user-written harness code, memory use or assumptions are sound. Run custom
assertion exports with `certora::prove_harness(&wasm, &names, &options)` for
per-export results only. `prove_bundle` accepts read-only compiler bundles;
custom harnesses cannot contribute claims to a Soro lock. Neither
interface adds missing host semantics or proves linked-contract settlement.

## Inferred guarantees and `.spec.lock` baselines

Inference describes the implementation, including mistakes. Review `soro verify FILE --infer`,
then commit `FILE.spec.lock` via `--lock` to lock reviewed behavior against drift.
Method and storage names alone impose no ownership, pause or upgrade policy.
For example, the [pausable token](../examples/openzeppelin/fungible_pausable/fungible_pausable.soro)
states both pause transitions in `spec`. The [upgrade example](../examples/soroban-examples/upgrade/old_contract.soro)
requires an authorization request for its previous owner. For a straight-line
upgrade using a hash parameter, the proof checks the requested hash and the
host checks the resulting executable. Review
the order of authorization and upgrade separately with `soro audit`.

The digest includes storage names, key encodings, durability, index types and value
types, so changing a physical key invalidates the lock even if a getter keeps its name.
Implicit and explicit symbols with the same key after module expansion are equivalent.
The `soro-spec-lock-v3` digest covers the rendered report (including protocol
and prover profile) and a deterministic JSON encoding of the checked guarantees
and their dependencies. It uses sorted maps for declarations and preserves
the order of parameters, statements, operands and match arms. Source file
paths, positions and function table indices are excluded.

Each policy binds the guarded method's ordered argument types and layouts,
including those of private module targets. It also binds the checked predicate,
its transitive helpers and iteration callbacks. Renaming a local or a private
helper parameter preserves its binding. The digest includes resolved operations,
argument and result types, cast targets, record layouts and field indices,
numeric variant values and the error codes used by the guard or its callees.
For example, a `repeat` accumulator initialized to `Mode.A` uses that variant's
value. Constructing a private record containing `Mode.A` also binds the record's
field layout. Reading a `Mode` from a vector validates it against all declared
values. The validator does not use their names. Storage and exported signatures
bind the complete declaration, including those names.
Review these dependencies before replacing a lock, even if only the digest line
changed or you're upgrading from an older digest format.
`--lock` runs the prover and skips host execution.
The `guarantees` block records formal claims and coverage gaps. The
`requirements` block records runtime and static obligations separately. The
digest binds both blocks. Only a run report records observed host evidence.
Certora checks Boolean ordering (`false` before `true`) and signed and unsigned
64-bit comparisons across immediate and object encodings. Inferred address
ordering uses host observations because the model allows either sign for
unequal addresses.

The host checks an inferred invariant without quantifiers on successful
local calls whose starting state satisfies it. For example, if `setup` or an
older contract left `total` negative, the next increment supplies no evidence
for preserving `read_or(total, 0) >= 0`. The starting value must also have
the declared storage type, even if the old and new types are both integers.
Explicit and standard invariants still apply after every successful local call.
A snapshot does not establish an invariant over every
possible address. Such a `forall` claim receives no host observations.
Inferred invariants outside the model, including those over `u128`, `u256`,
`i256` or string keys, appear under runtime requirements. An unsupported
explicit invariant still blocks proof.

For `unchanged` and `unchanged_except`, the host compares the keys and
values for the declared field before and after the call. It checks indexed
instance, persistent and temporary storage, including bare indices and
single-address vectors. The exception covers only the specified key.
Extending a lease alone leaves the value unchanged.

CI checks these locked baselines (`tests/verify_ci.py`):

- `examples/soroban-examples/counter/counter.spec.lock`
- `examples/soroban-examples/mint_lock/mint_lock.spec.lock`
- `examples/openzeppelin/fungible_pausable/fungible_pausable.spec.lock`
- `examples/soroban-examples/single_offer/single_offer.spec.lock`
- `examples/swap/swap.spec.lock`
- `examples/tallies/tallies.spec.lock`
- `examples/soroban-examples/upgrade/old_contract.spec.lock`

A failed Certora proof leaves `spec_lock` as `not checked` and exits nonzero
while preserving completed host test and exploration results in
`target/verification/<Contract>/report.json` and `report.html`.

## Domain bounds and unmodeled host calls

When rules need linear memory, Soro reserves bytes `[64512, 65536)` of the
first page. Release loads, stores and host buffers must stay outside this
range. Host calls that build or unpack maps qualify when their key table is
static data that nothing overwrites. Unknown offsets and dynamic lengths
prevent certification, as does the growing memory that local records use. The
compiler also keeps [ordinary structs](../docs/src/content/docs/language/data.md)
there when they never leave the contract, so a rule that needs memory can
report this for a contract without a `local struct`.

The compiler can merge or inline internal functions. Rules find exported
methods by name. Each reachable policy keeps its guarded method and predicate
as separate functions for proof rules to call. An unreachable guard does
not prevent inlining its predicate elsewhere.

See [host assumptions and verification scope](../docs/src/content/docs/verification/host.md)
for supported calls, arithmetic domains, partial invariants and host-only evidence.

### Integer lowering

Rules normally use four 32-bit digits and a sign word, checking carries, borrows
and discarded product digits in every evaluated expression, including rule
premises. For example, `p || true` checks arithmetic in `p`, and `true || p`
skips it. An invariant still has to preserve the bounds on every storage slot
it mentions, even when the current state short-circuits a read.
In bounded mode, sums and differences of up to 128 known immediate `i128` values use signed
`i64` arithmetic before sign extension. Each payload has magnitude at most
`2^55`, so every intermediate has magnitude at most `2^62`. A conditional
binding qualifies only if both branches are known immediates.

## Swap settlement and rollback

The ordinary Swap lock covers the caller's price checks, refund arithmetic
and ordered authorization requests. Three CI controls exercise the
contract boundary. Their results are separate from the single-module lock.

* `settlement::linked_swap` deploys the compiled Swap and two instances of
  compiled PausableToken in one [linked verifier](https://github.com/tomerweller/CertoraProver/blob/soroban-linked-6/linked/README.md).
  The Rust test pins both JARs, compiles the modules and passes their original
  bytes to [the rule](../tests/certora/LinkedSwap.java). The companion uses
  the prover's Chicory parser and checks bitvector paths directly with Z3.
  It dispatches the actual external calls by address and exported symbol.
  Every invocation has fresh memory and its own relative object table;
  token storage persists by address. The test checks mandatory dispatch,
  scoped seller requests, transfer authorization, debits, credits, lifetime
  changes, attempted and committed events and resulting balances. On a short
  second collection, it requires `InsufficientBalance` after the first
  token's six balance writes. Injected errors after the second token's
  debit and credit and after the caller completes both legs exercise
  rollback after eight and twelve writes. All three failures must restore
  every storage entry, including presence and modeled TTL, and discard
  the events. A wrong recipient and an overcredit in token B must each
  yield a balance counterexample. The rule binds each authorization, write
  and event to its invocation. A third mutant moves the refund authorization
  to the payment, preserving the count and ordered principals. The rule must
  reject it for requesting authorization during the wrong transfer. A fourth
  mutant skips an extension on the seller's zero balance during the refund.
  The rule checks the full ordered write trace, including extensions that
  leave expiry unchanged: eight requests for both legs or five when the
  second collection fails.
  The same JAR runs caught-error controls where the parent commits, exposing
  a missing child rollback even when an outer abort would hide it. Nested
  branch controls require three paths and a counterexample unique to each.

  A [protocol 30 replay](../tests/certora/host_replay.rs) deploys the same
  bytes through real constructors. It checks positive and zero refunds and
  all three failures against the same expected outcomes, including ordered
  events and the complete contract data and expiry snapshot. Account auth
  nonces are outside this comparison. The symbolic fixture projects the
  initial state to seller balances with the pause flag absent. Supply,
  metadata and administrator state are checked for preservation on the host.

* `swap_transfer_journal` reads the targets and arguments of all six calls
  from compiled Swap. For each asset it checks collection of the offer,
  payment of the minimum and return of the difference, including a zero
  refund. The fork checks the method name, call kind and argument types.
  The journal checks all six balances after success and after the second
  seller comes up one unit short. A wrong-recipient mutant must fail.
* `settlement::compiled_token_leg` exercises that three-call sequence on
  compiled PausableToken with the token unpaused and the senders authorized.
  It checks the final balances on return and the `InsufficientBalance`
  error on a short collection. Separate witnesses check that the sequence
  can finish and that the failure preconditions can hold.

The controls use distinct parties, escrow and assets, positive `u32` offers
and minimums encoded as `i128`, and initially empty buyer and escrow
balances. The linked rule fixes distinct address handles, allows the sellers
and escrow to authorize, and seeds unpaused tokens with the sellers' funds.
An infeasible setup, unsupported reached operation, solver timeout or
exhausted exploration bound fails the linked check. It models a single ledger
with abstract lifetimes and no fees. The journal models atomicity;
the [host test](../examples/swap/swap.test.soro) checks rollback with two
real asset contracts. These rules cannot bind a deployed address to code
or establish the behavior of arbitrary callbacks or custom token contracts.

## Retired handwritten Lean proofs vs. Certora replacements and gaps

When Soro replaced Lean with Certora Prover 8.22.0, three handwritten `.spec.lean`
companion files (which reasoned over the pre-WASM typed Lean model rather than
compiled WASM) were retired. The table below tracks each retired guarantee,
what currently replaces it, and where formal proof coverage has an open gap:

| Retired file & theorems | What replaces it today | Open formal gap (Certora 8.22.0) |
| --- | --- | --- |
| `examples/openzeppelin/fungible_pausable/fungible_pausable.spec.lean`: per-method functional specs (`mint`, `transfer`, `transfer_from`, `burn`, `burn_from`, `approve`, `pause`, `unpause`, `balance`, `total_supply`, `paused`, constructor), pause policies, `total_supply() >= 0` (`prove_initial` + `prove_keep_*`) | Rules check the nine pause policy error codes, method postconditions, events, reachability and `total_supply() >= 0` across full-width inputs and snapshots. | Allowance expiry and ledger-wide supply accounting need separate evidence. |
| `examples/openzeppelin/fungible_pausable/fungible_pausable.spec.lean`: `Backed` / `Sound` (`deployment_sound`, `preserves_supply`: sum of all map balances equals `total_supply`) and `OzFungible.Linked.conforms` (linked cross-contract storage specification) | Separate successful-call rules check pointwise conservation: mint credits, burns debit and transfers move the same amount between distinct accounts. Self-transfers preserve every balance. An arbitrary `who` observes unchanged balances elsewhere, including a distinct spender. Includes delegated calls; direct transfers use plain `Address` recipients only. Supply deltas and transfer supply framing remain separate method checks. | The one-step checks leave deployment, map sums, allowance expiry and linked conformance open. Muxed-address projections are symbolic. Stateful host fuzzing (`tests/correctness.rs` `token_model`) samples multi-step conservation. |
| `examples/swap/swap.spec.lean`: `fair_exchange` | Price bounds, refunds, scoped authorizations and both linked transfer legs for positive u32 amounts and distinct parties and assets. | Arbitrary callees and callbacks require host tests. |
| `Swap.openzeppelin`, `network_exchange` | Linked execution checks the actual caller and both compiled token instances on the deployment above. | Network code identity, arbitrary routing and general initial balances remain open. |
| `Swap.atomic` | Linked errors restore both token namespaces and events. The asset-contract test checks the host's behavior. | The linked model implements frame rollback; this does not prove the network implementation. |
| `Swap.preserves_ready`, `repeat_ready` | No corresponding proof. | Neither deployment stability nor preservation of transfer laws across one or repeated swaps is modeled. |
| `single_offer.spec.lean`: `withdraw` | Successful withdrawal requires permission for the pre-state `current.seller`. The [SingleOffer lock](../examples/soroban-examples/single_offer/single_offer.spec.lock) also checks that permission on price updates, seller permission on creation, buyer permission on trade and positive input prices on creation and update. | `withdraw` has no local sign check. The retired nonnegative amount and balance delta relied on a token law. Certora does not model `Token.transfer`; `single_offer.test.soro` checks one invocation and both resulting balances on the host. |
| `correctness/Primitives.lean`: `roundtrip`, `canonical`, `checkedAdd`, `checkedSub`, `immediate` | Replaced directly by 5 Certora bitvector (`-smt_useBV`) rules in `tests/certora.rs` (`certora_proves_soroban_tag_primitives`). | Mathematical-integer `halves` (`(x / 2^64) * 2^64 + x % 2^64 = x`) is an algebraic identity rather than a WASM instruction check; `i128` limb reconstruction is differentially tested across 1,000,000 ABI calls (`tests/correctness.rs` `primitives`). |
