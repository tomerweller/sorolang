# Certora Sunbeam and Soro + Lean

Working notes · 14 December 2026 · Soro baseline: `2611ebc`

**Question:** Can a developer write a property as easily as a test, get a
useful example when it fails, and give another developer a proof they can
reuse? Sunbeam's documented workflow is a good model for the first two.
Soro's strongest example of the third is the proof that Swap settles using
two verified token contracts.

This comparison draws on public Sunbeam code and documentation and Soro's
checked examples. We haven't run matching jobs on Certora's cloud. We don't
yet have comparative data on time, cost or how many properties each tool
can discharge automatically.

## What each tool checks

| Question | Certora Sunbeam | Soro + Lean |
| --- | --- | --- |
| What does a developer write? | Rust rules using CVLR macros alongside a Rust contract | Lean propositions and proofs beside a Soro contract |
| What program is checked? | The submitted WASM verification build, translated to Certora's TAC representation | A Lean model generated from checked Soro IR before WASM lowering |
| Who finds the proof? | SMT solvers try to discharge generated verification conditions | The author directs symbolic execution and Lean tactics; the kernel checks the result |
| What if verification fails? | A violation can produce a counterexample and call trace. Timeout or unknown is inconclusive. | An open goal may mean a bug, a missing premise or a tactic that needs help. Executable examples can demonstrate a violation. |
| How are dependencies handled? | Public examples use summaries, nondeterministic values and mock clients | A consumer can assume a behavioral interface, then discharge it with an implementation theorem and a deployment binding |
| How is evidence shared? | The documented CLI submits a cloud job and links to an interactive report | Local proof checking, source-controlled theorems and a [dependency report](README.md#inspect-a-checked-proof) |

For an existing Rust contract, Sunbeam avoids a port. A proof of a Soro
port is a proof about that port. For a new protocol whose components will
be reused, Lean lets authors state general mathematical claims and build
later proofs from earlier ones.

## One property, two workflows

Suppose Alice has 10 tokens, Bob has 2, and Alice sends Bob 3. We expect
7 and 5. What happens if Alice sends to herself? What about Carol's balance?
Could the rule pass because every transfer fails?

In Sunbeam, a `#[rule]` can read the two balances, call `transfer`, then
use `cvlr_assert!` to check the differences. `cvlr_assume!` can restrict
that rule to distinct accounts. A separate rule can check an arbitrary
third account. `cvlr_satisfy!` can ask whether any execution reaches the
point after the transfer. A witness establishes possibility, not success
for every valid input.

In [the OpenZeppelin companion](../examples/openzeppelin/fungible_pausable/fungible_pausable.spec.lean),
start at `transfer_spec`. Its whole-ledger equality describes both writes
in sequence, so it covers self-transfers and unchanged accounts. The
statement also covers pause policy, funding, authorization and the event.
`preserves_supply` uses that result to prove a different property:
nonnegative balances sum to supply, with no fixed bound on holder count.
`#guard` exercises successful mutations to guard against an always-failing
implementation. The author still has to choose those examples.

**Experiment to try:** introduce an extra unit in the credit. The Soro
proof has previously caught this mutation. A more helpful failure would
show “Alice 7, Bob 6; total 13, expected 12” and offer a replayable test.
Those numbers illustrate the desired diagnostic, not a recorded solver run.

## What happens at a contract boundary?

The [Aquarius verification examples](https://github.com/Certora/aquarius-cantina-fv)
and [CVLR Soroban library](https://github.com/Certora/cvlr-soroban) illustrate
how mocks and summaries simplify external calls. The key review question
is whether the replacement covers all relevant behaviors of the actual
callee. An overly strong assumption can hide a failing execution.

[Swap](../examples/swap/swap.spec.lean) makes the obligation visible:

1. `Swap.fair_exchange` assumes both tokens satisfy `Fungible.Spec`.
2. `OzFungible.Linked.conforms` establishes the transfer law for the
   generated pausable token, including calls through its ABI.
3. `Soro.Fungible.routed_spec` connects that law to the network's selection
   of registered or installed code. `Swap.network_exchange` combines them.
4. `Swap.repeat_ready` shows why preserving the bindings matters to a
   later trade. [SingleOffer](../examples/single_offer/single_offer.spec.lean)
   reuses the same transfer law independently.

An executable counterexample replaces the second token with one that
acknowledges transfers without paying. Alice loses 7 X and receives 0 Y.
Rollback cannot protect her because the transaction reports success.
The proof depends on the implementation selected **now**, not merely the
one registered originally. We haven't found an equivalent end-to-end
proof artifact in the public Sunbeam examples reviewed.

## Where trust remains

Both approaches model Soroban host behavior. Review authorization,
storage expiry, cross-contract effects and any assumed cryptographic facts.
Soro distinguishes a missing interpretation (`.unmodeled`) from rejection.
Neither an axiom list nor a green verification report validates the model
against the running host.

Sunbeam checks lower in the stack and can expose lowering defects present
in the analyzed WASM. Check which build was submitted: the tutorial enables
the `certora` feature and CVLR supports verification-only substitutions.
Compare with the release build before extending a conclusion to deployment.

Soro's WASM and Lean model are separate outputs. A wrong WASM instruction
can coexist with a valid model proof. [Differential tests and primitive
proofs](../correctness/README.md#what-lean-checks) provide evidence, not a
general proof of equivalence. A network binding in Lean selects a modeled
implementation; it does not authenticate deployed bytes.

## Proposed direction, open for discussion

Keep specifications in Lean. Aim for a workflow where a developer states
the property, automation solves ordinary cases, and difficult cases leave
small, readable mathematical questions. A failed tactic should never be
presented as a contract bug without a witness.

| Priority | Experiment | Evidence of progress |
| --- | --- | --- |
| 1 | Generate verification conditions for common operations | Reprove `transfer_spec` with less contract-specific execution code and the same statement |
| 2 | Search for counterexamples | Replay a concrete extra-credit failure against the generated model and host |
| 3 | Check reachability | Flag a transfer that always fails despite passing a success-only theorem |
| 4 | Add solver support with proof reconstruction | Lean checks the resulting theorem without a new trusted solver axiom |
| 5 | Validate translation per compilation | Reject a deliberately incorrect WASM lowering even when the model proof passes |
| 6 | Make proof reports navigable | Trace a Swap guarantee back to its premises, implementation and code binding |
| 7 | Grow verified libraries | Reuse token guarantees in a liquidity pool, then add oracle and lending properties |

**Open questions:** Would a reader benefit more from seeing the remaining
proof obligations or an example execution first? Which operations are small
enough for an initial translation validator? For a fair comparison, can we
run matching transfer, self-transfer, authorization and reachability rules
with the same integer widths, initial states and host assumptions?

## Primary sources

- [Sunbeam user guide](https://docs.certora.com/en/latest/docs/sunbeam/usage.html)
  and [installation](https://docs.certora.com/en/latest/docs/sunbeam/installation.html)
- [Certora's WASM verification architecture](https://www.certora.com/blog/formally-verifying-webassembly)
- [Token rules](https://github.com/Certora/sunbeam-tutorials/blob/main/projects/token/solutions/solution_specs.rs)
  and [verification build](https://github.com/Certora/sunbeam-tutorials/blob/main/projects/token/justfile)
- [CVLR summary substitution](https://github.com/Certora/cvlr-soroban/blob/main/cvlr-soroban-macros/src/apply_summary.rs)
- [Soro verification semantics](../spec/verification.md) and [transfer interface](Interfaces/Fungible.lean)
