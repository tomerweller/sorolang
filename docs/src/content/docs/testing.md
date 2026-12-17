---
title: Testing contracts
description: Combine examples, generated transactions, security review, Certora Prover proofs and deployment checks in one workflow.
---

Run `soro test` beside `main.soro` to execute its tests on the local Soroban host. See the [test reference](/test-reference/) for discovery, assertions, authorization and fixtures. To add generated calls and static review without installing a prover, run `soro verify --quick`.

| While you're… | Run | What changes |
| --- | --- | --- |
| Working on one scenario | `soro test` | Examples and 32 attempts per parameterized test, without automatic sequences |
| Editing the contract | `soro verify --quick` | Six attempts per property and up to six boundary sequences. Skips Certora and `.spec.lock`. |
| Reviewing a change | `soro verify` | 24 attempts per property, 24 sequences including randomized calls, and checked proofs and baselines |
| Looking for missed bugs | `soro verify --deep` | 128 attempts and sequences, longer transaction histories, and up to 24 single-site mutations |

The last two commands need Java 21, `z3`/`cvc5` and [Certora Prover 8.22.0](/verification/). Missing proof tools fail the run. Pass a contract path after any command to work outside its directory. For unified verification, `--seed N` selects a deterministic input stream (default `0`); `--cases N` sets the attempt and sequence budgets separately to the same number, from 1 to 10,000.

In quick mode, increasing `--cases` can add property attempts, but automatic exploration stops at six boundary sequences. Each can call multiple methods. There are no randomized histories, automatic adversarial deployments, mutations or Certora proof checks. Static review and the `.audit.lock` comparison still run.

## Start with an example

Save this as `main.soro`, then run `soro test`.

```soro
contract Register {
    errors { Empty = 1 }
    instance owner: Address
    instance count: u32 key 'Count'
    init(admin: Address) { write owner = admin }

    pub fn add(n: u32) -> u32 {
        auth (require owner else trap)
        check n > 0 else Empty
        let next = read_or(count, 0) + n
        write count = next
        emit(topics: ['added'], data: next)
        return next
    }

    spec {
        add(n) {
            ensures authorized(old(owner))
            ensures result == old(read_or(count, 0)) + n
        }
    }
}

test "records the signer and the new count" {
    let admin = env::address(1)
    env::init(admin)
    env::mock_auth()
    assert add(3) == 3
    assert env::auths() == env::vec(env::auth(admin, self, 'add', env::vec(3)))
    assert env::events() == env::vec(env::event(self, env::vec('added'), 3))
    assert env::fails(add(0)) == env::error(Empty)
    assert env::read('Instance', 'Count') == 3
}
```

The test checks **who** was asked to authorize, **what** was published and **which value** survived the rejected call. Recording requests with `env::mock_auth()` does not verify a signature.

## Turn an example into a property

Save this beside the example as `main.test.soro`. Each generated case starts on a fresh host. The two calls in a case share a ledger.

```soro companion
test "positive additions accumulate" (a: u32, b: u32) {
    assume a > 0 && b > 0
    assume a <= 4294967295 - b
    env::init(env::address(1))
    env::mock_auth()
    assert add(a) == a
    assert add(b) == a + b
}
```

`assume` expects a Boolean. A false assumption spends one attempt without replacing it. If every case is discarded the test fails. All assumptions must come first, before setup, loops and assertions. Check the discard count. Test rejected inputs independently: the first example still checks zero. Typed generators cover integers, Booleans, addresses, strings, bytes, collections and common user-defined types. They sample bounded shapes, not every encoding. In particular, `MuxedAddress` generation uses ordinary addresses. Use `env::xdr` for specific wire values.

## Check the same requirement on the host and in Certora

The register's [native `spec` block](/language/syntax/#native-specifications) applies to both tests. Try changing `+ n` in the **specification** to `+ n + 1`. The contract still builds and the explicit assertions still match, but `soro test` fails on the first successful addition. Restore the condition before continuing.

After a test completes without being discarded, `soro test` checks recorded calls against storage snapshots, results and authorization requests. It checks applicable `ensures` clauses and invariants on successes, including invariants after successful construction. It also checks supported standard and inferred observations. A call running a different implementation after an upgrade doesn't count as evidence for the original method. Fixture tests use their own program.

`soro verify` adds generated transactions and, outside quick mode, Certora Prover proofs directly on the compiled WASM. A successful-call condition says nothing about whether a call can succeed. Keep a successful example, check `no_success_observed` in the report and rely on the paired Certora reachability witnesses. Generated calls that reject are recorded by outcome; the runner checks rollback of contract data and installed code. A rejection alone is not a bug. Write assertions for calls that must succeed or return a particular error.

Try `soro verify examples/tallies/tallies.soro --infer` from the repository root. Soro derives straight-line results, writes, authorization and other facts even without a `spec` block. Independent standards add requirements such as token accounting. Inference can faithfully describe a bug: compare it with examples and intended behavior. `--infer` and `--lock` run just the proof workflow. After review, `--lock` writes `NAME.spec.lock`; commit it to detect drift. See [formal verification](/verification/) for assumptions, unmodeled host calls and partial coverage.

## Explore sequences and adversarial calls

The first six sequences visit supported entries in declaration order with boundary inputs such as zero, one and integer extremes, including a round without credentials. Later sequences choose methods, vary argument and address relationships, sometimes reuse successful example arguments, switch authorization and advance the ledger. They try five transactions each, or twelve in deep mode. The runner uses a successful example initialization when available. A rejected constructor ends that sequence. Supply a realistic deployment example if calls never get past initialization.

The stateful fuzzer keeps sequences that expose a new method success or error. Later attempts can reuse a prefix, change authorization and try a fresh suffix. `exploration` in the report counts reused prefixes and sequences that installed alternative contracts.

For contracts with interfaces, longer profiles also put alternative contracts at generated addresses 1–4. Use `helper:env::adversary` in an example for a specific dependency: `env::adversary(feed, 'reject')` returns contract error 1. Other modes are `'noop'` (unit without effects), `'trap'` and `'malformed'` (false, which may be valid for a Boolean interface). Assert what your caller should do in each case. Use the [multiple-contract helpers](/test-reference/#multiple-contracts-and-mocks) for realistic implementations and the [authorization helpers](/test-reference/#authorization-and-diagnostics) for signed credentials. A dependency that returns success without settling a transfer illustrates why a caller proof needs explicit assumptions about its counterparties.

## Read the report and retain failures

Open `target/verification/CONTRACT/report.html` from the working directory. `report.json` contains the same evidence for CI. After parsing the suite, verification locks the destination for that contract name and clears earlier reports and replays before compilation. A concurrent writer fails. Check the command status first: errors before parsing can leave older files in place.

`suite_sha256` identifies the combined source and test companion text after removing the companion's protocol directive. It does not include imported files. Check `protocol` and `compiled_sha256` separately for the target and compiled WASM.

Read `host`, `proof` and `spec_lock` separately. Unified verification runs examples and exploration before invoking Certora Prover. If Certora Prover, Java 21 or solvers are missing, completed host results remain in the report, but a run that requires proofs still fails. Configure `SORO_CERTORA_JAR` (Certora Prover 8.22.0) with Java 21 and `z3`/`cvc5` on `PATH` and rerun, or use `--quick` for host feedback.

| `proof` | `spec_lock` | What to do |
| --- | --- | --- |
| `checked` | `matched` or `absent` | Every claim was proven by Certora with zero omissions. Only `matched` confirms agreement with an existing baseline. |
| `partial` | `matched` or `absent` | All safety rules, reachability witnesses and required `spec`/`policy` claims passed, while some inferred or host-only claims remain unmodeled in Certora 8.22.0 (annotated in `.spec.lock` and `report.json`). |
| `checked` or `partial` | `changed` | Proofs passed but the guarantees or coverage drifted. The command fails and leaves the lock intact. Review the diff before accepting it with `--lock`. |
| `incomplete` | `not checked` | Resolve the proof, required-claim or tool failure before comparing guarantees. |
| `not run` | `not checked` | Quick mode skipped both steps. |

- **Claims** show provenance, method, host observations and Certora status separately. `tested` means the evaluator checked this claim on concrete calls. `not observed` also covers claims with no runtime evaluator, such as quantified invariants or rejection policies. `checked` means Certora Prover discharged the compiled WASM rule under its stated assumptions; `partial` indicates an invariant verified on some entries with uncovered entries; `unmodeled` identifies claims outside Certora 8.22.0's Soroban host model (with an explicit note). Proofs and host checks can disagree; inspect the inputs, protocol and assumptions before changing either.
- **Observation counts** count each invocation at most once per claim, even when the same condition appears in several clauses or also follows from inference. Every applicable clause is evaluated.
- **Coverage** records successful calls, errors and peak observed instruction and memory use by entry. A partial summary, unsupported generator or missing success is a gap to review. These are neither branch coverage nor worst-case resource bounds. Fixture tests count as examples but don't supply production witnesses.
- **Static review** lists possible effects and security questions. Use `soro analyze` for a compact summary or `soro audit` for details. Findings are advisory. `soro audit --lock` optionally saves `NAME.audit.lock`; both audit and unified runs fail if it drifts. Proof-only commands ignore it.
- **Observation limits:** `authorized(a)` checks a matching principal, contract and method. Even a scoped argument check cannot distinguish a full invocation from an identical custom tuple. Inferred unchanged-key checks skip indexed instance storage, raw keys and untagged tuple keys. They compare values, not TTL. A claim's proof column repeats the run's proof status; the host count is separate.

### Interpret contract mutations

Try `soro verify examples/openzeppelin/fungible_pausable/fungible_pausable.soro --deep --cases 6`. After module expansion, Soro takes turns selecting one edit from each available scope: root functions (`root`), imported implementations (`imported`) and generated checks at guarded boundaries (`policy_guard`). They share **24 attempts total**. `--cases` changes the replay inputs, not this limit. Compare `attempted` with `eligible` in `mutation_summary` and its `scopes` breakdown. If `truncated` is true, some eligible sites were never tried.

Each edit removes one `auth`, `emit`, `check`, `write`, `delete` or `extend` statement, or changes `+`, `-`, `<`, `>`, `==` or `!=` at the top of another statement's first argument. Soro does not search nested expressions, mutate external contracts or replay fixture tests.

Soro replays examples, properties and generated histories against the original requirements before trying inferred observations. In `report.json`, inspect each `mutations` row's `scope`, `status`, `source` and `reason`:

| Status | Source | Interpretation |
| --- | --- | --- |
| `detected` | `test` | A test caught the edit through an assertion, invocation, storage failure expectation or mock expectation. Errors evaluating the test itself, such as division by zero in an expected value, are inconclusive. |
| `detected` | `spec` | A native condition failed on an example or generated call. This can include automatic token requirements as well as explicit `spec` clauses. |
| `inferred_only` | `inferred` | Only an observation derived from the original program caught the edit. This can happen without any authored checks. |
| `survived` | `null` | Replay found no difference that violated a check. Look for missing cases or equivalent behavior. |
| `inconclusive` | `null` | No reliable verdict, for example because compilation failed, the WASM was identical or a property discarded all attempts. |

`mutation_summary.inferred` counts inferred-only outcomes separately. Even if `mutation_summary.spec_lock` is `matched`, reviewing a baseline does not turn inference into an authored detection. Check `mutation_status` before interpreting an empty list: `not run` supplies no mutation evidence.

These advisory results never update source or locks. [Compiler mutation tests](/verification/status/) instead edit the compiler and require specific regression tests to catch the changes.

### Keep a failing example

On a generated failure, look for `counterexample.test.soro` next to the report. Soro tries simpler inputs and, for transaction histories, removes steps while retaining the failure. Copy the test into the companion **before rerunning**. Keep the failing expectation independent of the implementation. For a differential mismatch involving only storage or an upgrade, add an explicit state assertion or rerun with the reference. Retain the seed, cases, mode, toolchain, sources and comparison files to reproduce the full run.

## Compare implementations and deployment

```sh
soro verify --deep --seed 42 --cases 64 --reference reference.wasm
soro build --protocol 30 --out reviewed.wasm
soro verify --protocol 30 --artifact reviewed.wasm
soro verify --protocol 30 --deployment instance.xdr --contract-id "$CONTRACT_ID"
```

`--reference` executes the same generated histories on a second WASM. It compares results, errors, storage including TTL, authorization, events and upgrades. Replay tests include the reference constructor outcome and, on successful deployment, its events and recorded authorizations. Choose a reference with the same ABI and storage layout. Agreement is evidence for those traces only.

`--artifact` requires byte equality with the fresh build. By default the compiler targets protocol 30 or the companion's protocol directive. `--protocol 28` or `--protocol 30` overrides that target; it doesn't switch the installed Soroban host version.

Byte equality identifies the build. It does not prove that the WASM preserves the behavior of the typed contract model.

`--deployment` reads a **binary XDR `LedgerEntry`** for the persistent contract instance. It checks the expected contract ID and compares the installed executable hash with the SHA-256 of the build. Obtain a trusted snapshot for the intended network and ledger. This offline comparison doesn't authenticate the snapshot, check freshness, verify dependency deployments or write to a network.

## CI

Run `soro verify PATH` on changes and `soro verify PATH --deep --seed N` periodically. Archive `target/verification/` even on failure. Test failures, violated requirements, unequal comparisons, checked baseline changes and incomplete required proofs return nonzero. Review missing evidence separately. Keep the two optional locks under version control; keep run counts, resource measurements and generated reports out of them.
