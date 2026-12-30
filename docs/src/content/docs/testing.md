---
title: Testing contracts
description: Combine examples, generated transactions, security review, Certora Prover proofs and deployment checks in one workflow.
---

Run `soro test` beside `main.soro` to execute its tests on the local Soroban host. See the [test reference](/test-reference/) for discovery, assertions, authorization and fixtures. To add generated calls and static review without installing a prover, run `soro verify --quick`.

## Choose the right check

| Question | Run | Evidence |
| --- | --- | --- |
| Does this call reject, emit the right event or extend a TTL? | `soro test` | Concrete host observations. Use a mock for an expected call, a deployed dependency for integration, or a fixture to exercise private code. |
| Does a relation hold across inputs? | `soro test` with a parameterized test | Sampled inputs, including boundaries. A passing sample is not a proof. |
| Which entries write or require authority? | `soro analyze`, then `soro audit` | Static effects and advisory questions, without invoking the contract. |
| What happens across transactions? | `soro verify --quick`, then `soro verify` | Start with boundary sequences. The second run adds randomized histories and symbolic proofs. |
| Would the tests catch a missing check? | `soro verify --deep` | Advisory replay against edited contracts. Inspect surviving edits. |
| Does a requirement hold for every modeled successful call? | `soro verify` with a `spec` | Proof of supported claims under [model assumptions](/verification/host/). Check reachability separately. |
| What would the proof baseline contain? | `soro verify --infer` | Prover output without running the host suite or audit. |
| Does another build agree? | `soro verify` with [comparison options](#compare-implementations-and-deployment) | `--reference` compares traces; `--artifact` compares bytes; `--deployment` checks an instance snapshot. |

### What runs where?

A test defines setup, calls and expected observations. The local Soroban host runs the compiled WASM. A `spec` defines requirements independently of those examples. The host can evaluate a postcondition on recorded calls; Certora can translate the same condition into a symbolic check on instrumented WASM. Neither runs the other's scenarios: named `rule` blocks are symbolic only, and a mock in a test supplies no assumptions to a proof.

The Soroban ABI (`contractspecv0`) describes the public interface. It doesn't contain those requirements. A `.spec.lock` records reviewed guarantees and proof coverage; an `.audit.lock` records static effects and sites. A matching lock detects no drift in that baseline, not the absence of bugs. See [reviewing a change](/testing/review/) for a workflow.

## Verification profiles

Run `soro --help verify` for these defaults. Attempts are per parameterized test. Sequences are a separate budget for the whole contract. Random steps count calls per randomized history, after the boundary sequences. Mutations share one attempt limit across all scopes.

| Command | Attempts | Sequences | Random steps | Mutations | Audit | Prover |
| --- | --- | --- | --- | --- | --- | --- |
| `soro test` | 32 | 0 | 0 | 0 | no | no |
| `soro verify --quick` | 6 | 6 | 0 | 0 | yes | no |
| `soro verify` | 24 | 24 | 5 | 0 | yes | yes |
| `soro verify --deep` | 128 | 128 | 12 | 24 | yes | yes |
| `soro verify --infer` | 0 | 0 | 0 | 0 | no | yes |
| `soro verify --lock` | 0 | 0 | 0 | 0 | no | yes |

Every `verify` mode except `--quick` needs the [Certora toolchain](/verification/). Missing proof tools fail the run. `--infer` and `--lock` skip host tests, audit and `.audit.lock`, and write no HTML or JSON report. Pass a contract path after the command to work outside its directory. For unified verification, `--seed N` selects a deterministic input stream (default `0`); `--cases N` sets the attempt and sequence budgets separately to the same number, from 1 to 10,000.

In quick mode, increasing `--cases` can add property attempts, but automatic exploration stops at six boundary sequences. Each can call multiple methods. There are no randomized histories, automatic adversarial deployments, mutations or Certora proof checks. Static review and the `.audit.lock` comparison still run.

Boundary cases deliberately repeat values across arguments. For example, the first five `u32` attempts use zero, one, the maximum, zero again and the maximum minus one. Later attempts mix small and full-width values. The first six attempts cycle through enum and union variants in declaration order. Later attempts sample with replacement, so a run can miss variants beyond the sixth. To vary tags, symbols and optional presence independently in quick mode, increase the property budget, for example with `--cases 32`.

The `soro-v3` generator uses the seed, case number and position of each value to sample it. A record field in the first argument and the second argument have separate paths, as do a map entry's key and value. After the boundary cases, the generator chooses between small and full-width integers independently of the sampled bits. Use the same Soro version when reproducing a run from its seed: earlier versions used a different stream.

Each argument list shares a budget of 512 values, with at most eight levels below an argument. The generator reserves space for required fields and later arguments. To fit a recursive type, it can shorten a collection, leave an optional field empty or choose a smaller union variant. For example, a chain of `Node` values with a `next: Node?` field ends with an absent `next`. If no value fits, a property fails with the test and parameter names. Automatic exploration lists the affected entry in `unsupported`.

## Start with an example

Save this as `main.soro`, then run `soro test`.

```soro
contract Register {
    errors { Empty = 1 }
    event Added('added') single { count: u32 }
    instance owner: Address
    instance count: u32 key 'Count'
    init(admin: Address) { write owner = admin }

    pub fn add(n: u32) -> u32 {
        auth (read owner else trap)
        check n > 0 else Empty
        let next = (read count ?? 0) + n
        write count = next
        emit Added(next)
        return next
    }

    spec {
        add(n) {
            ensures authorized(old(owner))
            ensures result == old(read count ?? 0) + n
        }
    }
}

test "records the signer and the new count" {
    let admin = address(1)
    init(admin)
    mock auth
    assert add(3) == 3
    assert auths == [admin authorizes self.add(3)]
    assert events == [Added(3)]
    assert add(0) fails Empty
    assert inspect(count) == 3
}
```

The test checks **who** was asked to authorize, **what** was published and **which value** survived the rejected call. Recording requests with `mock auth` does not verify a signature.

## Turn an example into a property

Save this beside the example as `main.test.soro`. Each generated case starts on a fresh host. The two calls in a case share a ledger.

```soro companion
test "positive additions accumulate" (a: u32, b: u32) {
    assume a > 0 && b > 0
    assume a <= 4294967295 - b
    init(address(1))
    mock auth
    assert add(a) == a
    assert add(b) == a + b
}
```

`assume` expects a Boolean. A false assumption spends one attempt without replacing it. If every case is discarded the test fails. All assumptions must come first, before setup, loops and assertions. Check the discard count. Test rejected inputs independently: the first example still checks zero. Typed generators cover integers, Booleans, addresses, strings, bytes, collections and common user-defined types. They sample bounded shapes, not every encoding. For `Address`, generators mix deterministic contract fixtures (`1`–`4`) with Ed25519 accounts. For `MuxedAddress`, generators cover contract, account, muxed account and muxed contract variants. Use `address`, `account`, `muxed_address` or `xdr` for specific wire values.

## Check the same requirement on the host and in Certora

The register's [native `spec` block](/language/syntax/#native-specifications) applies to both tests. Try changing `+ n` in the **specification** to `+ n + 1`. The contract still builds and the explicit assertions still match, but `soro test` fails on the first successful addition. Restore the condition before continuing.

After a test completes without being discarded, `soro test` checks recorded calls against storage snapshots, results and authorization requests. It checks applicable `ensures` clauses and invariants on successes, including invariants after successful construction. It also checks supported standard and inferred observations. Deploying a dependency updates `events`, `auths` and `env::observed`. Only invocations of the program under test count toward its coverage, including after an upgrade. Fixture tests use their own program.

`soro verify` adds generated transactions and, outside quick mode, Certora Prover proofs directly on the compiled WASM. A successful-call condition says nothing about whether a call can succeed. Keep a successful example, check `no_success_observed` in the report and rely on the paired Certora reachability witnesses. Generated calls that reject are recorded by outcome; the runner checks rollback of contract data and installed code. A rejection alone is not a bug. Write assertions for calls that must succeed or return a particular error.

`soro verify` uses full-width `i128` by default. `--bounded-i128` selects a [smaller proof domain](/verification/host/#domain-bounds-and-unmodeled-host-functions). Host observations record requested principals and argument shapes. Use separate tests for signature and credential rejection.

Try `soro verify examples/tallies/tallies.soro --infer` from the repository root. Soro derives straight-line results, writes, authorization and other facts even without a `spec` block. Independent standards add requirements such as token accounting. Inference can faithfully describe a bug: compare it with examples and intended behavior. `--infer` and `--lock` run just the proof workflow. After review, `--lock` writes `NAME.spec.lock`; commit it to detect drift. See [formal verification](/verification/) for assumptions, unmodeled host calls and partial coverage.

## Explore sequences and adversarial calls

The runner first tries the arguments from the first successful example initialization, if available. If that example needs a different ledger or mocks and deployment fails, the runner resumes sampling. It tries one and nonempty collections, then zero and empty collections, then other boundary inputs. Each rejected deployment uses one sequence and ends it before any method calls. The runner reuses the first inputs that succeed in the generated environment, with occasional fresh inputs during randomized exploration. Supply a realistic deployment example if calls never get past initialization.

The first six sequences visit supported entries in declaration order with boundary inputs such as zero, one and integer extremes, including a round without credentials. Later sequences choose methods, vary argument and address relationships, switch authorization and advance the ledger. They try five transactions each, or twelve in deep mode. For each method they can reuse arguments from its first successful example call.

The stateful fuzzer keeps sequences that expose a new method success or error. Later attempts can reuse a prefix, change authorization and try a fresh suffix. `exploration` in the report counts executed prefixes and sequences that installed alternative contracts. Rejected deployments have no method calls to reuse. Deep mode keeps these attempts for mutation replay.

For contracts with interfaces, longer profiles also put alternative contracts at generated addresses 1–4. Use `helper:adversary` in an example for a specific dependency: `adversary(feed, 'reject')` returns contract error 1. Other modes are `'noop'` (unit without effects), `'trap'` and `'malformed'` (false, which may be valid for a Boolean interface). Assert what your caller should do in each case. Use the [multiple-contract helpers](/test-reference/#multiple-contracts-and-mocks) for realistic implementations and the [authorization helpers](/test-reference/#authorization-and-diagnostics) for signed credentials. A dependency that returns success without settling a transfer illustrates why a caller proof needs explicit assumptions about its counterparties.

## Read the report and retain failures

Open `target/verification/CONTRACT/report.html` from the working directory. `report.json` contains the same evidence for CI. Its `source` field records the absolute path with the parent directory resolved at verification time. Soro keeps the final filename because two links to one contract can have different companion tests.

The resolved source path must be valid UTF-8. Keep the physical source and output directories in place and leave the contract, imports, companion and baselines unchanged until verification finishes. The locks coordinate report writers; they do not freeze the filesystem.

Soro locks the source through publication. It reads the contract and companion before clearing earlier reports and replays for that source, even if the contract changed names or the read failed. A broken companion symlink fails the run. If another source used the same contract name, its report stays in place until the new suite compiles. Check the command status first: invalid options, a busy lock or an unreadable report can leave earlier files in place.

`suite_sha256` identifies the combined source and test companion text. It does not include imported files. Check `protocol` and `compiled_sha256` separately for the target and compiled WASM.

Read `host`, `proof` and `spec_lock` separately. Unified verification runs examples and exploration before invoking Certora Prover. If Certora Prover, Java 21 or solvers are missing, completed host results remain in the report, but a run that requires proofs still fails. Configure `SORO_CERTORA_JAR` (Certora Prover 8.22.0-soro.4) with Java 21 and `z3`, `cvc5` and `rustfilt` on `PATH` and rerun, or use `--quick` for host feedback.

| `proof` | `spec_lock` | What to do |
| --- | --- | --- |
| `checked` | `matched` or `absent` | Proof checks passed with no bundle skips or partially covered claims. This does not prove host-only behavior. Only `matched` confirms agreement with an existing baseline. |
| `partial` | `matched` or `absent` | Required checks passed, but the bundle has skips or a partially covered claim. Inspect `certora.skipped` and each row's `proof_note`. |
| `checked` or `partial` | `changed` | Proofs passed but the guarantees or coverage drifted. The command fails and leaves the lock intact. Review the diff before accepting it with `--lock`. |
| `incomplete` | `not checked` | Resolve the proof, required-claim or tool failure before comparing guarantees. |
| `not run` | `not checked` | Quick mode skipped both steps. |

Read `claim_summary` alongside the proof verdict. Each row in `claims` has a `channel`:

- `formal`: the symbolic proof target. Successful host calls can also provide examples. Missing method coverage and incomplete induction still cause a partial run.
- `runtime`: a requirement for concrete execution. Check `host` and `observations`. A zero count can mean you need a dedicated test.
- `audit`: a question about static effects, such as whether authorization precedes an upgrade. Inspect the audit separately.

For example, Tallies has 18 proven formal claims and two runtime requirements: rollback and rejection without credentials. Swap checks the order and arguments of both authorization requests, plus the event count. Its asset-contract tests also check balances after a failed second leg.

| Claim column | Verdict | Meaning |
| --- | --- | --- |
| `host` | `tested` | The evaluator checked the claim on concrete calls. |
| `host` | `refuted` | A concrete observation contradicted the claim. Inspect the failing input. |
| `host` | `not observed` | No observation, possibly because there is no evaluator for this claim. |
| `proof` | `checked` | The prover discharged this claim under the model assumptions. |
| `proof` | `partial` | Only part of the obligation was established. Read the coverage note. |
| `proof` | `unmodeled` | No proof credit for this claim. Check host evidence separately. |
| `proof` | `not applicable` | Runtime or audit requirement. For rollback, look for `host: tested` after a failed call. |
| `proof` | `not run` or `incomplete` | The row repeats the run verdict only when proof was skipped or did not complete. |

The first guard can prove its named error directly. Later guards have separate rows for non-return and error identity because an earlier guard may reject the same call.

- **Observation counts** count each invocation at most once per claim, even when the same condition appears in several clauses or also follows from inference. If an assertion fails, completed calls can still refute a claim. A case discarded by `assume` contributes no observations.
- **Coverage** records successful calls, errors and peak observed instruction and memory use by entry. A partial summary, unsupported generator or missing success is a gap to review. These are neither branch coverage nor worst-case resource bounds. Fixture tests count as examples but don't supply production witnesses.
- **Static review** lists possible effects and security questions. Use `soro analyze` for a compact summary or `soro audit` for details. Findings are advisory. `soro audit --lock` optionally saves `NAME.audit.lock`; both audit and unified runs fail if it drifts. Proof-only commands ignore it.
- **Observation limits:** `authorized(a)` checks a matching principal, contract and method. Even a scoped argument check cannot distinguish a full invocation from an identical custom tuple. Inferred unchanged-key checks compare entries across all three storage classes, including tagged keys, bare address or integer keys and single-address vectors. They detect insertions, deletions and value changes. TTL changes alone do not count.

In an audit, `stored(admin)@1` marks a read after a possible change to `admin`.
An earlier authorization still applies to an immutable local holding the old
value. It cannot establish the identity of a fresh read. A write or deletion
can affect any index of the same storage field.

### Interpret contract mutations

Try `soro verify examples/openzeppelin/fungible_pausable/fungible_pausable.soro --deep --cases 6`. After module expansion, Soro takes turns selecting one edit from each available scope: root functions (`root`), imported implementations (`imported`) and generated checks at guarded boundaries (`policy_guard`). They share **24 attempts total**. `--cases` changes the replay inputs, not this limit. Compare `attempted` with `eligible` in `mutation_summary` and its `scopes` breakdown. If `truncated` is true, some eligible sites were never tried.

Each edit removes one `auth`, `emit`, `check`, `write`, `delete` or `extend` statement, or changes `+`, `-`, `<`, `>`, `==` or `!=` at the top of another statement's first argument. Soro does not search nested expressions, mutate external contracts or replay fixture tests.

Soro replays examples, properties and generated histories once per mutant. A failed inferred observation is recorded while the remaining tests and native conditions run. An authored detection takes precedence. In `report.json`, inspect each `mutations` row's `scope`, `status`, `source` and `reason`:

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

`soro test` shrinks a failing property and prints bindings to standard error. Save the values yourself. Only unified `soro verify` writes replay files.

On a generated failure, look for `counterexample.test.soro` next to the report. Soro tries simpler inputs and removes steps while retaining the failure. Copy the test into the companion **before rerunning**.

For a failed assertion, shrinking preserves the ordered methods and errors of rejected calls up to and including the assertion. This covers errors bound earlier or used inside collections and Boolean expressions. Direct `==` and `!=` assertions on errors also preserve the error codes on both sides.

If a property fails an assertion and a contract check on the same run, shrinking keeps both failures. For an invariant, the same method must still violate it. If Soro cannot evaluate a check, it keeps the original inputs.

For a differential mismatch, shrinking keeps the same method and the complete observations from both sides of the failing call, including errors and ledger state before and after the call. This can retain extra setup steps. Soro checks that the generated assertions pass on the reference WASM and fail on the candidate. You can run the test with `soro test` without the reference. The test checks outcomes, authorizations and events throughout the history. A state mismatch adds a [ledger observation](/test-reference/#storage-and-ledger) at the failing step. This catches changes such as a missing deletion, a different expiry ledger or an upgrade to a different WASM, even when both calls return `unit`.

If Soro cannot reproduce the comparison with a test assertion, `report.json` contains `reference_history` with the minimized calls instead of a `counterexample` path. The history alone can pass. Use the `soro verify … --reference …` command in the error to repeat the comparison from the original directory. Keep the toolchain, sources, companion, reference WASM and run settings to reproduce the full run. If the companion linked to a previous counterexample, restore the original companion first: verification clears old output after reading its inputs.

## Compare implementations and deployment

```sh
soro verify --deep --seed 42 --cases 64 --reference reference.wasm
soro build --out reviewed.wasm
soro verify --artifact reviewed.wasm
soro verify --deployment instance.xdr --contract-id "$CONTRACT_ID"
```

`--reference` executes the same generated histories on a second WASM. It compares results, errors, storage including TTL, authorization, events and upgrades. Replay tests include the reference constructor outcome and, on successful deployment, its events and recorded authorizations. Choose a reference with the same ABI and storage layout. Agreement is evidence for those traces only.

`--artifact` requires byte equality with the fresh build. Soro always builds for protocol 30.

Byte equality identifies the build. It does not prove that the WASM preserves the behavior of the typed contract model.

Pass `--deployment` and `--contract-id` together. Soro reads a **binary XDR `LedgerEntry`** for the persistent contract instance. It checks the expected contract ID and compares the installed executable hash with the SHA-256 of the build. Obtain a trusted snapshot for the intended network and ledger. This offline comparison doesn't authenticate the snapshot, check freshness, verify dependency deployments or write to a network.

## CI

Run `soro verify PATH` on changes and `soro verify PATH --deep --seed N` periodically. Archive `target/verification/` even on failure. Test failures, violated requirements, unequal comparisons, checked baseline changes and incomplete required proofs return nonzero. Review missing evidence separately. Keep the two optional locks under version control; keep run counts, resource measurements and generated reports out of them.
