---
title: Testing and verifying contracts
description: Combine examples, generated transactions, security review, Certora Prover proofs and deployment checks in one workflow.
---

Run `soro verify --quick` in a directory with `main.soro`. Soro compiles the contract to WASM, runs examples and generated calls on a local Soroban host, and reports what it observed alongside a static review. You can start with just the contract. No network, account or Certora installation is needed for this run.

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
    error Empty = 1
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
    assert env::auths() == env::vec(env::vec(admin, env::vec(self, 'add', env::vec(3), env::vec())))
    assert env::events() == env::vec(env::vec(self, env::vec('added'), 3))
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

`assume` expects a Boolean. A false assumption spends one attempt without replacing it. If every case is discarded the test fails. Keep assumptions before setup and check the discard count. Test rejected inputs independently: the first example still checks zero. Typed generators cover integers, Booleans, addresses, strings, bytes, collections and common user-defined types. They sample bounded shapes, not every encoding. In particular, `MuxedAddress` generation uses ordinary addresses. Use `env::xdr` for specific wire values.

## Check the same requirement on the host and in Certora

The register's [native `spec` block](/language/syntax/#native-specifications) applies to both tests. Try changing `+ n` in the **specification** to `+ n + 1`. The contract still builds and the explicit assertions still match, but `soro test` fails on the first successful addition. Restore the condition before continuing.

After a test completes without being discarded, `soro test` checks recorded calls against storage snapshots, results and authorization requests. It checks applicable `ensures` clauses and invariants on successes, including invariants after successful construction. It also checks supported standard and inferred observations. A call running a different implementation after an upgrade doesn't count as evidence for the original method. Fixture tests use their own program.

`soro verify` adds generated transactions and, outside quick mode, Certora Prover proofs directly on the compiled WASM. A successful-call condition says nothing about whether a call can succeed. Keep a successful example, check `no_success_observed` in the report and rely on the paired Certora reachability witnesses. Generated calls that reject are recorded by outcome; the runner checks rollback of contract data and installed code. A rejection alone is not a bug. Write assertions for calls that must succeed or return a particular error.

Try `soro verify examples/tallies/tallies.soro --infer` from the repository root. Soro derives straight-line results, writes, authorization and other facts even without a `spec` block. Independent standards add requirements such as token accounting. Inference can faithfully describe a bug: compare it with examples and intended behavior. `--infer` and `--lock` run just the proof workflow. After review, `--lock` writes `NAME.spec.lock`; commit it to detect drift. See [formal verification](/verification/) for assumptions, unmodeled host calls and partial coverage.

## Explore sequences and adversarial calls

The first six sequences visit supported entries in declaration order with boundary inputs such as zero, one and integer extremes, including a round without credentials. Later sequences choose methods, vary argument and address relationships, sometimes reuse successful example arguments, switch authorization and advance the ledger. They try five transactions each, or twelve in deep mode. The runner uses a successful example initialization when available. A rejected constructor ends that sequence. Supply a realistic deployment example if calls never get past initialization.

The stateful fuzzer keeps sequences that expose a new method success or error. Later attempts can reuse a prefix, change authorization and try a fresh suffix. `exploration` in the report counts reused prefixes and sequences that installed alternative contracts.

For contracts with interfaces, longer profiles also put alternative contracts at generated addresses 1–4. Use `helper:env::adversary` in an example for a specific dependency: `env::adversary(feed, 'reject')` returns contract error 1. Other modes are `'noop'` (unit without effects), `'trap'` and `'malformed'` (false, which may be valid for a Boolean interface). Assert what your caller should do in each case. Use the [multiple-contract helpers](#multiple-contracts-and-mocks) for realistic implementations and the [authorization helpers](#authorization-and-diagnostics) for signed credentials. A dependency that returns success without settling a transfer illustrates why a caller proof needs explicit assumptions about its counterparties.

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

## Test discovery

Put tests after the contract or in `main.test.soro` beside `main.soro`. The CLI reads both, inline tests first. Always pass the contract path. Each test needs at least one `assert`. No tests, an unused mock or a failed assertion makes the command fail.

From the repository root, try:

```sh
soro test examples/tallies/tallies.soro
soro test examples/cross_contract/contract_b.soro
soro test examples/openzeppelin/fungible_pausable/fungible_pausable.soro
```

Each block gets a fresh host with an empty authorization list. Calls within a block share state. The first ordinary contract call deploys automatically with no arguments. Use `helper:env::init` first if the constructor needs arguments. A companion file may start with `protocol 28` before any tests or fixtures to compile that suite and its dependencies for the older protocol. Otherwise the target is 30.

## Values and assertions

Test helpers use the `env::` namespace. An unqualified call such as `len()` invokes the contract, while `env::len(values)` counts test values. Construct declared data just as in the contract, for example `Entry(amount: 5, status: Status.Open)`. Refer to declared errors by name with `env::error(Paused)` or by code with `env::error(1)`.

| Expression | Meaning inside a test |
| --- | --- |
| `helper:env::address` | Deterministic contract address from a `u32` or a 32-byte hex string |
| `self`, `unit`, `true`, `false` | Current contract, void and Boolean values |
| `5`, `0x5u32`, `5u64`, `-5i32`, `5i64`, `5i128`, `5u128`, `5u256`, `-5i256` | Integer literals; use the exact argument type |
| `'topic'`, `"text"`, `helper:env::hex` | Symbol, string and raw bytes |
| `helper:env::xdr`, `helper:env::to_xdr` | Decode a hex-encoded Soroban value or serialize a value to bytes |
| `helper:env::vec`, `helper:env::tuple`, `helper:env::map` | Structural values. Map arguments alternate keys and values; keys must be unique. |
| `helper:env::get`, `helper:env::len`, `helper:env::unordered` | Index, count or sort a vector for order-insensitive comparison |
| `helper:env::fails`, `helper:env::error` | Require a failure and inspect the error, or construct an expected contract error |
| `helper:env::try_call` | Invoke the target by symbol and return the host result or error. Like a direct call, this deploys the target with no constructor arguments if needed. The host rejects direct calls to `__constructor`, including through `env::invoke_at`; use `env::init` for deployment. Tests can inspect a budget rejection and check rollback on a subsequent call. The runner retains the exhausted invocation's measured costs and applies the same limits to the next call. |

Use `let` for a local binding and `assert` for a Boolean condition. Compare values with `==` or `!=`. Ordering requires comparable values of the same kind. The test evaluator also supports `!`, short-circuit `&&` and `||`, `if` expressions, map field access and checked arithmetic on matching integer types at all four widths.

## Repeated inputs

```soro
contract Counter {
    instance n: u32
    pub fn next() -> u32 {
        let value = read_or(n, 0) + 1
        write n = value
        return value
    }
}
test "counts in order" {
    let expected = env::collect(4, i, i + 1)
    for i in 4 {
        assert next() == env::get(expected, i)
    }
}
```

`for i in n` uses zero-based indices and accepts 1–10,000 iterations. Each iteration starts with the outer bindings and retains host changes. Loops cannot nest. `helper:env::collect` builds a vector of up to 10,000 values, including an empty one for zero. `helper:env::sample_i128` generates a repeatable signed input from two `u32` values.

## Authorization and diagnostics

| Helper | Behavior |
| --- | --- |
| `helper:env::mock_auth` | Record requested authorizations without requiring credentials |
| `helper:env::no_auth` | Enforce an empty authorization list |
| `helper:env::auth_entries` | Install encoded Soroban authorization entries for enforcement |
| `helper:env::auths` | Inspect authenticated address and invocation-tree pairs |
| `helper:env::events` | Read successful contract events as emitter, topic vector and data |
| `helper:env::debug` | Enable diagnostics before the call |
| `helper:env::logs` | Read log entries as emitter and log data |
| `helper:env::diagnostic` | Check whether any diagnostic contains the text |

Inspect authorization and event results immediately after the call of interest. See [signed delegation](https://github.com/tomerweller/sorolang/blob/main/examples/modular_account/modular_account.test.soro) and [diagnostic logs](https://github.com/tomerweller/sorolang/blob/main/examples/logging/logging.test.soro).

## Storage and ledger

Use `'Instance'`, `'Persistent'` or `'Temporary'` for `kind`. Supply the actual [ledger key](/language/storage/#keys-and-indices), including the symbol and indices for an indexed entry.

| Helper | Behavior |
| --- | --- |
| `helper:env::store`, `helper:env::erase` | Seed or remove an entry directly, bypassing contract logic |
| `helper:env::has`, `helper:env::read` | Check presence or read a value. A missing value reads as `unit`. |
| `helper:env::entry_bytes` | Encoded size of an existing persistent ledger entry |
| `helper:env::ledger` | Set ledger number (`u32`) and Unix time (`u64`) |
| `helper:env::ttl_limits` | Set minimum lifetimes and the host maximum in ledgers |
| `helper:env::ttl` | Inspect remaining lifetime for the instance or a ledger entry |
| `helper:env::resources` | Last metered invocation’s `'write_entries'`, `'write_bytes'` or `'disk_read_bytes'` |
| `helper:env::unlimited` | Disable invocation resource limits on this host |
| `helper:env::reset` | Check pending mocks, replace the host and clear deployment state. Local bindings survive. |

## Multiple contracts and mocks

```soro
contract Reader {
    interface Feed { fn price(id: u32) -> u32 }
    pub fn quote(feed: Address) -> u32 { return call Feed(feed).price(7) }
}
test "uses the requested feed" {
    let feed = env::address(2)
    env::mock(feed, 'price', env::vec(7), 15)
    assert quote(feed) == 15
}
test "rejects a Boolean response" {
    let feed = env::address(2)
    env::adversary(feed, 'malformed')
    assert env::fails(quote(feed)) != unit
}
```

`helper:env::mock` queues an expected call. Calls to a given mock must match the queued order and arguments. A mock tests the caller, not the implementation of the other contract.

- `helper:env::init_at` selects an address and installs the contract under test there. `helper:env::target` changes the current target without installing code.
- `helper:env::deploy` compiles a dependency relative to the contract directory. Use `"self"` for another copy of the current WASM. `helper:env::invoke_at` calls a deployed contract without switching targets.
- `helper:env::wasm_hash` uploads a compiled dependency to the test host and returns its hash. Use `helper:env::asset` to create a Stellar asset contract from an XDR-encoded asset, optionally with issuer flags.

## Test-only fixtures

Use a companion file to expose private helpers or replace selected definitions. Put `fixture` declarations before or after tests. Select one with `test "name" with fixture_name { ... }`. Other tests still run against the original contract.

For example, put this in `main.soro`:

```soro
contract Prices {
    view fn fee(n: u32) -> u32 { return n / 10 }
    pub view fn total(n: u32) -> u32 { return n + fee(n) }
}
```

Put this in `main.test.soro`:

```soro companion
protocol 30

test "fee rounds down" with internal {
    assert fee(19) == 1
}
fixture internal {
    expose fee
}
```

Run `soro test main.soro`. `expose` is a line by itself. The extra export exists only in the fixture's test build. Verify public behavior against the unmodified contract as well.
