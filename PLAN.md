# Soro implementation and acceptance plan

See also the [correctness gates C1–C10](correctness/PLAN.md).

Success means a developer can write, test and deploy a Stellar contract without learning Rust or WebAssembly, while existing Stellar clients can use it unchanged. All thresholds below are targets, not measured results. Correctness and security are release gates, not tradeoffs.

## Architecture

Build a standalone compiler in Rust. Parse Soro and its imports into a source-located AST, expand modules and policies, then resolve names and check types and effects to produce typed contract-aware IR. Keep authorization, host calls, ledger operations, events and checked arithmetic distinct until WASM lowering. Encode directly with `wasm-encoder`. No generated Rust, Cargo subprocess, LLVM backend or custom on-chain runtime.

Use native WASM locals internally when appropriate. Validate and encode Soroban values at boundaries. Use host-managed collections, object handles and the versioned environment definitions. Emit XDR specifications, environment metadata and optional contract metadata. Pin the target environment; reject unsupported features and validate binaries against the official host. Use the Rust SDK as an independent behavioral reference.

### Verification-ready architecture ([#1](https://github.com/tomerweller/sorolang/issues/1))

Guarantees are extracted from structured, typed contract IR **before** stack lowering or optimization, then proven on the unmodified release WASM with Certora Prover. Ordinary builds do not require the prover. Developers write specifications in native `spec` blocks. `soro verify` proves them and compares the result with the `.spec.lock` baseline; `soro emit-certora` writes the rule bundle and its assumptions. Soro first prototyped a Lean 4 model backend and replaced it with Certora. See [semantic rules, proof boundaries and the retired Lean proofs](spec/verification.md).

Keep checked operators, conditional branches, ledger reads, writes and deletes, TTL, both authorization forms, checks, events and both call forms distinct in the IR. Report unsupported nodes and assumptions; never silently approximate a proof. Extend rule coverage alongside new IR features, and list unmodeled claims instead of counting them as proven.

## Status

The language, standard library and conformance suite have working demonstrations. The [conformance results](conformance/README.md) and [proof coverage](spec/verification.md) are reported separately. A passing local host test is not evidence of testnet deployment. The release gates below have broader criteria than the demonstrations.

Outstanding: full nested ABI validation, [recoverable calls](docs/src/content/docs/language/calls.md) for results beyond void, integers, addresses and Booleans, more general module and generic support, production tooling, assurance and developer studies. Live testnet evidence is for the constant contract and source counter recorded below only. The measured scenarios are not a statement of equivalence for arbitrary inputs.

## Release gates

### 1. Technical proof

- [x] Emit a valid WASM function returning 42, with contract specification and environment metadata, directly.
- [x] Register and execute it on the official Soroban host.
- [x] Deploy the same artifact to Stellar testnet and invoke via Stellar CLI. Record network, artifact hash, contract ID and transaction evidence.

Constant contract evidence: [host and specification tests](tests/contract.rs) pass with `cargo test --locked`. `cargo run --locked --example answer` emits SHA-256 `7fde1d40dff67a506be26d73b64328ae0c6f9deb7fe29cc01bc37721a86c1700`.

Stellar CLI 30.0.1, testnet protocol 30: [uploaded unchanged](https://stellar.expert/explorer/testnet/tx/edfa308ee7a11f83fb94d2c4ee8eca6da4a73e731040bc250dd8d1102d192637) with `--optimize=false`, [deployed](https://stellar.expert/explorer/testnet/tx/ce02d554b34d5a38350c2c93f3c039247c8330837978d11cd5643ccf66c44679) as `CCUOXVPFBP4TZ4W6Z3AZJMVPVCSUJ3L2AQERNZQ3CREUVMVML6ZLCFHO`, and [invoked](https://stellar.expert/explorer/testnet/tx/ac18950c1e887c42145a51d6bb252d5e8845aed2317263208f610c82dc4d55df) with `--send=yes`. Result: `42`.

[Source counter](examples/soroban-examples/counter/counter.soro) on protocol 30 testnet: `CDKEZUFYWFHNPROBLRNBSWKE5HR3Q3AFBYOSDBXXHXVZ4WUSKIUU2FXN`, SHA-256 `2ff7e0510072ea48f8e839071bf38b9f1a5c0b2c718f4ee8106bb42d49b85360`; [deployment](https://stellar.expert/explorer/testnet/tx/5b294069b3ee22682767acccbc056bcf8257819bce154369d7c66c3484f7fa4a), [first call](https://stellar.expert/explorer/testnet/tx/d752424dfe08b572ac9f1b75299c83f8624564a9f491ba79dc5723c0a58fb025), [second call](https://stellar.expert/explorer/testnet/tx/13ea2fad60769e8c095f6b9597ec29817b80034c66f9bb244aaf332d1d7dd7f4).

### 2. Minimum viable language

- [ ] Public/private functions, constructors, static typing, local inference, checked arithmetic, structs, enums, pattern matching, optionals and contract errors.
- [ ] Instance, persistent and temporary storage with explicit TTL operations. Distinguish missing, archived and incorrectly encoded values. Preserve key encodings across upgrades.
- [ ] Full and scoped authorization, events, external calls and recoverable invocation errors. Distinguish a failed invocation from a successful call with an undecodable result.
- [ ] Ship a standalone `soro` executable with `new`, `check`, `build`, `test` and `fmt`. No separate Rust, Cargo, LLVM, WASM, Node or Docker installation for users. Local release build tested; binary distribution pending.
- [x] Compile and execute the MVP example suite, including SEP-41 and atomic swap. Achieve the source reduction targets below on the measured corpus.

### 3. Production candidate

- [ ] Complete all agreed conformance suites, contract deployment/upgrades, custom accounts, advanced cryptography, generics, modules and access policies.
- [ ] Reproducible binaries from identical pinned inputs, explicit protocol targeting, stable ABI and storage layout, upgrade and migration tests.
- [ ] Meet efficiency targets. Publish benchmarks and differential results.
- [ ] Add `deploy`, `invoke`, `inspect`, locked packages, language server, VS Code and Neovim support. `analyze` already reports function effects.
- [ ] Specify grammar, evaluation order, types, functions, arithmetic, storage, authorization, effects, errors, events, modules, ABI and compatibility independently of compiler code. Compile and test all normative documentation examples in CI.

### 4. Version 1.0

- [ ] Independent security reviews of compiler and financial libraries. Zero unresolved critical or high-severity correctness bugs, differential mismatches or crash regressions.
- [ ] Continuous fuzzing, permanent regression tests, at least 90% core compiler test coverage and a documented protocol compatibility matrix and update process.
- [ ] Stable language versioning policy, external usability validation and multiple independently developed contracts.

## Conformance and assurance

Pin upstream revisions, host, SDK and protocol in test fixtures. Require **100%** of agreed cases; document and justify any exclusions. For each example, validate the WASM, specification and testnet deployability. Run equivalent Rust and Soro WASM with the same inputs and initial state. Compare values, keys and state changes, authorization trees, events, errors and rollback. Turn every discrepancy into a regression case.

| Suite | Coverage |
|---|---|
| [Stellar examples](https://github.com/stellar/soroban-examples), MVP | Hello world, increment, authentication, custom types, events, errors, TTL, cross-contract calls, timelock, atomic swap, token |
| Stellar examples, full | Add atomic multiswap, liquidity pool, deployer, upgrades and custom account |
| [OpenZeppelin Stellar](https://github.com/OpenZeppelin/stellar-contracts) patterns | Fungible, burnable, capped, pausable and mintable tokens; NFT; ownership, roles, pause, Merkle proofs, timelock, governor and upgrades |

Composition must reject conflicting exports, invalid extension combinations, incomplete mutation policies and exposure of private write primitives. Test approvals while paused, allowance spending, mint/burn supply accounting and privileged paths through helpers.

Round-trip `bool`, signed/unsigned 32/64/128/256-bit integers, addresses including multiplexed destinations, symbols, strings, bytes and fixed bytes, timepoints, durations, vectors, maps, optionals, results, structs, enums and tuples through applicable XDR and Rust client boundaries. Verify Rust ↔ Soro, Soro → Soro, Soro → Stellar Asset Contract, TypeScript → Soro and Stellar CLI → Soro. Require ordinary network limits and no protocol changes.

Property-test arithmetic boundaries, zero division, signed operations, narrowing conversions and optimized/unoptimized equivalence. Reject unsafe conversions, uninitialized reads, non-exhaustive matches, missing returns and transitive writes in views. Preserve auth scope, failures and call order across optimizations.

Tests must run compiled WASM on the host. Support account creation, deployment, explicit principal authorization, auth-tree, event and error assertions, ledger time/sequence changes, storage inspection, cross-contract testing, resource reporting and generated inputs. Invalid source should yield actionable Soro locations and multiple independent diagnostics, never compiler internals or crashes.

## Measurements

Compare paired, behaviorally equivalent contracts with identical checks, TTL, events and errors. Publish per-contract measurements and medians, both with and without library abstractions. Pin toolchains, optimization settings, protocol and reference hardware.

| Metric | Required target | Stretch |
|---|---:|---:|
| Median non-comment source line reduction | ≥50% | |
| Median source token reduction | ≥40% | |
| Median WASM size vs optimized Rust | ≤120% | ≤80% |
| Median CPU and memory cost vs optimized Rust, each | ≤120% | ≤90% |
| Ledger reads and writes for equivalent operations | No increase | Fewer |
| Small incremental compilation | <200 ms | <50 ms |
| Ordinary clean compilation | <1 s | <200 ms |

Investigate any individual resource regression over 50% and unnecessary host calls. Benchmark increment, token balance/transfer/approval/mint/burn, swap, liquidity pool deposit/withdrawal, NFT transfer and Merkle verification.

No user-visible borrowing, manual memory management, environment passing, standard-type serialization or required macros. Make auth, storage class and external calls visible. Run counterbalanced tasks with Rust Soroban developers, other chain developers and newcomers. Target counter deployment under 15 minutes, authenticated registry under 30 and library token under 45. Require ≥90% comprehension and missing-auth detection, ≥40% median task-time reduction and ≥75% preference for Soro.
