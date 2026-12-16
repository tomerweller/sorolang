# Soro implementation and acceptance plan

After M8: [correctness gates C1–C10](correctness/PLAN.md).

Success means a developer can write, test and deploy a Stellar contract without learning Rust or WebAssembly, while existing Stellar clients can use it unchanged. All thresholds below are targets, not measured results. Correctness and security are release gates, not tradeoffs.

## Architecture

Build a standalone compiler in Rust. Parse Soro and its imports into a source-located AST, expand modules and policies, then resolve names and check types and effects to produce typed contract-aware IR. Keep authorization, host calls, ledger operations, events and checked arithmetic distinct until WASM lowering. Encode directly with `wasm-encoder`. No generated Rust, Cargo subprocess, LLVM backend or custom on-chain runtime.

Use native WASM locals internally when appropriate. Validate and encode Soroban values at boundaries. Use host-managed collections, object handles and the versioned environment definitions. Emit XDR specifications, environment metadata and optional contract metadata. Pin the target environment; reject unsupported features and validate binaries against the official host. Use the Rust SDK as an independent behavioral reference.

### Verification-ready architecture ([#1](https://github.com/tomerweller/sorolang/issues/1))

Guarantees are extracted from structured, typed contract IR **before** stack lowering or optimization, then proven on the unmodified release WASM with Certora Prover. Ordinary builds do not require the prover. Developers write specifications in native `spec` blocks. `soro verify` proves them and compares the result with the `.spec.lock` baseline; `soro emit-certora` writes the rule bundle and its assumptions. Soro first prototyped a Lean 4 model backend and replaced it with Certora. See [semantic rules, proof boundaries and the retired Lean proofs](spec/verification.md).

| When | Required evidence |
|---|---|
| M1–M3 retrofit | Reject recursive call cycles, preserve expression types and source sites, test evaluation order, expose transitive per-function footprints via `soro analyze`. |
| M4–M5 | Keep checked operators, conditional branches, ledger reads/writes/deletes, TTL, both authorization forms, checks, events and both call forms distinct. Test first failure, rollback and successful calls with bad receipts. |
| M6–M7 | Report token write sets. Reject private state access from parents/siblings, indirect policy bypasses and storage-key collisions. Test negative compositions. |
| After M6, alongside M7–M8 | Prototype a proof backend for Tallies, Swap and Harbor. Report unsupported nodes and assumptions; never silently approximate a proof. Track independently of WASM conformance. |
| After M8 | Prove every locked example with the pinned Certora Prover on its release WASM and compare coverage-annotated `.spec.lock` baselines. Extend rule coverage alongside new IR features, and list unmodeled claims instead of counting them as proven. |

## Vertical milestones

| Step | Deliverable | Demonstration |
|---|---|---|
| M0 | Direct WASM backend spike | A spec-bearing `answer() -> u32` executes as 42 on the official host without a parser |
| M1 | Lexer, parser, diagnostics and typed arithmetic | Compile source functions; check arguments, results and overflow |
| M2 | Counter | Read, default, update and persist a ledger value across invocations |
| M3 | Addresses and authorization | Per-user persistent state, full and scoped auth, negative tests |
| M4 | Data and effects | Structs, enums, matching, optionals, numbered errors, events, TTL and view checking |
| M5 | Cross-contract calls | Checked i128, token transfers, swaps, rollback and distinct recoverable failure paths |
| M6 | Fungible token | Complete SEP-41 contract, Rust client interoperability |
| M7 | Reuse | Encapsulated modules, named groups, exhaustive policies and standard library |
| M8 | Conformance | Pinned example suite, differential testing, effect and benchmark reports; publish separate proof coverage status |

Merge changes through pull requests after CI passes. Record test commands and evidence for each gate. A passing local host test is not evidence of testnet deployment.

### Execution record

The M0–M8 vertical prototypes have working demonstrations. Release gates below have broader criteria than the demonstrations.

| Steps | Evidence |
|---|---|
| M0–M3 | [ABI tests](tests/contract.rs), [language tests](tests/language.rs), [source counter](examples/counter/counter.soro). Protocol 30 testnet `CDKEZUFYWFHNPROBLRNBSWKE5HR3Q3AFBYOSDBXXHXVZ4WUSKIUU2FXN`, SHA-256 `2ff7e0510072ea48f8e839071bf38b9f1a5c0b2c718f4ee8106bb42d49b85360`; [deployment](https://stellar.expert/explorer/testnet/tx/5b294069b3ee22682767acccbc056bcf8257819bce154369d7c66c3484f7fa4a), [first call](https://stellar.expert/explorer/testnet/tx/d752424dfe08b572ac9f1b75299c83f8624564a9f491ba79dc5723c0a58fb025), [second call](https://stellar.expert/explorer/testnet/tx/13ea2fad60769e8c095f6b9597ec29817b80034c66f9bb244aaf332d1d7dd7f4). |
| M4–M5 | [Records](examples/records/records.soro), [signed arithmetic, rollback and void receipts](tests/calls.rs), [IR](src/ir.rs). `soro analyze examples/records/records.soro` distinguishes reads, writes, deletes and TTL. |
| M6–M7 | [SEP-41 client](tests/token.rs), [policies and negative compositions](tests/modules.rs), [Certora policy rules](tests/certora.rs). `approve` in Harbor writes grants only; the guard applies on local and exported mutation paths. |
| M8 | [16 differential traces against 19 reference modules](conformance/README.md), [paired size, CPU, memory, footprint and source reports](conformance/RESULTS.md). Run `cargo test --locked` for local tests, `python conformance/build.py` then `python conformance/report.py` for paired runs. The [Certora proofs](spec/verification.md) run separately under Certora Prover 8.22.0. |

Outstanding beyond these demonstrations: full nested ABI validation, [recoverable calls](docs/src/content/docs/language/calls.md) for results beyond void, integers, addresses and Booleans, more general module and generic support, the [pending OpenZeppelin confidential verifier](conformance/oz-tests.txt), production tooling, assurance and developer studies. Live testnet evidence is for the M0 constant and source counter only. The measured scenarios are not a statement of equivalence for arbitrary inputs.

## Release gates

### 1. Technical proof

- [x] Emit a valid WASM function returning 42, with contract specification and environment metadata, directly.
- [x] Register and execute it on the official Soroban host.
- [x] Deploy the same artifact to Stellar testnet and invoke via Stellar CLI. Record network, artifact hash, contract ID and transaction evidence.

M0 evidence: [host and specification tests](tests/contract.rs) pass with `cargo test --locked`. `cargo run --locked --example answer` emits SHA-256 `7fde1d40dff67a506be26d73b64328ae0c6f9deb7fe29cc01bc37721a86c1700`.

Stellar CLI 30.0.1, testnet protocol 30: [uploaded unchanged](https://stellar.expert/explorer/testnet/tx/edfa308ee7a11f83fb94d2c4ee8eca6da4a73e731040bc250dd8d1102d192637) with `--optimize=false`, [deployed](https://stellar.expert/explorer/testnet/tx/ce02d554b34d5a38350c2c93f3c039247c8330837978d11cd5643ccf66c44679) as `CCUOXVPFBP4TZ4W6Z3AZJMVPVCSUJ3L2AQERNZQ3CREUVMVML6ZLCFHO`, and [invoked](https://stellar.expert/explorer/testnet/tx/ac18950c1e887c42145a51d6bb252d5e8845aed2317263208f610c82dc4d55df) with `--send=yes`. Result: `42`.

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
