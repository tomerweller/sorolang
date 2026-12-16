# <img src="docs/public/soro.svg" alt="" width="36" height="36"> Soro

Soro is a small, statically typed language for writing smart contracts on Stellar. It compiles directly to Soroban WebAssembly (WASM). The language has built-in syntax for ledger storage, authorization, events, and cross-contract calls.

[Language reference](https://tomerweller.com/sorolang/) · [Quickstart](#quickstart) · [Soro vs. Rust](#soro-vs-rust) · [Testing](#testing-contracts) · [Examples](#examples) · [Formal verification](#formal-verification-with-certora)

> **Experimental:** Soro targets Soroban protocol 30 by default. It has not been audited for production use.

## Soro vs. Rust

<!-- benchmarks -->
| Faster rebuilds | Smaller deployable WASM | Smaller core WASM | Fewer CPU instructions | Fewer source lines |
| ---: | ---: | ---: | ---: | ---: |
| **196×** | **25.4%** | **40.5%** | **19.8%** | **62.3%** |

Medians vs. the Soroban Rust SDK: [warm CLI rebuilds after an export rename](conformance/README.md#contract-build-times) on 5 Stellar examples, WASM and source sizes for 98 cases with matching export names, and modeled CPU for 3,758 paired calls.
Core counts the header and all standard sections, excluding custom sections. Only the complete WASM is for deployment. Soro has a larger core in [0 of 98 cases](conformance/SIZES.md).
[Explore Soro vs. Rust](https://tomerweller.com/sorolang/compare/) · [Reproduce the measurements](conformance/README.md)
<!-- /benchmarks -->

Size, source and CPU measurements cover Stellar, OpenZeppelin and Blend. Source counts exclude imported libraries on both sides. CPU measures modeled work on the same Soroban host, not fees or elapsed time.

For CLI performance, see the [build-time measurements and reproduction steps](conformance/README.md#contract-build-times).

## Quickstart

Install [stable Rust and Cargo](https://www.rust-lang.org/tools/install). The CLI includes a local Soroban host, so you can build and test contracts without a separate WASM toolchain or a Stellar account.

```sh
git clone https://github.com/tomerweller/sorolang.git
cd sorolang
cargo build --locked
export PATH="$PWD/target/debug:$PATH"

soro new demo
soro test demo/main.soro
soro build demo/main.soro
```

The test should pass and the build should create `demo/main.wasm`. Open `demo/main.soro` to see the counter and its test:

```soro
contract Counter {
    instance count: u32 key 'COUNTER'

    pub fn increment() -> u32 {
        let next = read_or(count, 0) + 1
        write count = next
        extend instance(threshold: 50, to: 100)
        return next
    }
}

test "increments persist" {
    assert increment() == 1
    assert increment() == 2
}
```

`read_or(count, 0)` reads the stored count or starts at zero if the entry is absent. Each call saves the new count and asks the host to extend the contract’s lifetime. Calls in one test share state; each test starts with a fresh host.

Try the [per-user counter](examples/tallies/tallies.soro), which requires each user to authorize changes to their own total, or follow the [testnet deployment guide](https://tomerweller.com/sorolang/start/).

You can also inspect a [counter deployment on testnet](https://stellar.expert/explorer/testnet/tx/5b294069b3ee22682767acccbc056bcf8257819bce154369d7c66c3484f7fa4a) and the two calls that returned [1](https://stellar.expert/explorer/testnet/tx/d752424dfe08b572ac9f1b75299c83f8624564a9f491ba79dc5723c0a58fb025) and [2](https://stellar.expert/explorer/testnet/tx/13ea2fad60769e8c095f6b9597ec29817b80034c66f9bb244aaf332d1d7dd7f4).

## CLI

Run `soro --help` for commands and flags, or read the [CLI reference](https://tomerweller.com/sorolang/cli/). File commands default to `main.soro` in the current directory. Use `soro --help builtins` and `soro --help testing` to look up built-ins and test helpers offline.

## Testing contracts

Start with `soro verify examples/tallies/tallies.soro --quick`. Open `target/verification/Tallies/report.html` to review examples, boundary calls and advisory static findings. Omit `--quick` to add randomized histories, Certora proofs and `.spec.lock` comparison. The [report](https://tomerweller.com/sorolang/testing/#read-the-report-and-retain-failures) distinguishes a changed baseline from a failed proof.

Use `--deep` for [contract mutation testing](https://tomerweller.com/sorolang/testing/#interpret-contract-mutations). Root functions, imported code and policy guards share 24 attempts. Review test and native specification detections separately from changes caught only by inference.

`soro test examples/tallies/tallies.soro` runs the [tests beside the contract](examples/tallies/tallies.test.soro). Pass the contract path, not the `.test.soro` file. Tests can deploy multiple contracts, install signed authorizations, advance the ledger, inspect storage and check events. The runner also checks observable [native specifications](https://tomerweller.com/sorolang/language/syntax/#native-specifications) on the calls it records, without the prover.

Run `cargo test --locked --test upstream` to execute the [imported cases](conformance/README.md#native-soro-tests) without downloading upstream projects.

## Examples

| Task | Source |
| --- | --- |
| Authorize both sides of a trade | [Atomic swap](examples/swap/swap.soro) |
| Match limit orders and settle maker balances | [PageBook order book](examples/pagebook/) |
| Add a pause policy to a token | [Fungible token](examples/token/token.soro) · [Pausable token](examples/harbor/harbor.soro) |
| [Compose contracts](https://tomerweller.com/sorolang/composition/) | [Allowlisted voting token](examples/composition/governance.soro) · [Capped token with minter roles](examples/composition/capped.soro) |
| Manage liquidity and lending | [Liquidity pool](examples/liquidity_pool/liquidity_pool.soro) · [Blend lending contracts](examples/blend/) |
| Implement account policies | [Weighted multisig](examples/openzeppelin/multisig_smart_account/weighted_threshold_policy.soro) · [Spending limits](examples/openzeppelin/multisig_smart_account/spending_limit_policy.soro) · [WebAuthn](examples/openzeppelin/multisig_smart_account/webauthn_verifier.soro) |
| Preserve balances across an upgrade | [Token migration](examples/openzeppelin/upgradeable/upgradeable_v2.soro) |
| Track voting power over time | [Voting checkpoints](packages/openzeppelin/votes.soro) · [Governor](examples/openzeppelin/governance/governor.soro) |

Browse [all examples](examples/) and [source packages](packages/). Use `use "stellar/token"` to call a token, `module token = "soro/fungible"()` to implement one, or `module token = "openzeppelin/fungible"()` for OpenZeppelin-compatible storage. The [design proposal](reports/Designing%20Soro%20for%20Stellar.md) also describes proposed syntax; use the reference and examples for what works today.

## Formal verification with Certora

Can an unauthorized caller change a tally? `soro audit` traces possible effects and flags security questions without proof tools. `soro verify` infers guarantees from the implementation and proves them directly on the unmodified compiled Soroban WASM with Certora Prover 8.22.0 (`-smt_useBV`). Save a [reviewed baseline](spec/verification.md) with `--lock`. Express additional requirements in an optional `spec` block. Ordinary builds need no proof tools.

The [Tallies baseline](examples/tallies/tallies.spec.lock) checks authorization, accounting, storage framing and rollback. The [OpenZeppelin pausable token baseline](examples/openzeppelin/fungible_pausable/fungible_pausable.spec.lock) checks non-return for nine pause policies, supported method postconditions and reachability. `total_supply() >= 0` has bounded one-step evidence, not an inductive proof. To run proofs locally, install Java 21, `z3`, `cvc5`, `rustfilt` and the [Certora Prover 8.22.0 JAR](https://github.com/Certora/CertoraProver/releases/tag/8.22.0), then set `SORO_CERTORA_JAR`:

```sh
export SORO_CERTORA_JAR="$PWD/target/certora-prover-8.22.0.jar"
soro emit-certora examples/tallies/tallies.soro --out target/tallies.certora.wasm
soro verify examples/tallies/tallies.soro
```

Follow the [first proof tutorial](https://tomerweller.com/sorolang/verification/) or the [verification specification](spec/verification.md) to check one contract.

## Limitations

- External imports use local source files under `packages/` or beside the importing file. Recoverable calls (`try call`) support void and selected scalar results. Read-only analysis is conservative.
- Validation of nested values at the contract boundary is partial. See the [correctness evidence](correctness/README.md) for what the tests cover.
- Certora Prover 8.22.0 verifies the unmodified compiled Soroban WASM under explicit domain bounds and host-model coverage (`i128` inputs/pre-state reads bounded to `[-2^48, 2^48]`; unmodeled host calls such as events, scoped `require_auth_for_args`, cross-contract calls and contract upgrades require separate host evidence; check the actual observation counts). See [host assumptions](https://tomerweller.com/sorolang/verification/host/) and [results for the published revision](https://tomerweller.com/sorolang/verification/status/).

## Working on Soro

The compiler is written in Rust. Run `cargo test --locked` from the repository root, then [choose local checks for your change](tests/README.md#choose-local-checks). To inspect a minimal example of direct WASM generation, run `cargo run --locked --example answer` and examine `answer.wasm`.

| Area | Where to work |
| --- | --- |
| Compiler and CLI | [Pipeline and Rust API](src/) · [Source packages](packages/) |
| Contracts | [Examples, native tests and companion proofs](examples/) |
| Compiler tests | [Rust integration suites and fixtures](tests/) · [Generated correctness checks](correctness/) |
| SDK comparisons | [Benchmarks and replay](conformance/) · [Stellar](conformance/stellar-tests.txt) and [OpenZeppelin](conformance/oz-tests.txt) inventories |
| Formal verification | [Certora rule compiler and runner](src/certora.rs) · [Semantics and proof scope](spec/) |
| Documentation | [Reference site and executable snippets](docs/) · [Design reports](reports/) · [Acceptance criteria](PLAN.md) |
