# <img src="docs/public/soro.svg" alt="" width="36" height="36"> Soro

Soro is a small, statically typed language for writing smart contracts on Stellar. It compiles directly to Soroban WebAssembly (WASM). The language has built-in syntax for ledger storage, authorization, events, and cross-contract calls.

[Language reference](https://tomerweller.com/sorolang/) · [Quickstart](#quickstart) · [Soro vs. Rust](#soro-vs-rust) · [Testing](#testing-contracts) · [Examples](#examples) · [Formal verification](#formal-verification-with-certora)

> **Experimental:** Soro targets Soroban protocol 30 by default. It has not been audited for production use.

## Quickstart

Install [stable Rust and Cargo](https://www.rust-lang.org/tools/install). The CLI includes a local Soroban host, so you can build and test contracts without a separate WASM toolchain or a Stellar account.

```sh
git clone https://github.com/tomerweller/sorolang.git
cd sorolang
cargo build --release --locked
export PATH="$PWD/target/release:$PATH"

soro new demo
soro test demo/main.soro
soro build demo/main.soro
```

The test should pass and the build should create `demo/main.wasm`. Open `demo/main.soro` to see the counter and its test:

```soro
contract Counter {
    instance count: u32 key 'COUNTER'

    pub fn increment() -> u32 {
        let next = (read count ?? 0) + 1
        write count = next
        extend instance to 100 threshold 50
        return next
    }
}

test "increments persist" {
    assert increment() == 1
    assert increment() == 2
}
```

`read count ?? 0` reads the stored count or starts at zero if the entry is absent. Each call saves the new count and asks the host to extend the contract’s lifetime. Calls in one test share state; each test starts with a fresh host.

[Deploy the counter](https://tomerweller.com/sorolang/start/#deploy-to-testnet) · [Add per-address storage and authorization](https://tomerweller.com/sorolang/tallies/) · [Markdown for coding agents](https://tomerweller.com/sorolang/llms.txt)

## CLI

Run `soro --help` for commands, `soro --help builtins` for signatures and `soro --help testing` for test helpers. File commands default to `main.soro`. See the [CLI reference](https://tomerweller.com/sorolang/cli/).

## Testing contracts

From the repository root, pass the contract to `soro test`. Soro discovers its [companion tests](examples/tallies/tallies.test.soro) automatically.

```sh
soro test examples/tallies/tallies.soro
soro verify examples/tallies/tallies.soro --quick
```

The [Tallies guide](https://tomerweller.com/sorolang/tallies/) shows how to check the exact authorization request with `authorizes` and use `assume` to test independent balances. The second command adds boundary calls and static review without a prover. Open `target/verification/Tallies/report.html` to [review the results](https://tomerweller.com/sorolang/testing/#read-the-report-and-retain-failures).

## Examples

| Task | Source |
| --- | --- |
| Authorize both sides of a trade | [Stellar atomic swap](examples/soroban-examples/atomic_swap/sdk_swap.soro) · [Swap with numbered errors](examples/swap/) |
| Match limit orders and settle maker balances | [PageBook order book](examples/pagebook/) |
| Add a pause policy to a token | [Fungible token](examples/token/token.soro) · [Pausable token](examples/harbor/harbor.soro) |
| [Compose contracts](https://tomerweller.com/sorolang/composition/) | [Allowlisted voting token](examples/composition/governance.soro) · [Capped token with minter roles](examples/composition/capped.soro) |
| Manage liquidity and lending | [Liquidity pool](examples/soroban-examples/liquidity_pool/liquidity_pool.soro) · [Blend lending contracts](examples/blend/) |
| Implement account policies | [Weighted multisig](examples/openzeppelin/multisig_smart_account/weighted_threshold_policy.soro) · [Spending limits](examples/openzeppelin/multisig_smart_account/spending_limit_policy.soro) · [WebAuthn](examples/openzeppelin/multisig_smart_account/webauthn_verifier.soro) |
| Preserve balances across an upgrade | [Token migration](examples/openzeppelin/upgradeable/upgradeable_v2.soro) |
| Track voting power over time | [Voting checkpoints](packages/openzeppelin/votes.soro) · [Governor](examples/openzeppelin/governance/governor.soro) |

Browse [all examples](examples/) and [source packages](packages/). Use `use "stellar/token"` to call a token, `module token = "soro/fungible"()` to implement one, or `module token = "openzeppelin/fungible"()` for OpenZeppelin-compatible storage. The [design proposal](reports/Designing%20Soro%20for%20Stellar.md) also describes proposed syntax; use the reference and examples for what works today.

## Soro vs. Rust

<!-- benchmarks -->
| Faster rebuilds | Smaller deployable WASM | Smaller core WASM | Fewer CPU instructions | Fewer source lines |
| ---: | ---: | ---: | ---: | ---: |
| **114×** | **27.3%** | **45.8%** | **27.6%** | **64.3%** |

Medians vs. the Soroban Rust SDK: [warm CLI rebuilds after an export rename](conformance/README.md#contract-build-times) on 5 Stellar examples, WASM and source sizes for 100 cases with matching export names, and modeled CPU for 3,875 paired calls.
Core counts the header and all standard sections, excluding custom sections. Only the complete WASM is for deployment. Soro has a larger core in [0 of 100 cases](conformance/SIZES.md).
[Explore Soro vs. Rust](https://tomerweller.com/sorolang/compare/) · [Reproduce the measurements](conformance/README.md)
<!-- /benchmarks -->

Size, source and CPU measurements cover Stellar, OpenZeppelin and Blend. Source counts exclude imported libraries on both sides. CPU measures modeled work on the same Soroban host, not fees or elapsed time.

For CLI performance, see the [build-time measurements and reproduction steps](conformance/README.md#contract-build-times).

## Formal verification with Certora

Omit `--quick` to add randomized histories, Certora proofs and baseline comparison. The [Tallies baseline](examples/tallies/tallies.spec.lock) checks principal authorization and storage updates on success. It records invocation-specific authorization, denial and rollback separately as runtime requirements. Check observation counts in the report.

[Run your first proof](https://tomerweller.com/sorolang/verification/) · [Verification specification](spec/verification.md)

## Limitations

- External imports use local source files under `packages/` or beside the importing file. Recoverable calls (`try call`) support void and selected scalar results. Read-only analysis is conservative.
- Validation of nested values at the contract boundary is partial. See the [correctness evidence](correctness/README.md) for what the tests cover.
- Certora Prover 8.22.0-soro.1 checks compiled instructions in a verification bundle under explicit domain bounds and host-model coverage (`i128` inputs/pre-state reads bounded to `[-2^48, 2^48]`; unmodeled host calls such as events, scoped `require_auth_for_args`, cross-contract calls and contract upgrades require separate host evidence; check the actual observation counts). See [host assumptions](https://tomerweller.com/sorolang/verification/host/) and [results for the published revision](https://tomerweller.com/sorolang/verification/status/).

## Working on Soro

The compiler is written in Rust. Run `cargo test --locked` from the repository root, then [choose local checks for your change](tests/README.md#choose-local-checks). To inspect a minimal example of direct WASM generation, run `cargo run --locked --example answer` and examine `answer.wasm`.

| Area | Where to work |
| --- | --- |
| Compiler and CLI | [Pipeline and Rust API](src/) · [Source packages](packages/) |
| Contracts | [Examples, native tests and companion proofs](examples/) · [Stellar Soroban ports](examples/soroban-examples/) |
| Compiler tests | [Rust integration suites and fixtures](tests/) · [Generated correctness checks](correctness/) |
| SDK comparisons | [Benchmarks and replay](conformance/) · [Stellar](conformance/stellar-tests.txt) and [OpenZeppelin](conformance/oz-tests.txt) inventories |
| Formal verification | [Certora rule compiler and runner](crates/soro-compiler/src/certora/mod.rs) · [Semantics and proof scope](spec/) |
| Documentation | [Reference site and executable snippets](docs/) · [Design reports](reports/) · [Acceptance criteria](PLAN.md) |

## License

Soro is licensed under the [MIT License](LICENSE). Third-party code and contract ports retain their own licenses. See the accompanying license files and source headers, including the [Blend port’s AGPL-3.0 license](examples/blend/LICENSE).
