# <img src="docs/public/soro.svg" alt="" width="36" height="36"> Soro

Soro is a small, statically typed language for writing smart contracts on Stellar. It compiles directly to Soroban WebAssembly (WASM). The language has built-in syntax for ledger storage, authorization, events, and cross-contract calls.

[Language reference](https://tomerweller.com/sorolang/) · [Quickstart](#quickstart) · [Soro vs. Rust](#soro-vs-rust) · [Testing](#testing-contracts) · [Examples](#examples) · [Formal verification](#formal-verification-with-lean)

> **Experimental:** Soro targets Soroban protocol 30 by default. It has not been audited for production use.

## Soro vs. Rust

<!-- benchmarks -->
| Smaller WASM | Fewer CPU instructions | Fewer source lines |
| ---: | ---: | ---: |
| **57.7%** | **11.0%** | **62.3%** |

Median reductions against Soroban Rust across 99 matched contracts and 3548 metered calls.
[Explore Soro vs. Rust](https://tomerweller.com/sorolang/compare/) · [Reproduce the measurements](conformance/README.md)
<!-- /benchmarks -->

Size, source and CPU measurements cover Stellar, OpenZeppelin and Blend. Source counts exclude imported libraries on both sides. CPU measures modeled work on the same Soroban host, not fees or elapsed time.

**Build time:** After a source edit, median time to produce WASM was **0.41–0.70 ms** with Soro and **162–290 ms** with the Rust SDK across five contracts on one Linux workstation. [See per-contract timings and reproduce the benchmark](conformance/README.md#contract-build-times).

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
        let next = (count ?? 0) + 1
        count = next
        extend instance(threshold: 50, to: 100)
        return next
    }
}

test "increments persist" {
    assert increment() == 1
    assert increment() == 2
}
```

`count ?? 0` reads the stored count or starts at zero if the entry is absent. Each call saves the new count and asks the host to extend the contract’s lifetime. Calls in one test share state; each test starts with a fresh host.

Try the [per-user counter](examples/tallies.soro), which requires each user to authorize changes to their own total, or follow the [testnet deployment guide](https://tomerweller.com/sorolang/start/).

You can also inspect a [counter deployment on testnet](https://stellar.expert/explorer/testnet/tx/5b294069b3ee22682767acccbc056bcf8257819bce154369d7c66c3484f7fa4a) and the two calls that returned [1](https://stellar.expert/explorer/testnet/tx/d752424dfe08b572ac9f1b75299c83f8624564a9f491ba79dc5723c0a58fb025) and [2](https://stellar.expert/explorer/testnet/tx/13ea2fad60769e8c095f6b9597ec29817b80034c66f9bb244aaf332d1d7dd7f4).

## CLI

Run these commands from the directory containing `main.soro`, or pass a `.soro` file explicitly.

| Command | What it does |
| --- | --- |
| `soro check` | Compile without writing a WASM file. |
| `soro test` | Run the contract’s test blocks locally. |
| `soro build` | Write a sibling `.wasm` file, or choose a path with `--out FILE.wasm`. |
| `soro modules` | List short names, source files and qualified package imports. |
| `soro fmt` | Reindent in place after verifying that the compiled bytes are identical. |
| `soro analyze` | List effects such as storage writes, authorization checks, and external calls. |
| `soro emit-lean` | Print a standalone Lean model. Use `soro emit-lean FILE --shared` to import a common host. |
| `soro lean-host` | Print the shared `SoroHost` module. Takes no file argument. |
| `soro lean-assumptions` | List model assumptions and dependencies, including calls to external contracts. |

## Testing contracts

`soro test examples/tallies.soro` runs the [tests beside the contract](examples/tallies.test.soro). Pass the contract path, not the `.test.soro` file. [Native Soro tests](docs/src/content/docs/testing.md) can deploy multiple contracts, install signed authorizations, advance the ledger, inspect storage, and check events.

Run `cargo test --locked --test upstream` to execute the [imported cases](conformance/README.md#native-soro-tests) without downloading upstream projects.

## Examples

| Task | Source |
| --- | --- |
| Authorize both sides of a trade | [Atomic swap](examples/swap.soro) |
| Add a pause policy to a token | [Fungible token](examples/token.soro) · [Pausable token](examples/harbor.soro) |
| Manage liquidity and lending | [Liquidity pool](examples/liquidity_pool.soro) · [Blend lending contracts](examples/blend/) |
| Implement account policies | [Weighted multisig](examples/openzeppelin/weighted_threshold_policy.soro) · [Spending limits](examples/openzeppelin/spending_limit_policy.soro) · [WebAuthn](examples/openzeppelin/webauthn_verifier.soro) |
| Preserve balances across an upgrade | [Token migration](examples/openzeppelin/upgradeable_v2.soro) |
| Track voting power over time | [Voting checkpoints](packages/openzeppelin/oz_votes.soro) · [Governor](examples/openzeppelin/governor.soro) |

Browse [all examples](examples/) and [bundled packages](packages/). Use `use stellar/token { Token }` to call a token, `module token = soro/token/Fungible()` to implement one, or `module token = openzeppelin/token/Fungible()` for OpenZeppelin-compatible storage. The [design proposal](reports/Designing%20Soro%20for%20Stellar.md) also describes proposed syntax; use the reference and examples for what works today.

## Formal verification with Lean

Can an unauthorized caller change a tally? Soro generates an executable model from the checked contract. Write properties in a separate Lean 4 file, without adding annotations to the contract. Lean is optional for ordinary builds.

Keep `NAME.spec.lean` beside `NAME.soro` and `NAME.test.soro`. The [Tallies proof](examples/tallies.spec.lean) checks authorization and rollback. The [OpenZeppelin token proof](examples/openzeppelin/fungible_pausable.spec.lean) checks that all balances sum to total supply. To discover and check the proofs, use Lean 4.36.0 and Python 3 from the repository root after the quickstart:

```sh
soro lean-assumptions examples/tallies.soro
python3 lean/check.py
```

Follow the [first proof tutorial](https://tomerweller.com/sorolang/verification/) or the [repository guide](spec/) to check one contract. For a larger example, see the [pausable token specification](spec/verification.md#openzeppelin-fungible-token). For cross-contract proofs, [choose the model for each address](spec/verification.md#interpreting-soroban). A token interface alone gives no guarantee about balances.

## Limitations

- Only bundled modules can be imported. Recoverable calls (`try call`) support void and selected scalar results. Read-only analysis is conservative.
- Validation of nested values at the contract boundary is partial. See the [correctness evidence](correctness/README.md) for what the tests cover.
- Lean proofs establish properties of the typed contract model under explicit assumptions. They do not certify the emitted WASM or the live Soroban host. See [verification evidence](spec/lean-manifest.md).

## Working on Soro

The compiler is written in Rust. Run `cargo test --locked` from the repository root to test it. To inspect a minimal example of direct WASM generation, run `cargo run --locked --example answer` and examine `answer.wasm`.

| Area | Where to work |
| --- | --- |
| Compiler and CLI | [Pipeline and Rust API](src/) · [Bundled packages](packages/) |
| Contracts | [Examples, native tests and companion proofs](examples/) |
| Compiler tests | [Rust integration suites and fixtures](tests/) · [Generated correctness checks](correctness/) |
| SDK comparisons | [Benchmarks and replay](conformance/) · [Stellar](conformance/stellar-tests.txt) and [OpenZeppelin](conformance/oz-tests.txt) inventories |
| Formal verification | [Lean host and proof runner](lean/) · [Semantics and proof scope](spec/) |
| Documentation | [Reference site and executable snippets](docs/) · [Design reports](reports/) · [Acceptance criteria](PLAN.md) |
