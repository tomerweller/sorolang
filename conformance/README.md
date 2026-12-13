# Reproducing the Stellar comparison

From the repository root, with Python 3.11+, Git, Stellar CLI 30.0.1, wasm-tools 1.264.0, Rust 1.95.0 and its `wasm32v1-none` target:

```sh
python conformance/build.py
python conformance/report.py
```

## Replaying upstream tests

Run `python3 conformance/replay.py` with the same tools, or pass `stellar` or
`oz` for just one suite. `STELLAR_SOURCE` and `OZ_SOURCE` can point to local
Git clones containing the pinned revisions. The runner extracts clean archives,
builds each optimized Rust reference, checks the Soro size ceiling, then runs
the original Rust clients and tests with Soro WASM registrations and imports.
`deep_contract_auth` compares the sum of three modules with one SDK artifact.
For TTL restoration, a real WASM adds one code entry to the native test's
write count. The runner checks that expectation against both WASMs.
The pinned `other_custom_types` crate omits `mod test;`; the runner includes
its orphaned `src/test.rs` so Cargo actually runs the upstream test.

The [Stellar](stellar-tests.txt) and [OpenZeppelin](oz-tests.txt) inventories
cover example `cdylib` crates. Dependency rows run through another crate's
tests. The replay checks test names, including ignored tests, and fails on
inventory drift. Use `--update` to regenerate after adding ports and review
the diff. The Ed25519 verifier and three multisig policies replay tests from
`packages/accounts` through WASM clients. Policy tests retain the original
mock frame and allow mocked authorization in the nested WASM call. Five
weighted-policy tests use a test-only export of `calculate_weight`; the
size comparison uses the production ABI. The spending-history entry size
test writes directly to storage, as upstream does. The fungible votes row
also includes the governance package's votes tests, run against a separate
deployment of `OzVotes` so internal methods stay private on the tokens.
The two governor suites live in their token crates. They register Soro
WASMs for both governors and tokens, plus the controller for delayed execution.
The multisig factory deploys the Soro account. Signed-entry tests seed its
storage with the SDK, while the two private storage suites use a test build
without the trait's self-authorization wrapper. The confidential factory
deploys both the Soro allowlist and the Soro compliant token. Its token row
combines 22 example tests with 91 package tests. The package hosts start
without compliance configuration and expose internal setters and hooks.
They retain the upstream mock proof verifiers; these cases test token logic,
including address hashing, commitment arithmetic and replay protection.
The RWA token example has no test module. Its row runs all 84 tests from
`packages/tokens/src/rwa/test.rs`. The issuer test uses the production WASM.
The package tests use a separate build without constructor events, with the
library's muxed-transfer behavior, cap configuration and internal accessors.
`tests/identity.rs` exercises the production token with the Soro identity
and compliance contracts, including partial locks and key revocation.
The WebAuthn row combines the example's verifier tests with the accounts
package's validator tests. The latter export the private flag, type and
challenge checks from a disposable build.
Other package-level
tests, standalone fuzz targets and doctests are outside these inventories.
Passing the replay does not establish ABI or
behavioral equivalence for untested inputs.

The default compiler target is protocol 30. Use `soro build FILE.soro --protocol 28`
for the older SDK hosts used by OpenZeppelin v0.8.0, Privacy Pools and Groth16. The compiler
checks imported host functions against the selected protocol.

Privacy Pools uses the Soro BLS12-381 verifier in the replay. Its Poseidon
matrices come from `soroban-poseidon` 28.0.0 (Apache-2.0). After fetching the
locked Privacy Pools dependencies, run `python3 stdlib/poseidon.py` to regenerate
the two XDR tables from the checksummed crate archive.

The build checks out [stellar/soroban-examples at 53536cf](https://github.com/stellar/soroban-examples/tree/53536cff84f45f2a436f00afd3a9e7eb208cc783) under ignored `target/reference`, verifies its tracked files and builds 19 release modules with the CLI optimizer and upstream lockfiles. Both scripts also accept the same existing clean checkout path as an argument. Host 30.0.1, SDK 30.0.0 and XDR 30.0.0 are locked. The differential tests invoke **WASM on both sides**. Normal `cargo test --locked` runs the Soro side without downloads of reference contracts.

## What the vectors compare

- Hello, increment, auth, custom types, events, errors, TTL and cross-contract addition: returned values or errors, the final invocation's event and authorization traces, and final state by storage class (XDR, not runtime object handles). TTL also checks remaining lifetimes. Error number 1 occurs on increment six. Cross-contract addition uses the corresponding language's own callee.
- Atomic swap and multiswap: final token balances and authorized invocation trees. Multiswap includes an unfunded bid followed by a fill. Nested authorization recording is enabled only for the matching scenario. Soro aborts on an undecodable successful receipt rather than retrying.
- Timelock: rejection before the boundary, success at equality, no second claim. Pool: minted shares, swap, withdrawal amounts, reserves and final balances. Token: standard client operations, balances, remaining allowance and final XDR storage. `reference_token.soro` mirrors the upstream ledger layout; `token.soro` separately exercises supply accounting.
- Deployer: call the child initialized to 42. Upgrade: replace the code, migrate and invoke v2. Custom account: verify a signed spend and reject aggregate spend over a per-token limit. Test keys are deterministic fixtures.

Metering reports model estimates, not fees or wall-clock results. Deployment and account cases are functional only. The multi-contract module size column counts the entry module, not dependencies. Source counts include both halves of paired caller/callee, deployer/child and upgrade cases. Check the vectors in [tests/conformance.rs](../tests/conformance.rs) for exact inputs. The corpus does not certify all inputs, authorization policies, event schemas, storage migrations or production compatibility.
