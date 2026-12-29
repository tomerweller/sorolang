# Reproducing Soro vs. Rust

## Refresh the comparison

From the repository root, with Python 3.11+, Git, Stellar CLI 30.0.1, wasm-tools 1.264.0, Rust 1.95.0 and its `wasm32v1-none` target:

```sh
python3 conformance/build.py
python3 conformance/report.py
python3 conformance/blend.py
run=$(python3 -c 'import uuid; print(uuid.uuid4().hex)')
python3 conformance/replay.py --run "$run"
python3 conformance/votes.py
python3 conformance/status.py --run "$run"
```

Run from a fresh checkout, stopping on any error. The scripts fetch missing
[pinned checkouts](pins.json) and cache artifacts under `target/reference/`.
To reuse local checkouts, set `STELLAR_SOURCE`, `OZ_SOURCE` and `BLEND_SOURCE`
to clean Git working trees at the exact pinned revisions. `blend.py` downloads
the published binaries and builds SDK 30 references from the pinned sources.
`status.py` uses the Blend checkout for source counts.
Use a fresh run ID for each comparison, including retries. If you run `replay.py`
without `--run`, it generates and prints an ID. Pass that ID to `status.py`.
Use separate checkouts for concurrent refreshes: the journals are isolated,
but the reference cache and generated reports are shared.

The Stellar, AMM, protocol and SDK replay builders record SHA-256 digests
of the reference WASMs in their cache stamps. A missing or changed module
invalidates its suite. This detects stale or interrupted local builds; it
does not authenticate an untrusted cache. Use a fresh checkout for independent
reproduction. Run `python3 -m unittest discover -s conformance` to check
cache invalidation.

Review and commit the generated files together:

- `report.py` updates [Stellar traces](RESULTS.md), [site data](benchmarks.json)
  and `docs/public/soroban-examples-LICENSE.txt`.
- `status.py` checks the matched contracts and calls, writes [combined results](status.json), [Blend invocation costs](blend-costs.jsonl) and [paired sizes](SIZES.md)
  and updates the [README headlines](../README.md#soro-vs-rust).

## Current measurements

Both WASM medians use exactly the same pairs. **Deployable** counts the
complete production file. **Core** counts the eight-byte WASM header and
every standard section (including types, imports, exports, code and data)
with its original section ID and encoded length. The [counter](../crates/soro-compiler/src/wasm_bytes.rs)
validates the module and measures original byte ranges without re-encoding.
It excludes every custom section (ID 0), counting the ID, length, name and
payload toward custom bytes. This includes `contractspecv0`, `contractenvmetav0`,
`contractmetav0`, `name` and `producers`. Core is not a deployable artifact.
Each pair must fit within the Rust byte count for **both** metrics, including
cases outside the medians. The reports check both ceilings across all measured
pairs before publication. A core overrun keeps the verified module hashes
available for the independent invocation checks. AMM and protocol inventories record both sizes
and digests for each invocation artifact and build profile.
Host comparisons always use complete modules.

The optimized Rust logging example checks the symbol but omits the diagnostic.
Soro retains the logging host call and message; the native test checks its payload.

In both JSON snapshots `modules` and `core` give the paired bytes for each
median, Soro first. `artifacts` includes all measured cases, even outside
the headlines: `full = core + custom`, with `contractspecv0` reported as a
subset of `custom`. `sha256` pairs an ordered list of Soro module hashes
with the Rust file hash. Replay measures production modules before test adaptations
and atomically publishes `target/replay/<run>/<suite>/sizes.jsonl` after each
suite passes. It reserves each selected suite directory before building and
refuses to reuse one. The first version 1 record identifies the run, suite,
upstream revision and SHA-256 of the test inventory. Subsequent records contain
a zero-based `sequence`, `case`, `full` and `sha256` (both pairs Soro first).
`status.py --run <run>` requires both `stellar` and `oz` journals and checks
their headers before rebuilding. CI uses the workflow run ID across matrix jobs.
The `wasm_sizes` helper returns one version 1 JSON object with a `modules`
array in argument order. Status rebuilds production modules, verifies the
hashes against replay and Blend execution, and checks the overlapping Stellar
records against the [scenario results](RESULTS.md). The latter also include
the metered entry-module subset separately.

See the [published comparison](https://tomerweller.com/sorolang/compare/)
for current measurements. For size, source and CPU, take the median of
`(Rust − Soro) / Rust` across pairs. [Rebuilds](#contract-build-times) use a separate sample and ratio.
These are upstream cases, not unique binaries: some workspaces reuse the
same contract. Deep authorization deploys one module at three addresses.
Soro-only examples have no matched pair. Sizes include embedded specs.
Size and source include the [Stellar auth port](../examples/soroban-examples/auth/auth.soro). The separate
[Tallies example](../examples/tallies/tallies.soro) adds `total` and retains
its own tests and proof lock. The OpenZeppelin
identity registry comparison uses the manager-only SDK interface. The separate
`IdentityRegistryExtended` example adds role management. Replay checks exported
function names before adding test helpers. Equal names alone do not prove
equivalent semantics. We retain calls to shared methods in the CPU comparison.
See [published interfaces](#published-interfaces) for the independent metadata checks.

Source counts cover the inventory's `.soro` file and the corresponding
crate's Rust `src` files, excluding separate tests, comments, blank lines
and imported libraries on both sides. Swap's private settlement implementation
in `packages/exchange/settle.soro` counts once alongside its entry file.
The comparison page displays both files. The timed and measured `atomic_swap`
entry is `examples/soroban-examples/atomic_swap/sdk_swap.soro`. OpenZeppelin contracts use
[source extensions](../packages/openzeppelin/) for shared implementations.

**CPU:** Each method invocation, including expected failures, counts once.
The median covers 3,859 native calls, 203 Blend calls and 20 Stellar
benchmark operations. Repeated spending-history calls have a large
influence on the median. The result applies to these inputs.

`report.py` and `status.py` run the Stellar and Blend tests with
`SORO_BENCHMARK_EVIDENCE` set to `stellar-benchmark.jsonl` and
`blend-benchmark.jsonl`, respectively. `status.py` also sets
`SORO_METER_EVIDENCE` to `native-costs.jsonl` for the native comparison.
Each test command gets a new directory under `target/benchmarks/` and prints
its journal path. CI uploads those exact files as `stellar-benchmark`,
`blend-benchmark` and `native-costs`. `status.py` collects native and Blend
journals even if a replay check or the Stellar snapshot fails. It reports
failures together and updates the tracked reports only after all checks pass.
The [shared writer](../tests/support/benchmark.rs)
lives with the tests so isolated mutation builds include it.
Each version 1 record identifies
the Cargo `test`, zero-based `sequence` and `kind`. `artifact` records contain
the module sizes and hashes. Stellar `measurement` records identify the operation,
entry size, costs and executable hash read from the invoked contract instance.
Each hash must match the corresponding Soro or Rust artifact.
Blend `trace` records sample the active
implementation and meter independently of the paired `call` records.
Require a successful test process, the expected tests and the complete ordered
journal. Console output supplies only the test statuses.

`report.py` compares all 16 counters for each measured Stellar operation.
The [raw vectors](benchmarks.json) are in `resources`, Soro first, in
`resourceFields` order. The summary combines memory and disk reads only
after checking each separately. Before computing the combined median,
`status.py` requires exactly the 20 expected Stellar operations in both
`operations` and `resources` and checks each CPU pair against its vectors.
Blend tests gate the same 16
[resource fields](../src/test_runner/resources.rs) per invocation,
including rejected calls and five deployments. `status.py` checks the
ordered records against the CPU and memory traces for the 203 calls
after deployment. For each scenario, [the checker](benchmark.py) also pins
the SHA-256 of the ordered `[method, input, outcome]` triples, including
deployment, encoded as a compact JSON array. The pins come from
[`3f957aeb`](https://github.com/tomerweller/sorolang/blob/3f957aeb/conformance/blend-costs.jsonl);
regenerating the report leaves them unchanged.
Run `python3 -m unittest discover -s conformance`
for negative controls.

The [native comparison](../crates/soro-conformance/src/lib.rs) runs the same test
steps against the two production binaries on separate hosts. It compares
method names, arguments, outcomes, ordered contract events, authenticated
invocation trees and contract data after each target call, including constructors.
Snapshots include child contracts, storage keys, durability, values and live-until
ledgers. They omit expired temporary entries and normalize the target's WASM
hash; upgrade destinations are checked separately. A failed call must leave
contract data and code TTLs unchanged on each host. Code snapshots compare
hashes and live-until ledgers, normalizing only the original program hash;
upload is setup before the constructor snapshot. Diagnostic logs are outside
the snapshot. Each deployment and method must pass all 16 resource checks.
Only methods enter the CPU median. Test-only profiles are excluded from
the paired run. Dependencies and mocks stay fixed except for the paired
roles described below. Optimized Rust omits debug logging, so the paired
run skips the log assertion. The token's test-only accessor
is absent from both production artifacts. The Arkworks fixture lifts
resource limits for both sides, as the Rust contract exceeds them.

The [site data](status.json) retains each entry point's highest Soro/Rust CPU
ratio. To see individual calls after replay and `votes.py`, run:

```sh
dir=$(mktemp -d target/native.XXXXXXXX) &&
SORO_METER_EVIDENCE="$dir/native-costs.jsonl" \
  cargo test --locked -p soro-conformance --lib paired_invocations -- --exact --ignored &&
  python3 conformance/paired.py native "$dir/native-costs.jsonl" --details
```

`SORO_METER_EVIDENCE` selects a fresh output file per test command. The
[paired meter](../crates/soro-conformance/src/evidence.rs) writes version 3 JSONL
in suite and scenario order, independent of worker scheduling. Each line
has a `version`, zero-based `sequence` and `kind`:

- `inventory` identifies the host version, reference profile,
  filters and ordered modules. It records the upstream revision, both
  module protocols and SHA-256 hashes, companion
  implementations, AMM and protocol sizes and any isolated linker probes.
- `call` identifies the case, scenario, ordinal, deployment flag, method
  and both active implementations. It includes both host observations,
  `costs.soro`, `costs.sdk`,
  any callback envelope, factory child or control invocation, and the
  disposition. The report counts `EXACT` and `APPROVED_DIFFERENCE`
  separately. Both retain their original ordinals.
- `summary` closes each profile after the Rust checks. A failed run may
  leave a partial journal. If a scenario panics, the writer still flushes
  completed scenarios in inventory order and the profile has no summary.
  Require both a successful test process and validation with the appropriate
  inventory checker.

Each `call` records four snapshots: `soro.before`, `soro.after`, `sdk.before`
and `sdk.after`, in that order. A snapshot is either an object containing
`storage` and `code` or a zero-based index into earlier snapshot objects in
the same scenario. Each `storage` item is either a `[key, value, TTL]` triple
with base64 XDR key and value, or a zero-based index into earlier triples.
`code` lists the code identities and TTLs. Only inline definitions advance
their respective indices. Both tables restart for each scenario and profile.
Linker probes and control observations are self-contained.

The reader resolves references before checking the observations. It compares
the two sides and verifies each failed call against its own pre-state. A
call's pre-state can differ from the preceding post-state, for example when
the test advances the ledger or seeds storage between calls.

Both hosts must also reproduce the reviewed workload. The reader checks
[SDK observation digests](paired-observations.txt) for each case and
separately for each `local::` scenario. These cover inputs, mocks, ledger
settings, assertions, results, authorization, ordered events and both
snapshots. For each invocation in order, hash the UTF-8 encoding of
`[case, scenario, ordinal, method, deployment, sdk]` with SHA-256, using
compact JSON with sorted object keys, expanded snapshot references and a
newline after every record. For modules with a linker probe, start with
`[case, "_", linker.sdk]`. Costs are checked separately per invocation.

The initial digests come from SDK runs at `a8069a20`. Those journals omitted
TTL limits, so we used the host 30.0.1 defaults `[4096, 16, 6312000]` and
the explicit `[500, 100, 15000]` in the Stellar `ttl` tests and PageBook's
`admin_caps_authorization_and_ttl` scenario. Six Soro fixtures changed
executable hashes: the atomic swap, multisig account and factory, Aquarius
pool, Governor voting token and Reflector Beam. Their new hashes are included
wherever the SDK uses those fixtures. The reader lists the expected and
observed digest for every changed group and profile. Review the expanded
observations against the earlier run and the test source before changing
a pin. Report generation leaves these digests untouched.

The [reader](paired.py) checks framing, types, inventories, ordinals,
implementations, individual costs and totals before reporting. It checks
the ordered scenario list against the contract and companion declarations
in the selected inventory. Each scenario must also match the
[ordered call inventory](paired-calls.txt), including repeated calls,
deployments after resets, and the position of the factory child. The native
comparison requires 674 deployments and 3,859 calls across 573 scenarios
and 415 method entry points. This includes deployment-only scenarios,
the separate Votes facade, modular account callbacks and both versions
in upgrade scenarios.
`status.py` checks the native hashes against the rebuilt replay artifacts.
The [artifact checker](paired_artifacts.py) uses [published hashes](status.json)
for standalone and supplemental Stellar and OpenZeppelin runs.
For every measured pair, Rust reads `contractenvmetav0` and requires protocol
30 on both sides. The ledger uses host 30.0.1. When the pinned Rust source
targets an older protocol, the builder also retains its original release in
`upstream.wasm` and compiles a second copy with SDK 30.0.0 in `reference.wasm`.
The journal records the original digest as `upstream` and the measured digest
as `sdk`. They coincide for contracts already built with SDK 30.

The paired runner replays the same scenarios on the original release and
the rebuild, including failures, upgrades, authorization, events, storage
and expiry. A behavioral mismatch fails the comparison. The checks
compare the complete published spec and raw exports against the original
release. They check the SDK 30 build's callable exports separately:
SDK 30 can remove storage-only types and add event declarations.
See [the comparison policy](PARITY.md) for scope and reviewed outcomes.

The original Votes digest lives in `votes.sha256`. Marker manifests pin the
original AMM and Governor modules by profile. Pulse and Beam use pinned
release hashes. The `*-sdk30.txt` manifests identify the rebuilds.
PageBook checks both supplied files.
Reading a journal requires Cargo. The reader runs the locked
[Rust helper](paired_evidence.rs) once on the distinct typed values from
the decoded observations. It uses the pinned host to convert XDR values,
check symbol syntax and map ordering, and recompute all four fee and rent fields,
including for probes, controls and failed calls.
Each side must report positive memory, at least the CPU charge for one
VM invocation and ledger reads for both instance and code. Restored
entries count as disk reads. Zero is valid for unused resources such as rent.
The reader also derives minimum event bytes, reads, writes and rent from
committed effects. An upgrade rewrites the instance even when the normalized
snapshots look identical. A method cannot shorten the instance or code
lifetime, and temporary entries must be live at the invocation ledger.
A deleted entry needs a write slot but no final bytes;
a TTL extension alone can incur rent without a write. These lower bounds
check consistency. Only a successful paired execution measures work that
leaves no visible change, including reads and rolled-back writes.

[Additional Soro hashes](paired-soro.txt) cover the AMM and protocol suites
and the Votes facade. The Soroswap router trade uses the production pair,
pinned in [its checker](check_soroswap.py).
Verify changes to these hashes against the production sources.
Upgrade scenarios must use the expected implementation
on each side of the upgrade, and every modular account trace must include
its callback and the surrounding probe costs.
The reader checks the first installation and subsequent code entries.
[Upgrade scenarios](paired_observations.py) specify the arguments,
authorization, ordered events and result for every operation, including
setup, role grants, rejected calls and reads after migration.
For Soroswap pair creation, the returned address must identify a new
instance with the pinned executable. Its expiry and both code expiries
must agree with the ledger snapshots and the independent release pins.
The Governor, Reflector and Aquarius scenarios that install a shared fixture
must name the corresponding module in the pinned inventory.

### Reading a paired invocation

`soro` and `sdk` each contain `inputs` with the target contract ID, ledger
number, timestamp, ledger protocol, `ttl_limits` (minimum persistent,
minimum temporary and maximum lifetimes in ledgers), CPU and memory limits,
argument vector, queued mocks, `auth_mode` and `auth_entries`. `enforcing`
carries the ordered list of supplied `SorobanAuthorizationEntry` values as base64 XDR, which
can be empty. `recording` allows mock authorization and `recording_root`
records only root authorization during source-account deployment. Both
recording modes have empty entry lists. Completing a top-level frame clears
entries and retains the mode. Source-account deployment restores the caller's
authorization manager afterward. A successful default deployment must
create a new WASM instance, return `void`, record the source account's
`CreateContractV2` with the supplied arguments and pay for its writes.
Custom-ID deployments install the empty instance before metering.

In enforcing mode, each authenticated signer and invocation must match a
distinct supplied entry in order. The host omits unused entries and
unconsumed children at every depth. A rejected invocation rolls back
verification. The successful modular account call must also add the
account's temporary nonce with the expiry specified by its credential.

Limits are `null` for the unlimited Arkworks and fuzzing
fixtures only. `exceeded` records CPU, memory, shadow CPU and shadow memory
before budget reset. `expected` holds the right-hand side of a direct test
assertion or the invocation requirement (`success`, `failure`, or `test`
for a try-call whose result the scenario handles). `outcome` and `success`
record the host result. Both hosts must satisfy the scenario assertions.

Binary values use base64 XDR. Arguments are a vector `ScVal`; each mock
is a vector of target, method, arguments and result. `auth` contains ordered
`[ScAddress, SorobanAuthorizedInvocation]` pairs and `events` contains
ordered vectors of emitter, topics and data. Each `before` and `after`
snapshot contains `[LedgerKey, ScVal, live-until]` storage entries and
`[SHA-256, live-until]` code entries. These are the logical snapshots used
by the differential test: the root code key is `null` (`deep_contract_auth`
uses the Soro role's hash), the root WASM hash in the instance and deployment
authorization is zeroed, and validated upgrade destinations use the Soro role.
Both actual upgrade arguments are
retained. On failure the reader requires `rollback`, unchanged snapshots,
no upgrade and no committed events. The modular account observation
describes the `protected` envelope. The reader checks its budget flags
against `probe`. Each host's callback must use strictly less CPU and memory
than its enclosing invocation and fit within every other counter. Shared
ledger accesses count once. The reader checks the probe target, deployed account,
delegated credentials and authenticated invocation for the success and
both rejections. The successful callback must pay for the delegate's
`ApprovedContexts` write. The enclosing invocation also pays for the nonce.

The [observation checker](paired_observations.py) independently constructs
the arguments, mock responses, ledger settings, authorizations, initial and
final states and outcomes for every call in the two
[approved scenarios](PARITY.md). Their `control` also retains a separate
observation and cost vector for the Soro root read or the Rust run with
400 million CPU. All 16 counters for each side and diagnostic must match
the reviewed measurements. Diagnostics do not count as paired calls. The
exhausted deposit's mock authorization leaves one temporary nonce. The
journal records it separately and checks it against the successful side
while requiring rollback of all contract data and code.

The call inventory uses the earlier approved version 1 journals from the
paired meter work at `b5934b17`. Each tab-separated row lists the case,
scenario and operations starting at ordinal zero. `@` means deployment of `__constructor`,
`+create_pair` requires child evidence, and `a,b*4` repeats `a b` four times.
For Governor, upgrades, modular account callbacks and the two budget decisions,
the reader first checks the full inventory row against `REQUIRED_TRACES`
in [paired.py](paired.py). Changing both the inventory and the journal
cannot remove a rejection, setup call or recovery read. Upgrade comparisons
require the second pair of implementations after the first upgrade.
The reader checks approved differences separately by case, scenario,
ordinal, method and SDK hash. The [decision checks](PARITY.md) enforce
the expected outcomes.

For Stellar cases with only native measurements, the test sources supply
the deployments (including three for `deep_contract_auth` and 100 resets
for `fuzzing`) and deployment-only cases. The optional PageBook sequences come
from [its tests](../examples/pagebook/pagebook.test.soro) and the
[24 generated histories](../examples/pagebook/compare.py).

To change coverage, review the affected tests and their fixture roles, then
edit the corresponding inventory rows from those sources or a separately
approved run. Include the reason and reference revision in the review.
Run `python3 -m unittest discover -s conformance -p test_paired.py` and the
affected comparisons. Never regenerate pins from the journal under test.

Before running OpenZeppelin comparisons, build the separate Votes
package reference with `python3 conformance/votes.py`. The package tests call
governance helpers that the production voting token does not expose. The
[test facade](votes.rs) forwards them to the pinned `stellar-governance`
crate, using the upstream workspace's locked dependencies and release profile.
Keep the token and package artifacts separate when interpreting results.
The helper digest in `votes.sha256` was built with Rust 1.95.0 and Stellar
CLI 30.0.1. Upgrade comparisons also load the pinned dependency WASM
for each version (including the protocol-26 token). They check the active
implementation and the actual destination on each host before pairing the
upgrade argument, matching authorization and code-expiry key. All other
bytes and live-until ledgers must compare exactly.

Each first upgrade also records a `control`: the SDK contract installing the
same Soro binary as its counterpart. This isolates the cost of the original
implementation. The entire observation must match Soro, including the
physical argument, and Soro must stay within both SDK cost vectors. Only
the pair that installs distinct binaries contributes to the median.

For `modular_account`, the `probe` field measures the entire call to the
shared `Probe.protected` fixture, including delegated authorization.
The `__check_auth` costs measure the selected account callback inside it.
Both costs are gated independently; they overlap and must not be added.
The host's detailed invocation tree must show exactly one direct callback
at the account address. The approving delegate's `contexts` getter is an
assertion helper, not an account operation.

CI retains these observations in `native-costs`, including partial output
on failure. To reproduce just the account and upgrade cases after Stellar replay:

```sh
dir=$(mktemp -d target/stellar.XXXXXXXX) &&
SORO_METER_CASE=modular_account \
  SORO_METER_EVIDENCE="$dir/modular-account.jsonl" \
  cargo test --locked -p soro-conformance --lib paired_invocations -- --exact --ignored &&
  python3 conformance/paired.py modular-account "$dir/modular-account.jsonl" --details &&
SORO_METER_CASE=upgradeable_contract/old_contract \
  SORO_METER_EVIDENCE="$dir/stellar-upgrade.jsonl" \
  cargo test --locked -p soro-conformance --lib paired_invocations -- --exact --ignored &&
  python3 conformance/paired.py stellar-upgrade "$dir/stellar-upgrade.jsonl" --details
```

The [account tests](../examples/soroban-examples/modular_account/modular_account.test.soro)
require three deployments and three callbacks: approval, rejection of an
empty delegate list and rejection of an unknown delegate. The
[upgrade test](../examples/soroban-examples/upgrade/old_contract.test.soro)
deploys v1, reads its version and upgrades to v2. Both hosts must then run
their own v2 for the version read, `new_v2_fn`, a rejected upgrade,
`handle_upgrade` and the successful retry. All 14 observations must be exact.

After preparing both inventories, run the production dependency comparisons
and SDK-compatible Swap tests together. The command requires both tests to
pass. The [graph inventory](graph-calls.txt) checks the full test name,
counts and ordered SDK invocations for 58 production scenarios and seven
Swap scenarios. It covers 534 top-level WASM calls, including deployed
children and 16 order checks, 84 native asset calls and 276 nested calls.
It detects omissions or reordering even when both executions agree.

Each digest covers one scenario from the SDK run at `a8069a20`. Hash the
following compact JSON arrays in order, each followed by a newline:

- `[ordinal, role, deployment, target, method, arguments, success, outcome]`
  for each top-level call;
- `[ordinal, nested_ordinal, role, depth, caller, target, method, arguments, rolled_back]`
  for each of its nested calls, in invocation order.

Ordinals start at zero. Contract IDs use StrKey, with `null` for an absent
caller. Arguments and outcomes are base64 XDR before executable hashes are
paired. Nested arguments use the host diagnostic event's data. The test
also compares nested return values and errors directly across executions.

```sh
python3 conformance/suites.py graphs
```

To filter by parent case, set `SORO_METER_CASE` and run `cargo test --locked
-p soro-conformance --lib paired_child_roles -- --ignored --nocapture` directly.
`ROLE` records the protocol and both
WASM hashes. `CHILD` covers top-level calls in the switched graph, including
the parent. `HOST` marks native asset calls. `NESTED` reports overlapping
subcalls in invocation order, with XDR digests of arguments and outcomes
after pairing verified upgrade hashes. Each meter frame must match the
call and its return or reported error. The caller's rollback flag is
separate: a parent can catch a child error or revert a successful call.
Native assets, mocks and rolled-back
constructors are checked separately from live WASM roles. Nested memory is
the increase in the host's invocation-wide peak: an earlier sibling can
mask allocations. The `sibling_peak_control` test demonstrates this; every
reported increase is still gated. Do not sum nested and enclosing costs.

Run the SDK-compatible Swap separately with the pinned Stellar references:

```sh
cargo test --locked -j2 -p soro-conformance --lib paired_sdk_sibling -- --ignored --nocapture --test-threads=1
```

This checks the imported Swap success and three price traps, then explicitly
binds `sdk_swap.soro` to the imported deployment path for both multiswap
workloads. `sdk_swap` identifies this implementation in the trace. Each
workload must execute two fills against the expected child on both hosts.
The ordinary graph, SDK replay and benchmark use the same `sdk_swap.soro`.
The [numbered Swap example](../examples/swap/README.md) has its own proof
lock. Its separate cost comparison uses the same pinned success workload
as `sdk_swap`. Its numbered errors differ from the SDK's price traps.

The split B/C contracts in `deep_contract_auth` have no independent upstream
artifacts. The shared probe and approving-account fixtures likewise provide
no independent implementation comparison.

For an additional local production test, set `SORO_METER_LOCAL` to the full
`local::` test label and `SORO_METER_CASE` to the exact inventory case on
the `paired_invocations` command. This runs the imported tests too.
`python3 conformance/suites.py supplemental` runs all eight allocation,
liquidity pool, multisig and privacy pool comparisons and prints the evidence directory.
The multisig test checks a missing rule and a full rule with 15 signers and
five policies. Both pinned SDK builds treat an omitted `valid_until` field
as no expiry. The test checks that reads and updates preserve this behavior
and that setting an expiry returns and stores the new value.
CI retains these journals in `deposits-costs`. To check the archived results,
run `python3 conformance/paired.py supplemental DIRECTORY`. This includes the
approved later deposit.

The paired meter compiles Soro for protocol 30, compares raw WASM
function signatures and full contract specs, probes
pinned matching SDK linker markers on isolated hosts for identical failure,
unchanged state and cost parity, then reports per-call costs even if metadata
differs. Default-target deployments run through the host's
`CreateContractV2` entry point (excluding WASM upload), metering real contract
creation and constructor execution for both pre-22 and post-22 modules.
Custom-ID deployments (`target` or `init_at`) measure constructor
execution via `call_constructor_for_stored_contract_unsafe`, so pre-protocol-22
custom-ID deployments remain fail-closed without a meter. The comparison fails on
protocol gaps, missing meters, shared implementations (including deployments),
metadata gaps or any higher cost.
See [parity decisions and evidence](PARITY.md) for the distinction between
exact matches and specifically approved outcomes.

Some SDK builds export a `_` function absent from the published spec.
The meter requires a pinned build, matching local no-op bodies and
isolated probes on both hosts. An unmatched export fails the comparison.

The host tracks recording and diagnostic work in a separate shadow budget.
If that budget runs out, the host can omit invocation identities or ledger
costs, and recording authorization can itself return `Budget/ExceededLimit`.
Paired runs reject these incomplete measurements before resetting counters,
even when a test expects the call to fail. An ordinary contract budget
rejection with complete observations remains eligible for comparison.

Each call records Soro and reference vectors: instructions, memory
bytes, disk reads, memory reads, writes, disk read bytes, write bytes, event
bytes, persistent rent ledger-bytes and bumps, temporary rent ledger-bytes
and bumps, estimated total fee, persistent rent, temporary rent and persistent
rent divided by twelve. Set `RUST_TEST_THREADS` to bound the comparison pool.

## Published interfaces

CI compiles each port for protocol 30. Against the pinned original release,
it requires one stable interface
version per module, compares exported
WASM function names, parameters and results, and checks them against the
published functions. It decodes **every** `contractspecv0` entry, ignoring
only top-level entry order. Documentation, argument names, types, errors,
case order and values, events, and nested fields all count. Missing, extra,
duplicate or malformed entries fail. Toolchain provenance (`contractmetav0`
compiler/SDK versions, producers, names and other unrelated custom sections)
is outside this comparison. Artifact digests identify references, not a
requirement for identical Soro and Rust binaries.

Run from the repository root after installing the comparison tools:

```sh
python3 conformance/replay.py stellar
python3 conformance/replay.py oz
python3 conformance/votes.py
python3 conformance/suites.py matched

python3 conformance/build.py
python3 conformance/blend.py
python3 correctness/generate.py
python3 conformance/suites.py differential
```

The matched gate covers 42 Stellar and 55 OpenZeppelin rows (including
four dependency-only rows each), plus the pinned Votes package facade.
It runs these three checks independently and requires all three to pass.
Each replay builds its SDK dependencies before adapting clients. If a build
or test fails, it still runs the remaining cases with available references.
Only a complete replay publishes its size journal. CI keeps the replay log
and can use a complete set of verified references for separate checks even
when an upstream test fails.
The Votes builder removes cached outputs first and publishes the upstream
and SDK 30 builds together after checking both digests.
The strict invocation jobs cover 10 Aquarius, 5 Soroswap, 5 Governor
(including the subcall fixture) and 2 Reflector contracts. Soroswap uses
three builds per contract: **120 cases, 130 reference WASMs** in all.
Shared mocks and private test-only wrappers without independent SDK binaries
are not pairs.
The differential gate also checks the 19 separately built Stellar benchmark
artifacts, 100 generated WASM batches and the primitives module, plus the
three Blend releases.

**Every `UNRESOLVED` difference fails CI.** Both metadata commands require
zero discrepancies. The historical
[Stellar](stellar-metadata.txt) and [Blend](blend-metadata.txt) diagnostic
snapshots record the complete differing entries, raw export signatures,
source paths, protocols and SDK SHA-256 digests at `fc7cdfb`. The tests
never read them. Independent CI steps keep snapshot, stock and verifier
checks running even when an interface comparison fails.

Blend uses the same strict linker probes as the pinned AMM and Governor
builds. The [three release digests](blend-release.txt) bind each case to
SDK 22.0.7. Both modules must export the same undeclared `_ () -> ()`
with the exact local no-op body. The probe deploys each on an isolated host
with identical typed arguments, including a shared uploaded pool hash for
the factory and a nonempty backstop drop list. Only the pool constructor
uses recording authorization. With enforcing authorization restored, `_`
must fail identically without effects or a higher cost in any dimension.
Missing or mismatched markers, unrecognized builds and spec differences fail.
The [SDK 30 rebuilds](blend-markers.txt) use a global for `_`. Only the
original releases have a callable linker probe.

The Stellar test also uses the split A/B/C modules and numbered Swap as
negative controls. It checks each split method against its SDK entry and
requires each partial module to fail the full comparison. Numbered Swap has
matching raw exports but must expose its extra numbered errors. These
controls never replace the full comparison for the inventory path.

## Contract build times

<!-- build-times -->
Median Rust/Soro rebuild time: **157×** across 5 Stellar examples.
Measured [Soro `547042f`](https://github.com/tomerweller/sorolang/tree/547042fcf7ac283fb9197f63600aac5a25d798b5) on Linux (AMD Ryzen 9 9950X 16-Core Processor), Rust 1.95.0, Stellar CLI 30.0.1 and Soroban SDK 30.0.0.

| Contract | Renamed export | Soro (ms) | Rust SDK (ms) | Rust / Soro |
| --- | --- | ---: | ---: | ---: |
| increment | `increment` | 0.913 | 153.185 | 168× |
| atomic_swap | `swap` | 1.083 | 170.099 | 157× |
| token | `mint` | 2.630 | 278.379 | 106× |
| liquidity_pool | `deposit` | 4.165 | 257.983 | 62× |
| timelock | `claim` | 1.436 | 228.714 | 159× |
<!-- /build-times -->

Each row compares the median wall time of **12 identical export renames per
language**, alternating which CLI runs first. The headline takes the median of
the unrounded row ratios. [Raw pairs](build_times.json) are `[Soro, Rust]` in
nanoseconds, with baseline WASM hashes and tool versions.

We timed `soro build main.soro` and `stellar contract build --locked -q`
from process launch through exit, including writing deployable WASM.
Soro emits WASM directly. Stellar invokes Cargo in release mode and runs its
default optimizer. Both tools are installed and warmed up, with Cargo offline.
Edits, installation, compiling the Soro CLI and output checks are outside
the timer. This measures the edit-to-WASM workflow on one workstation,
not compiler internals, clean builds, unchanged inputs or execution speed.

Before timing, both outputs must match the exact binaries from the
[differential scenarios](RESULTS.md) byte for byte. Both must export the
same functions, parameter names, input types and output types.
After every edit, `wasm-tools` validates each binary
and the script checks that exactly the requested export was renamed.
The scenarios test selected behavior; the edited binaries are not replayed.

CI also checks the measured binaries' SHA-256 hashes. To refresh on an idle
machine, first run `build.py` and `report.py` as above. If `report.py` stops
with “Stale Stellar build-time snapshot”, it has already produced the new
baseline binaries. Commit the compiler, examples and benchmark scripts before
timing. `build_times.py` builds the locked release CLI and checks the source
revision again before saving results.

```sh
python3 conformance/build_times.py &&
python3 conformance/report.py
```

Continue with `blend.py`, `replay.py` and `status.py` as above.
Commit `build_times.json` with the updated tables. CI recomputes the summary
from the recorded samples rather than timing shared runners. Machine, software
versions, cache state and edit choice affect the result.

## Soroswap and Aquarius

Use the [comparison toolchain](#refresh-the-comparison), including `wasm-tools` for validation. Build the pinned Rust contracts, then
run the comparisons from the repository root:

```sh
python3 conformance/amm.py
cargo test --locked --test correctness amm:: -- --ignored
cargo test --locked -p soro-conformance --lib amm_invocations -- --ignored --nocapture
```

The [inventory](amm-tests.txt) lists the case, Soro example and Rust artifact.
The builder caches release WASMs by source revision, tool versions, inventory and build script.
It supplies legacy import filenames, caps lints for old SDK macros and makes
the Aquarius upgrade `DataKey` private to avoid a duplicate spec export.

For Aquarius, the builder verifies the clean upstream checkout and the
SHA-256 of its `Cargo.lock` on both fresh builds and cache hits. The
[Aquarius inventory](aquarius-markers.txt) pins each of the ten release
WASMs separately to the upstream revision and `soroban-sdk` 22.0.6.
The builder prints the SDK checksum and each artifact digest. Investigate
any mismatch against a clean build before updating a pin. These pins
identify the reference binaries; they do not exempt any raw exports from
comparison.

The [Soroswap inventory](soroswap-markers.txt) records three complete sets
of reference binaries at one upstream revision. The pair and factory can
have different function orders when Cargo derives crate identities from
different checkout paths. That changes individual host costs. The builder
uses Rust 1.95.0, locked release dependencies and a [rustc wrapper](soroswap_rustc.py)
to fix `-C metadata` for the pair, factory and local factory interface.
The SDK 22.0.3 library also embeds a registry path in a panic location.
The builder maps Cargo home to the original `/home/weller/.cargo` prefix
at compile time for this crate only. The fixed identities reproduce the SHA-256 values of the original cache
(`legacy`) and two independent builds (`first` and `second`). No WASM is
rewritten. The builder verifies each lockfile, SDK version and all fifteen
digests, including on cache hits. Each directory holds the three original
builds (`upstream.wasm`, `upstream-first.wasm`, `upstream-second.wasm`)
and the [SDK 30 builds](soroswap-sdk30.txt) used for costs
(`reference.wasm`, `first.wasm`, `second.wasm`).

Run all three Soroswap inventories with the same checks as CI:

```sh
dir=$(mktemp -d target/soroswap.XXXXXXXX) &&
SORO_METER_CASE=soroswap_ SORO_METER_EVIDENCE="$dir/soroswap.jsonl" \
  cargo test --locked --release -p soro-conformance --lib amm_invocations -- --exact --ignored &&
SORO_TRADE_EVIDENCE="$dir/soroswap-trades.jsonl" \
  cargo test --locked --release --test correctness amm::soroswap_round_trip -- --exact --ignored &&
python3 conformance/check_soroswap.py "$dir"
```

Each run compares the full contract specs, raw function signatures,
deployments and methods on protocol 30. It also probes the
undeclared `_` linker export on isolated hosts. Only the pinned library
(SDK 22.0.3) and four other Soroswap builds (SDK 20.2.0) qualify for this
check. Each operation must meet each inventory's resource limits. The
router round trip also uses all three sets of dependency binaries.
Its separate version 1 JSONL records each profile, side, physical pair
hash and child count in order after the host checks pass.

The `soroswap-costs` CI artifact records the source and upstream revisions,
each deployed implementation hash, the raw child identities and expiries,
and all 16 resource fields for every operation in each inventory. The
[frozen limits](soroswap-limits.json) are the field-by-field [SDK 30 minima](soroswap-sdk30.md) at
`2adfed2e30cdc37a9d783509be3f89c84b7a1186` with source-account deployments
and protocol-30 pair fixture SHA-256
`6654dfb4f4079d3e15c0542e83fe0dc67cf5cf76d3509042d204d22dc87e30a3`.
The [CI verifier](check_soroswap.py) checks the limits file's SHA-256
before reading any ceilings. The three inventories must agree on the full
host observations for every deployment, method and linker probe.
The baseline uses host 30.0.1 and source-account
deployments. Each field must meet both its live and frozen minimum. In particular,
`create_pair` extends the same fixture on both hosts. Increasing the
fixture's charged size would raise both live rent measurements together.
The factory test checks the returned instance and physical code entry;
the router test checks both pair addresses against each inventory's own
uploaded code before comparing normalized ledgers.

The first test command compares function names, arguments and successful
return types. It requires both specs to define every named type reachable
from these signatures, including nested records and union payloads. It
also checks Aquarius permissions and trades through both
routers on separate deployments, comparing results, authorization, contract
events and ledger entries including instance and code expiry. For known
dependency binaries, the trade tests pair executable hashes and stored
deployment hashes by contract, excluding the code bytes and derived cost inputs.
The trade and permission tests measure setup through the final reads,
including deployments, initialization, minting and child hash setters.
A cost regression fails the test after all inventories run and the Soroswap
child journal is written. See [SDK integration evidence](#sdk-integration-evidence).
The Aquarius multi-pool trade uses the stock transaction limits. Recording the two-pool authorization
tree needs a larger diagnostic budget on both hosts (800 million CPU units
and 128 MiB). Exhausting that separate budget fails the test.
The `amm_invocations` command runs adjacent tests against the reference
profile. Deployed fixtures in these cases use the same Soro code on both
hosts. Set `SORO_METER_CASE=aquarius_pool` to run one contract. To record
and check the full Aquarius journal as CI does:

```sh
dir=$(mktemp -d target/aquarius.XXXXXXXX) &&
SORO_METER_CASE=aquarius_ SORO_METER_EVIDENCE="$dir/aquarius.jsonl" \
  cargo test --locked --release -p soro-conformance --lib amm_invocations -- --exact --ignored &&
python3 conformance/paired.py aquarius "$dir/aquarius.jsonl"
```

The comparison checks all ten pinned binaries, compares raw function
signatures and complete specs, and meters each deployment and method
against its own reference. It probes `_` on isolated deployments, requiring
the same `WasmVm/UnexpectedSize` failure without effects. The calculator's
`test_out_of_fuel` checks that the compiled SDK exhausts its budget at normal
limits while Soro returns the SDK's own answer, under a
[specific decision](PARITY.md#1-the-liquidity-calculator-finishes-within-its-budget).
Both sides then read the pool registry again.

These are selected ports of upstream scenarios. Every paired call must match
the Rust contract-data snapshot, including expiry. The integration trades
use different dependency binaries and compare observable behavior separately.

## SDK integration evidence

The [correctness report](../correctness/report.py) runs each scenario on
three isolated SDK hosts: Soro, the SDK 30 rebuild and the published Rust
release. CI uploads `integration-observations` even after a comparison fails.
Each of the 741 JSONL records covers one operation on all three builds:

| Scenario | Operations |
| --- | ---: |
| Soroswap trades | 54 × 3 profiles |
| Aquarius trades | 47 |
| Aquarius permissions | 324 across eight contracts |
| Blend factory, pool, pool caps, backstop and rewards | 208 |

To reproduce just these checks after `amm.py` and `blend.py`:

```sh
(
  dir=$(mktemp -d target/integration.XXXXXXXX) || exit 1
  status=0
  SORO_INTEGRATION_EVIDENCE="$dir/integration.jsonl" \
    cargo test --locked --release --test correctness -- --ignored amm:: blend:: || status=1
  python3 conformance/integration.py "$dir/integration.jsonl" || status=1
  exit "$status"
)
```

Each scenario records its completed calls even if a later deployment or
invocation stops one host. An unavailable observation is `null` and the
comparison fails. The raw journal `integration.jsonl` contains the host's
observations and errors. The [reader](integration.py) writes the final
`EXACT` or `MISMATCH` for each expected call to `integration.report.json`,
linked by journal sequence number. Missing records have a `null` sequence.
CI uploads both files. The report also lists scenario and journal errors
that fail the run even when the recorded calls match. If the host cannot
finish verifying the cost vectors, the report lists the unresolved error
and fails all comparisons.

The reader checks each test's sequence independently because libtest can
interleave tests. It verifies the physical instance
hashes, module protocols, revisions, host and mainnet limits, then compares
each of the 16 counters with the [SDK 30 performance reference](PARITY.md#decision-of-27-december-2026-sdk-30-performance-references).
The original releases supply an additional ceiling on calls they dispatch.
The host skips constructor dispatch for Soroswap's protocol-20 modules.
On each of the five deployments per profile Soro uses more CPU and pays
a higher fee than that older release. The reader reports those counters
separately. All five deployments must meet every SDK 30 ceiling.

The [fixture](integration.json) comes from independently instrumenting the
Rust scenarios at `91738993`. It records each module, method, success flag
and expected result or error as base64 XDR. The SHA-256 inputs are:

- `histories`: ledger (u32), timestamp (u64), target XDR, byte length (u32)
  and method, physical argument vector XDR, success byte and result or
  error XDR, in order. Soro uses the `reference` history unless setup passes
  a different pinned implementation hash. Integers are big-endian.
- `observations`: one compact JSON array per operation and profile.
  Its six elements are the Soro, SDK 30 and original invocation arrays,
  the shared effects array, and the SDK 30 and original cost vectors.
  Each invocation contains ledger, timestamp, target, method, physical
  arguments, success flag and result or error. The effects array contains
  the ledgers before and after, authorization frames, ordered events with
  failed-call flags and the rollback flag. Ledger entries retain the XDR
  key, entry and expiry. A zero hash identifies the measured executable.
  Trade dependencies use their Soro hashes. The trade comparisons exclude
  host diagnostics.

Both Rust runs must reproduce their pinned costs. All three executions
must match the pinned effects, including when both references agree.

## Reflector and Soroban Governor

The [source inventory](pins.json) pins Reflector 7.1.0 and Soroban
Governor 1.1.1. The [inventory](protocol-tests.txt) includes Pulse, Beam,
Governor, bonding, SEP-41 and clawback Votes, and a nested-call fixture.
Use the same tools as above:

```sh
python3 conformance/protocols.py
cargo test --locked --test correctness -- --ignored --exact reflector_interfaces governor_interfaces
cargo test --locked -p soro-conformance --lib protocol_invocations -- --ignored --nocapture
python3 conformance/protocol_replay.py
```

The paired runner compares each public invocation in the adjacent scenarios
against Rust WASM, including returned values or failures, events, authorization
trees, upgrades, child storage, durability and expiry. Dependencies are held
fixed. The first counter in each vector gives the CPU count. These
reference builds are separate from the optimized Stellar benchmark series.

The original Governor releases use `soroban-sdk` 20.5.0, which exports a linker
function named `_` without listing it in `contractspecv0`. Its empty
`() -> ()` body is not a Soroban method. The [marker inventory](sdk20-markers.txt)
records the upstream revision, SDK version and exact WASM SHA-256 for each
profile. Rust embeds registry paths in panic locations. The builder maps
the Cargo home to `/home/runner/.cargo` at compile time to reproduce the
original CI artifacts. `python3 conformance/protocols.py governor` checks those pins on
both fresh and cached artifacts. A digest mismatch requires investigating
the build before changing any pin. An inventory entry alone does not
establish export, behavior or cost parity.

To reproduce the Governor check against
[`a2ac6de81055be5bd13e31f922c9546309bfdb8a`](https://github.com/script3/soroban-governor/tree/a2ac6de81055be5bd13e31f922c9546309bfdb8a):

```sh
python3 conformance/protocols.py governor &&
dir=$(mktemp -d target/governor.XXXXXXXX) &&
SORO_METER_CASE=governor_ SORO_METER_EVIDENCE="$dir/governor.jsonl" \
  cargo test --locked -p soro-conformance --lib protocol_invocations -- --exact --ignored &&
python3 conformance/paired.py governor "$dir/governor.jsonl" &&
python3 conformance/protocol_replay.py governor
```

The [call inventory](paired.py) checks seven deployments and 63 method
calls, including rejected operations, a nested treasury transfer and a WASM
upgrade. Five isolated `_` probes must fail with `WasmVm(UnexpectedSize)`
without changing state. CI retains the journal as `governor-costs`.
Each row includes two vectors (Soro, then SDK): instructions, memory
bytes, disk reads, memory reads, writes, disk bytes read, bytes written,
event bytes, persistent ledger-bytes and bumps, temporary ledger-bytes and
bumps, total fee, persistent rent, temporary rent and persistent rent divided
by 12. Each component must be no higher than its SDK counterpart.

| Suite | Paired calls | Higher CPU in Soro | Median CPU change vs Rust |
| --- | ---: | ---: | ---: |
| Reflector | 288 | 0 | −27.1% |
| Governor and Votes, including subcall | 63 | 0 | −26.2% |

The Reflector comparison uses the optimized Pulse and Beam
WASMs at `b006d297ac1a11dbf97de5f74b9e45dac1acb14a`:

```sh
dir=$(mktemp -d target/reflector.XXXXXXXX) &&
SORO_METER_CASE=reflector SORO_METER_EVIDENCE="$dir/reflector-costs.jsonl" \
  cargo test --locked --release -p soro-conformance --lib protocol_invocations -- --exact --ignored &&
python3 conformance/paired.py reflector "$dir/reflector-costs.jsonl"
```

The `reflector-costs` CI artifact includes 53 constructors and
288 method calls. Each row compares Soro and Rust in this order: CPU,
memory, disk reads, memory reads, writes, disk bytes, write bytes, event
bytes, persistent ledger bytes and bumps, temporary ledger bytes and bumps,
fee, persistent rent, temporary rent and rent floor. A higher value in any
field fails the check. The 256-asset scenarios exercise full and sparse
updates, a 255-period gap, rejection of a 257th asset, subscription renewals
and pruning. Under the default limits (100,000,000 CPU instructions and
40 MiB of memory), requesting the last feed 1,024 times must return
`Budget(ExceededLimit)` on both implementations. A subsequent read checks the surviving
subscription. The chunk-boundary tests start with fresh hosts at 7, 8, 9,
31, 32, 33, 63, 64, 65, 73, 127, 128, 129 and 255 assets. Pulse runs the
entire sequence twice: first with full masks, then with sparse masks that
select the first and last bits in each byte.

The SDK replay is a separate check. It runs all 98 Pulse and Beam tests
and 84 Governor workspace integration tests against Soro WASM, including
the three WASM lifecycle tests. The replay uses SDK 30 and host 30.0.1
with separate test dependency locks. The original release builds retain
their upstream locks. SDK 30 resets the meter per invocation. The Governor
adapter checks all 16 tests with explicit budgets (64 jumps) and the other
69 jump sites without changing budgets. It collects events after each
invocation so intervening getters preserve the order expected by the tests.
The workspaces also run
35 oracle and 52 governance helper tests in Rust. Adjacent Soro fixtures
exercise private logic such as mask boundaries, fixed-point division,
checkpoint pruning, voting thresholds and emissions. Fixture exports are
excluded from paired CPU measurements.

`protocol_replay.py` compiles each suite's Soro contracts in a fresh
directory and checks their WASM hashes against [the paired inputs](paired-soro.txt)
before adapting the SDK workspace. It runs every Cargo test binary and
compares passing names, including expected panics, by target source path
against the [Reflector](reflector-replay.txt) and [Governor](governor-replay.txt)
inventories. Missing, extra, duplicate, ignored or filtered tests fail the
replay. When changing a pin, review each inventory against the original
upstream test definitions, including expanded `test_case` names in Reflector.
Keep the revision and per-target counts alongside those names.

## Native Soro tests

Run `soro test examples/soroban-examples/ttl/ttl.soro` to execute the tests in
[`ttl.test.soro`](../examples/soroban-examples/ttl/ttl.test.soro). Each case starts with a fresh
Soroban host. Tests and fixtures are excluded from production WASM.

See the [test reference](../docs/src/content/docs/test-reference.md) for
companion discovery, authorization, ordered events, dependencies and fixtures.
Prefix Soro-only regressions in imported suites with `local::`. These run
alongside imported cases but are excluded from upstream name comparisons
and paired SDK measurements.

`cargo test --locked --test upstream` compares the names that actually ran
with the two SDK replay inventories below and the [Stellar library inventory](stellar-library-tests.txt).
The library tests exercise the Privacy Pools Poseidon reduction, sibling paths,
storage round trips, Groth16 proofs and packed encodings through test fixtures.
They run separately from the upstream SDK contract replay. The initial contract ports use recorded calls, inputs,
results and events from upstream SDK tests running the Soro WASMs, supplemented
by explicit checks such as authorization trees and ledger restoration. Matching
names does not establish assertion-by-assertion equivalence. Keep running the
original Rust assertions independently, especially for panic diagnostics,
SDK-only checks and newly generated property-test inputs.

## Replaying upstream tests

Run `python3 conformance/replay.py` with the same tools, or pass `stellar` or
`oz` for just one suite. Pass `--rebuild-reference` to force rebuilding cached
upstream reference WASMs (`build.py` and `correctness/generate.py` accept `--force`). `STELLAR_SOURCE` and `OZ_SOURCE` can point to local
clean Git checkouts at the pinned revisions. The runner extracts clean archives,
builds each optimized Rust reference, checks the Soro size ceiling, then runs
the original Rust clients and tests with Soro WASM registrations and imports.
The [package adapters](adapters/) and the replay driver work in a disposable
tree with fresh copies of the Soro sources. Existing WASMs beside examples
are neither used nor overwritten.
`deep_contract_auth` compares one module per side and registers each three times.
For TTL restoration, a real WASM adds one code entry to the native test's
write count. The runner checks that expectation against both WASMs and
requires the same three passing tests on each.
The pinned `other_custom_types` crate omits `mod test;`; the runner includes
its orphaned `src/test.rs` so Cargo actually runs the upstream test.

The [Stellar](stellar-tests.txt) and [OpenZeppelin](oz-tests.txt) inventories
map upstream `cdylib` crates to Soro paths relative to `examples/`.
The [Stellar ports](../examples/soroban-examples/) group 42 crate rows in
35 directories. Dependency rows run through another crate's
tests. The replay checks test names, including ignored tests, and fails on
inventory drift. Use `--update` to regenerate after adding ports and review
the diff. The Ed25519 verifier and three multisig policies replay tests from
`packages/accounts` through WASM clients. Policy tests retain the original
mock frame and allow mocked authorization in the nested WASM call. Four
weighted-policy tests call the test-only `calculate_weight` export. The
overflow test fails earlier, in the public `install` method. The spending-history entry size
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
The [registry](#confidential-verifier) has a separate row and runs with
the real verifier, including in the token integration graph.
The RWA token example has no test module. Its row runs all 84 tests from
`packages/tokens/src/rwa/test.rs`. The issuer test uses the production WASM.
The package tests use a separate build without constructor events, with the
library's muxed-transfer behavior, cap configuration and internal accessors.
`tests/identity.rs` exercises the production token with the Soro identity
and compliance contracts, including partial locks and key revocation.
The WebAuthn row combines the example's verifier tests with the accounts
package's validator tests. Eight package scenarios use only `verify`,
`canonicalize_key` or `batch_canonicalize_key` and run on the production
pair. Thirteen others call private flag, type or challenge validators.

After replay, run `python3 conformance/oz_fixtures.py` to list the SDK
source, setup, Soro profile and method surface for each of these package
scenarios. The report distinguishes helper calls from calls to published
methods under different initial conditions. An empty multisig account,
direct storage writes, package-specific authorization, and an RWA host
without its production constructor are not equivalent to deploying the
published contracts. Signed probe callbacks and direct `__check_auth`
calls are listed separately. Storage seeds, explicit cross-contract calls
and ordered mock expectations identify additional setup needed for replay.
Only rows marked `production` in this report run without a fixture in the
paired inventory.

Other package-level tests, standalone fuzz targets and doctests are outside
these inventories. Passing the replay does not establish ABI or behavioral
equivalence for untested inputs.

The compiler checks imported host functions against protocol 30.

Privacy Pools uses the Soro BLS12-381 verifier in the replay. Its Poseidon
matrices come from `soroban-poseidon` 28.0.0 (Apache-2.0). After fetching the
locked Privacy Pools dependencies, run `python3 stdlib/poseidon.py` to regenerate
the four Poseidon and Poseidon2 XDR tables from the checksummed crate archive.

The build verifies the [pinned Stellar sources](pins.json) and builds the listed
modules with the CLI optimizer and upstream lockfiles. The differential tests
invoke **WASM on both sides**. Normal `cargo test --locked` runs the Soro side
without downloading reference contracts.

### Confidential verifier

The [registry example](../examples/openzeppelin/confidential/verifier.soro)
uses the OpenZeppelin revision in [pins.json](pins.json). Its published
reference changes only the UltraHonk lock entry to 0.1.1. The performance
reference builds that verifier with SDK 30.0.0. All other examples keep
the original lock for their published ABI. [The selector](oz_upgrade.py) authenticates both archived
trees, the patch, crate checksums and both optimized WASMs. No fallback to
the 0.1.0 control is permitted. Run from the repository root:

```sh
python3 conformance/replay.py oz &&
python3 conformance/oz_selector_checks.py &&
python3 conformance/oz_gate.py &&
python3 conformance/votes.py &&
dir=$(mktemp -d target/oz.XXXXXXXX) &&
SORO_METER_CASE=examples/ SORO_METER_EVIDENCE="$dir/oz-paired.jsonl" RUST_TEST_THREADS=1 \
  cargo test --locked -j2 -p soro-conformance --lib paired_invocations -- --exact --ignored --nocapture --test-threads=1 &&
python3 conformance/paired.py oz "$dir/oz-paired.jsonl"
```

Replay runs five example tests and ten package tests on the native SDK,
the canonical WASM, the SDK 30 rebuild and Soro. The package adapter keeps the outer contract
as the authorized manager. The serial differential gate measures 1,021
root calls and 107 children, covering all 18 exports, deployment, role
capacity, expiry, recovery, proof controls and two fixed token graphs.
It compares 16 counters per operation and checks physical ledger entries,
authorization trees and ordered events. The [decisions](PARITY.md) require
1,123 exact observations and five separately reported differences: four
stock results and one child memory counter. The gate also mutates the
observations to ensure these decisions cannot cover unrelated changes.

Each registry gate run writes a fresh directory under `target/oz-runs`. `costs.jsonl`
lists canonical, SDK 30 and Soro vectors in [meter order](../src/test_runner/resources.rs).
Each row identifies the root call or child frame and reports its SDK 30
disposition separately. A behavioral or cost mismatch fails the gate.
The [SDK 30 review](verifier-sdk30.md) records the exact child memory
difference and the four stock outcomes. Each `sdk30.jsonl` has a separate
seal; the stock and token-auditor journals also have independent digest pins.
Each suite's `seal.json` records the journal SHA-256, root and child counts,
module hashes and successful ABI comparisons. The reader checks the seal
against the pinned inventory and `calls.jsonl` before comparing observations.
`historical.json` retains the separate comparison against the original
lock. Run `oz_gate.py --historical` to also fail on historical differences.
See [fixture derivation](oz-fixtures/README.md) for the real circuit inputs.

CI retains `oz-registry-journals` for one day. After downloading the artifact
with `gh run download RUN_ID -n oz-registry-journals`, extract it in an empty
directory with `tar --zstd -xf oz-registry-journals.tar.zst`. The archive
preserves the run and suite directories, including each journal and its seal.
The separate `oz-registry-costs` artifact contains the summaries and seals.
If a suite fails, the gate still runs the remaining suites and CI retains
each suite's log in `oz-registry-logs`. A partial journal or cost report
can help diagnose the failure. Only a complete run can pass.

### Supplemental governor token histories

After the OpenZeppelin replay, CI runs all 12 supplemental histories and
uploads their journals as `oz-checkpoints`, including partial results on
failure. Run the same checks locally with:

```sh
python3 conformance/oz_checkpoints.py
```

Pass `minted`, `sparse` or `boundaries` to run a single group. Each run
prints its own directory under `target/benchmarks/checkpoints-*`, with a
journal per history. A failure in one history leaves the others running.
`minted` creates 1,025 checkpoints by minting on distinct ledgers. It
queries both sides of the history, gaps and exact matches. `sparse`
constructs the live storage footprint of a 32-step search at the test
host's last ledger compatible with its maximum TTL. It seeds only the
accessed keys, not billions of mints or an archive restoration. Both
check account and supply histories, same-ledger replacement, expiration
ledgers and rejection of current-ledger queries.

`minted` measures 1,051 local operations, including 1,026 mints. Of the
52 exploratory operations on constructed histories, `sparse` retains the
10-operation update and lookup scenario. `boundaries` reproduces the
other 42 operations: independent account and supply queries at 1,025,
4,095, 518,400, 6,311,999 and 4,288,655,295 checkpoints. Each invocation
of the paired runner selects one `local::` test in a disposable copy of
the production suite. The script verifies the exact ordered operation
inventory for that label, including deployment. These diagnostics do
not enter the benchmark summaries.

## What the vectors compare

- Hello, increment, auth, custom types, events, errors, TTL and cross-contract addition: returned values or errors, the final invocation's event and authorization traces, and final state by storage class (XDR, not runtime object handles). TTL also checks remaining lifetimes. Error number 1 occurs on increment six. Cross-contract addition uses the corresponding language's own callee.
- Atomic swap and multiswap: final token balances and authorized invocation trees. Multiswap includes an unfunded bid followed by a fill. Nested authorization recording is enabled only for the matching scenario. Soro aborts on an undecodable successful receipt rather than retrying.
- Timelock: rejection before the boundary, success at equality, no second claim. Pool: minted shares, swap, withdrawal amounts, reserves and final balances. Token: standard client operations, balances, remaining allowance and final XDR storage. `reference_token.soro` mirrors the upstream ledger layout; `token.soro` separately exercises supply accounting.
- Deployer: call the child initialized to 42. Upgrade: replace the code, migrate and invoke v2. Custom account: verify a signed spend and reject aggregate spend over a per-token limit. Test keys are deterministic fixtures.

Metering reports model estimates, not fees or wall-clock results. Deployment and account cases are functional only. The multi-contract module size column counts the entry module, not dependencies. Source counts include both halves of paired caller/callee, deployer/child and upgrade cases. Check the vectors in [tests/conformance.rs](../tests/conformance.rs) for exact inputs. The corpus does not certify all inputs, authorization policies, event schemas, storage migrations or production compatibility.
