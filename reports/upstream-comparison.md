# Upstream and Soroban toolchain comparison

This report compares every finding in the security audit against the exact pinned upstream revisions and the pinned Soroban SDK/toolchain sources. No production code was changed.

## Sources compared

| Project | Pinned revision |
| --- | --- |
| OpenZeppelin `stellar-contracts` | `ddc327eb92d63709436da3a8455f641c2d5476c5` |
| Aquarius (`aquarius-cantina-fv`) | `bd6edf6a5015f392d5d43d65b78b32af5f7583d8` |
| Soroswap (`core`) | `2adfed2e30cdc37a9d783509be3f89c84b7a1186` |
| Reflector (`reflector-contract`) | `b006d297ac1a11dbf97de5f74b9e45dac1acb14a` |
| Script3 `soroban-governor` | `a2ac6de81055be5bd13e31f922c9546309bfdb8a` |
| Blend v2 (`blend-contracts-v2`) | `c19abee5b9be4f49e0cda9057e87d343e5dcc095` |
| Soroban toolchain | `soroban-sdk-30.0.0`, `soroban-sdk-macros-30.0.0`, `soroban-env-host-30.0.1`, `soroban-env-common-30.0.1` |

Local test-only modifications in the Reflector and Governor checkouts were ignored; production sources were compared at `HEAD`.

## Summary

- **16 of 19 contract/library findings exist unchanged in pinned upstream sources.** This includes both upstream bugs/design gaps and behavior that upstream explicitly documents as intentional or demonstrates as a non-production example.
- **3 contract/library findings are mixed:** the issue exists in the upstream example/library too, but Soro has an additional port omission or packaging difference (`L-04`, `L-05`, `L-06`).
- **6 findings are Soro-specific:** `M-06`, `M-07`, `M-08`, `L-01`, `L-02`, `L-03`.
- **No finding was found to be already fixed in the pinned upstream revisions.**
- **No analogous bug was found in `soroban-sdk` / `stellar-xdr` itself.** The tooling findings are in Soro code. For `M-07`, Soro bypasses the host's bounded XDR decoder. For `M-08`, Soro's fixed-shape validation is weaker than the SDK's generated recursive `TryFromVal`. For `L-03`, recording auth is an intended SDK test feature, mislabeled only in Soro's verification reporting.

## Contract and library findings

| ID | Classification | Pinned upstream evidence and conclusion |
| --- | --- | --- |
| C-01 | Exists upstream — intentional demo | `oz-stellar/examples/fungible-capped/src/contract.rs` has the same unauthenticated `mint` and states that authorization is not taken into consideration. Soro copied the demo. |
| H-01 | Exists upstream — same behavior | `oz-stellar/examples/merkle-voting/src/contract.rs` uses the same `VoteData(index, account, voting_power)` leaf and unauthenticated `vote` that does not commit to the direction. |
| H-02 | Exists upstream — same bug | `oz-stellar/examples/fungible-governor-timelock/governor/src/governor.rs` accepts caller `eta` and passes an `eta`-derived delay to the timelock. `oz-stellar/packages/governance/src/timelock/storage.rs` stores the ready ledger with `saturating_add(delay)`, saturating at `u32::MAX` just like Soro. |
| H-03 | Exists upstream — documented intentional | `oz-stellar/packages/fee-abstraction/src/storage.rs` documents that a disabled allowlist (no fee tokens added) allows all tokens. Tests `allowlist_disabled_by_default` and `allowlist_disabled_allows_all_tokens` enforce it. |
| M-01 | Exists upstream — same one-shot init pattern | Aquarius `init_admin`/`initialize`, Soroswap factory/router/pair/token `initialize`, Script3 Governor `initialize`, and Reflector `price_oracle.rs::config` are public one-shot initializers without caller authentication. Reflector also authorizes caller-supplied `config.admin` before setting it, allowing self-selection before initialization. `subcall.soro` is a Soro example using the same pattern. Upstream OpenZeppelin examples now use `__constructor`. |
| M-02 | Exists upstream — same public initializers | Aquarius `liquidity_pool` and `liquidity_pool_stableswap` expose unauthenticated `initialize_rewards_config` and `initialize_boost_config` trait methods. `initialize_all` calls them; the separate `initialize` path does not configure rewards. |
| M-03 | Exists upstream — documented by design | `oz-stellar/packages/tokens/src/rwa/identity_verification/storage.rs` explicitly documents that no topics means nothing is required and an empty issuer list skips the topic by design (intentionally different from T-REX). |
| M-04 | Exists upstream — same checks; exemptions documented | `oz-stellar/packages/tokens/src/rwa/storage.rs` checks pause only on mint and standard transfer paths. `forced_transfer` and `recover_balance` explicitly document bypassing paused/frozen checks. `burn`/`batch_burn` also omit pause checks and intentionally bypass/unfreeze frozen tokens. |
| M-05 | Exists upstream — same direct-burn gap | Aquarius `token/src/contract.rs` exposes public `burn` and `burn_from` that spend balances without pool reward checkpoints. `token_share/src/lib.rs` keeps a separate `TotalShares` counter updated only by the pool. Direct burns desynchronize accounting upstream too. |
| L-04 | Upstream example parity; Soro omitted helpers | `oz-stellar/examples/rwa/claim-issuer/src/contract.rs` also exposes only `allow_key`, `remove_key`, and `is_claim_valid`, with no public revocation/nonce mutators. Upstream `claim_issuer/storage.rs` does provide `set_claim_revoked` and `invalidate_claim_signatures`; Soro retained the reads but omitted those helper setters. |
| L-05 | Mostly upstream design; countries exposure is Soro-specific | Upstream `transfer_allow` and `country_allow` hooks intentionally have no caller auth (checks only, with read-time TTL extension), matching Soro. Upstream mutator helpers rely on wrappers for auth; Soro wrappers authenticate and hide module mutators. Soro-specific risk is deploying/exporting `countries.soro` directly, where public mutators lack auth. |
| L-06 | Upstream example parity; package composability nuance | `oz-stellar/examples/fungible-blocklist` uses `Compose<(BlockList,)>`, does not implement/export `FungibleTotalSupply`, and mints/burns through untracked base behavior. No `total_supply` is exposed. Soro's example matches. Soro's reusable `fungible_blocklist` hardcodes untracked burns, which is a Soro-specific limitation if composed with supply-tracking expectations. |
| L-07 | Exists upstream — same optimistic pattern | Soroswap `contracts/pair/src/lib.rs` `deposit`, `withdraw`, and `skim` have no caller binding and act on pair-held excess balances/LP tokens. The router performs transfer+call atomically. Soro matches. |
| L-08 | Exists upstream — same minimum-check behavior | Soroswap `contracts/router/src/lib.rs::add_liquidity_amounts` checks `amount_b_optimal >= min_b` only in the `amount_b_optimal <= amount_b_desired` branch and checks `amount_a_optimal >= min_a` only in the other branch; the first-deposit path skips min checks. Soro `optimal()` has the same branch behavior. |
| L-09 | Exists upstream — same zero-duration behavior | OpenZeppelin `time_transfers_limits/storage.rs` validates only `limit_value >= 0`, not `limit_duration > 0`. With duration 0, `deadline` becomes `now` and `deadline <= now` restarts every transfer. |
| L-10 | Exists upstream — same unauthenticated example | `oz-stellar/examples/upgradeable/lazy-v1` and `lazy-v2` expose the same unauthenticated `set_score`. |
| L-11 | Exists upstream — same unauthenticated example | `oz-stellar/examples/pausable/src/contract.rs` has the same unauthenticated `emergency_reset` guarded only by `when_paused`. |
| L-12 | Exists upstream — same subtraction | Blend `backstop/src/emissions/manager.rs::require_distribute_run_recently` computes `e.ledger().timestamp() - 60 * 60`. The pinned release profile sets `overflow-checks = true`, so timestamps below 3600 trap upstream too. |
| L-13 | Exists upstream — documented intentional protocol | `oz-stellar/packages/confidential/src/storage.rs::register` prefetches `_k_aud = auditor.get_key(auditor_id)` only to validate existence; Register public inputs are `Y`, `PVK`, `addr_f`, `acct_f` without the auditor key. `oz-stellar/packages/confidential/docs/protocol/operations/register.md` states the owner chooses `auditor_id` freely, the proof does not constrain it, and deployments must gate it in `Hooks::on_register` if required. |

## Soro tooling, compiler, and verification findings

| ID | Classification | Conclusion |
| --- | --- | --- |
| M-06 | Soro-specific tooling | Test dependency loading in `src/test_runner.rs` and `src/test_runner/eval.rs` joins untrusted test-supplied paths onto `self.root` without containment. No equivalent untrusted file-loading API exists in the pinned Soroban SDK/toolchain. |
| M-07 | Soro-specific test helper | `src/test_runner/eval.rs` decodes fixture bytes with `Limits::none()`. Production `soroban-env-host-30.0.1` decoding uses `DEFAULT_XDR_RW_LIMITS` (depth 500, 32 MiB length cap). SDK uses `Limits::none()` only for trusted serialization/test code such as `testutils/sign.rs`. |
| M-08 | Soro-specific compiler gap vs SDK | `soroban-sdk-macros-30.0.0` generates `TryFromVal` for `contracttype` structs that unpacks and recursively calls `try_into_val` for every field. Soro uses shallow outer-tag validation for records/enums in explicit `unpack`, storage reads, and cross-contract results. Lazy vector/map element conversion also exists in the SDK, but fixed-shape recursive validation is weaker in Soro. |
| L-01 | Soro-specific tooling | Verification report directory creation and plain filesystem writes are Soro code. Soro already has `src/output.rs::publish` with atomic publication and symlink rejection. |
| L-02 | Soro-specific verification scope | Certora's bounded i128 model and per-claim status are Soro-specific. No upstream Soroban SDK equivalent. |
| L-03 | Soro-specific reporting; SDK recording auth intended | Recording auth is standard `soroban-sdk` testutils behavior (`Env::mock_all_auths` / `switch_to_recording_auth`) documented for inspecting requested authorizations, not credential validation. Soro's generated host observations use it; label them accordingly and add signed/negative scenarios for credential-rejection claims. |

## Resolution

The Soro-specific findings were fixed with regression tests:

- `M-06`: test dependency paths are confined to the project root, reject absolute paths, symlinks and special files, and cap file size.
- `M-07`: test-helper XDR decoding uses bounded depth and length limits consistent with the host.
- `M-08`: fixed-shape validation is recursive for explicit `unpack`, storage reads, `as` casts and cross-contract results, while vector/map boundaries stay lazy. Explicit `unpack` reuses the recursive record validator with stack-preloaded fields so nested validation cannot overwrite sibling scratch fields. The lazy migration port was adjusted to decode its v1 record explicitly, matching the upstream `ScoreV1` migration pattern and preserving the upstream storage key/value layout. Because this changes compiler output for contracts with fixed-shape records, matched sizes, costs, pins and the single approved OZ SAC memory observation were refreshed and revalidated; the approved difference count and scope are unchanged.
- `L-01`: verification reports use atomic publication, reject symlinked report paths and directories, and use safe lock-file handling.
- `L-02`: bounded `i128` Certora claims are reported as partial unless `--bounded-i128` is passed explicitly; existing locked-contract checks opt in explicitly.
- `L-03`: verification JSON and HTML clearly label host observations as recording-auth authorization requests rather than credential-rejection evidence.

Findings that exist in the pinned upstream projects remain at upstream parity and are documented in the audit dashboard and this report rather than changed in Soro. The mixed findings (`L-04`, `L-05`, `L-06`) likewise retain upstream parity; their Soro-side differences are recorded above for follow-up decisions.

## Recommended handling before disclosure

1. **Do not present upstream-intentional behavior as a Soro-only vulnerability.** For `H-03`, `M-03`, `L-05` hook auth, `L-13`, and the documented privileged-transfer exemptions in `M-04`, state clearly that Soro matches upstream intentional behavior.
2. **Report upstream-affecting bugs upstream where possible** (`H-01`, `H-02`, `M-02`, `M-05`, `L-07`, `L-08`, `L-09`, `L-12`, and the burn-pause part of `M-04`). They also affect the pinned upstream projects.
3. **Treat example findings as documentation/parity decisions first** (`C-01`, `M-01`, `L-04` example surface, `L-06` example surface, `L-10`, `L-11`). If hardening them in Soro, record the intentional divergence from upstream examples.
4. **Fixed Soro-specific issues in Soro:** `M-06`, `M-07`, `M-08`, `L-01`, `L-02`, and `L-03` are fixed with regression tests. Findings that are present upstream, including the mixed `L-04`, `L-05`, and `L-06` items, remain at upstream parity and are documented rather than changed without an explicit divergence decision.
5. **Use explicit parity decisions before future hardening.** In particular `H-03`, `M-03`, `M-04`, `L-08`, `L-09`, `L-12`, and `L-13` should not be silently changed without stating the divergence.
