# OpenZeppelin Stellar contracts in Soro

These examples port contracts and test cases from OpenZeppelin Stellar
Contracts v0.8.0. See the [upstream license](LICENSE) and
[replay notes](../../conformance/README.md#replaying-upstream-tests) for scope.

Start with a token that can be paused. From the repository root, run:

```sh
soro test examples/openzeppelin/fungible_pausable/fungible_pausable.soro
soro analyze examples/openzeppelin/fungible_pausable/fungible_pausable.soro
```

Read the [parent contract](fungible_pausable/fungible_pausable.soro) alongside its
[tests](fungible_pausable/fungible_pausable.test.soro). The parent defines the policy; the
[fungible module](../../packages/openzeppelin/fungible.soro) owns the ledger operations.
Inspect the [specification baseline](fungible_pausable/fungible_pausable.spec.lock) for
the policies, postconditions and invariants verified directly on the compiled WASM.

The balance rules compare one arbitrary account before and after a successful
call. They check the sender, recipient, self-transfers and unrelated accounts,
including delegated operations. The `plain_` transfer rules pass an `Address`
(tag 77) to the `MuxedAddress` parameter. The host test `local::muxed_balance_on_host`
exercises a muxed account (tag 78) separately. The bounded rules do not prove a
sum over the ledger or that a live allowance was spent correctly.

| Area | Examples |
| --- | --- |
| Ownership and roles | [Ownable](ownable/ownable.soro), [role-based minting](nft_access_control/nft_access_control.soro) |
| Fungible assets | [Caps](fungible_capped/fungible_capped.soro), [vault](fungible_vault/fungible_vault.soro), [upgrade and migration](upgradeable/upgradeable_v2.soro) |
| NFTs | [Sequential minting](nft_sequential_minting/nft_sequential_minting.soro), [royalties](nft_royalties/nft_royalties.soro), [enumeration](nft_enumerable/nft_enumerable.soro) |
| Governance | [Voting token](governance/governance_token.soro), [governor](governance/governor.soro), [timelock controller](timelock_controller/timelock_controller.soro) |
| Accounts | [Factory](multisig_smart_account/account_factory.soro), [multisig](multisig_smart_account/multisig_account.soro), [WebAuthn](multisig_smart_account/webauthn_verifier.soro) |
| Identity and compliance | [Registry](rwa/identity_registry.soro), [country restrictions](rwa/compliance_country_restrict.soro), [real-world assets](rwa/rwa_token.soro), [confidential token](confidential/compliant_token.soro), [proof verifier](confidential/verifier.soro) |

[IdentityRegistry](rwa/identity_registry.soro) grants the manager role at
construction. Only the manager can change identities, country data and bound
tokens. The pinned SDK example has no public role-management methods.
[IdentityRegistryExtended](rwa/identity_registry_extended.soro) uses the same
registry and initial grants, and exposes the 13 AccessControl methods so an
administrator can change roles. Its tests run locally, outside the SDK inventory.

Run `cargo test --locked --test upstream openzeppelin` to compare executed
test names with the [inventory](../../conformance/oz-tests.txt). Some suites
install mock dependencies or use test-only exports to exercise internal
helpers. A passing fixture is evidence about that setup, not a production ABI.
