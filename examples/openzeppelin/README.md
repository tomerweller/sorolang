# OpenZeppelin Stellar contracts in Soro

These examples port contracts and test cases from OpenZeppelin Stellar
Contracts v0.8.0. See the [upstream license](LICENSE) and
[replay notes](../../conformance/README.md#replaying-upstream-tests) for scope.

Start with a token that can be paused. From the repository root, run:

```sh
soro test examples/openzeppelin/fungible_pausable.soro
soro analyze examples/openzeppelin/fungible_pausable.soro
```

Read the [parent contract](fungible_pausable.soro) alongside its
[tests](fungible_pausable.test.soro). The parent defines the policy; the
[fungible module](../../packages/openzeppelin/oz_fungible.soro) owns the ledger operations.
Compare the [Lean specification](fungible_pausable.spec.lean) for the
properties proved under explicit assumptions.

| Area | Examples |
| --- | --- |
| Ownership and roles | [Ownable](ownable.soro), [role-based minting](nft_access_control.soro) |
| Fungible assets | [Caps](fungible_capped.soro), [vault](fungible_vault.soro), [upgrade and migration](upgradeable_v2.soro) |
| NFTs | [Sequential minting](nft_sequential_minting.soro), [royalties](nft_royalties.soro), [enumeration](nft_enumerable.soro) |
| Governance | [Voting token](governance_token.soro), [governor](governor.soro), [timelock controller](timelock_controller.soro) |
| Accounts | [Factory](account_factory.soro), [multisig](multisig_account.soro), [WebAuthn](webauthn_verifier.soro) |
| Identity and compliance | [Registry](identity_registry.soro), [country restrictions](compliance_country_restrict.soro), [real-world assets](rwa_token.soro), [confidential token](compliant_token.soro) |

Run `cargo test --locked --test upstream openzeppelin` to compare executed
test names with the [inventory](../../conformance/oz-tests.txt). Some suites
install mock dependencies or use test-only exports to exercise internal
helpers. A passing fixture is evidence about that setup, not a production ABI.
