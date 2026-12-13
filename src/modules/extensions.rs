//! Contract extensions share the enclosing contract's storage and hooks.
macro_rules! extensions {
    ($($name:literal => $file:literal),+ $(,)?) => {
        const EXTENSIONS: &[(&str, &str, &str)] = &[
            $(($name, concat!("stdlib/extensions/", $file), include_str!(concat!("../../stdlib/extensions/", $file)))),+
        ];
    };
}
extensions! {
    "OzAccessControl" => "access_control.soro",
    "OzAllowlistPolicy" => "allowlist_policy.soro",
    "OzAuditor" => "auditor.soro",
    "OzClaimIssuer" => "claim_issuer.soro",
    "OzClaimTopicsAndIssuers" => "claim_topics_and_issuers.soro",
    "OzCompliance" => "compliance.soro",
    "OzComplianceInitialLockupPeriod" => "compliance_initial_lockup_period.soro",
    "OzComplianceMaxBalance" => "compliance_max_balance.soro",
    "OzComplianceSupplyLimit" => "compliance_supply_limit.soro",
    "OzComplianceTimeTransfersLimits" => "compliance_time_transfers_limits.soro",
    "OzComplianceTransferAllow" => "compliance_transfer_allow.soro",
    "OzCompliantToken" => "compliant_token.soro",
    "OzFeeForwarderPermissioned" => "fee_forwarder_permissioned.soro",
    "OzFungibleAllowlist" => "fungible_allowlist.soro",
    "OzFungibleBlocklist" => "fungible_blocklist.soro",
    "OzFungibleVault" => "fungible_vault.soro",
    "OzIdentity" => "identity.soro",
    "OzIdentityRegistry" => "identity_registry.soro",
    "OzIdentityVerifier" => "identity_verifier.soro",
    "OzMultisigAccount" => "multisig_account.soro",
    "OzNftConsecutive" => "nft_consecutive.soro",
    "OzNftEnumerable" => "nft_enumerable.soro",
    "OzNftRoyalties" => "nft_royalties.soro",
    "OzRwaToken" => "rwa_token.soro",
    "OzSpendingLimitPolicy" => "spending_limit_policy.soro",
    "OzVotingToken" => "voting_token.soro",
    "OzWebauthnVerifier" => "webauthn_verifier.soro",
    "OzWeightedThresholdPolicy" => "weighted_threshold_policy.soro",
}

/// Names and source paths accepted by `use` inside a contract.
pub fn bundled_extensions() -> impl Iterator<Item = (&'static str, &'static str)> {
    EXTENSIONS.iter().map(|&(name, file, _)| (name, file))
}

pub(crate) fn extension(name: &str) -> Option<&'static str> {
    EXTENSIONS
        .iter()
        .find(|entry| entry.0 == name)
        .map(|entry| entry.2)
}
