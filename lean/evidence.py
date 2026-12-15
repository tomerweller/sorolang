"""Require Lean declarations for every theorem named in corpus evidence."""
from dataclasses import dataclass
from pathlib import Path
import subprocess
from typing import Callable

if __package__:
    from . import composition, execution
else:
    import composition
    import execution


@dataclass(frozen=True)
class Evidence:
    build: Callable
    execution: str
    source: str
    composed: str
    conditional: bool = False

    def audit(self):
        names = (self.execution + " " + self.source + " " + self.composed).split()
        claims = ", ".join("``" + name for name in names)
        return """
#eval show Lean.CoreM Unit from do
  for claim in [""" + claims + """] do
    let .thmInfo _ ← Lean.getConstInfo claim | throwError "not a theorem: {claim}"
    for ax in ← Lean.collectAxioms claim do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {claim}"
"""

    def report(self):
        decoded = " + ".join(self.execution.split())
        if self.conditional:
            decoded += " (conditional host laws)"
        return {"decoded_execution_preservation": decoded,
                "checked_ir_correspondence": " + ".join(self.source.split()),
                "composed_theorem": " + ".join(self.composed.split())}


def complete_views(soro, source, artifact):
    if __package__:
        from . import views
    else:
        import views
    return views.whole(soro, source, artifact)


def view_claims(theorem, specific):
    # Keep the required names independent of the selected-export runner.
    names = ("Admin Role Rank Count Group Member Setter Renounce Transfer Accept "
             "Revoke RenounceRole Grant " + specific)
    return " ".join(f"{name}View.{theorem}" for name in names.split())


def directory(specific):
    return Evidence(complete_views,
        "CompleteViews.exhaustive AdminView.interfaceBound " + view_claims("finishes", specific),
        view_claims("agrees", specific), view_claims("composed", specific), True)


CLAIMS = {
    "openzeppelin/rwa/compliance_max_balance": directory(
        "Literal Controller ControllerWrite Registry Preset PresetMark MaxBalance MaxWrite "
        "IdBalance IdPreset IdBatch Destroyed Created BalanceTransfer ManagerSeeds"),
    "openzeppelin/rwa/compliance_country_allow": directory(
        "Literal Controller ControllerWrite Registry Country AddAllowedCountry RemoveAllowedCountry "
        "BatchAllowCountries BatchDisallowCountries Destroyed Created CountryTransfer ManagerSeeds"),
    "openzeppelin/rwa/compliance_country_restrict": directory(
        "Literal Controller ControllerWrite Registry Country AddCountryRestriction RemoveCountryRestriction "
        "BatchRestrictCountries BatchUnrestrictCountries Destroyed Created CountryTransfer ManagerSeeds"),
    "openzeppelin/confidential/allowlist_policy": directory("Listed Policy Allow Disallow ManagerSeeds"),
    "openzeppelin/confidential/auditor": directory("Fixed Register Rotate ManagerSeeds"),
    "openzeppelin/rwa/compliance_supply_limit": directory(
        "Literal Controller ControllerWrite Preset PresetMark EmptyTransfer SupplyCount "
        "SupplyLimit SupplyWrite SupplyPreset Created Destroyed ManagerSeeds"),
    "openzeppelin/rwa/compliance_transfer_allow": directory(
        "Scoped AllowUser DisallowUser BatchAllow BatchDisallow TransferHook Literal "
        "Controller ControllerWrite Created Destroyed ManagerSeeds"),
    "openzeppelin/sac_admin_wrapper/sac_admin_wrapper": directory(
        "Mint Clawback SetAuthorized AssetAdmin AssetInit"),
    "openzeppelin/upgradeable/lazy_v1": directory("Manager Seeds LegacyWrite LegacyRead"),
    "openzeppelin/upgradeable/lazy_v2": directory("Manager Score Migration"),
    "swap/swap": Evidence(execution.swap,
        "SettlementArithmetic.change_ok SwapAgreement.settle_ok SwapAgreement.agreement SwapArtifact.finishes",
        "SwapSource.agrees", "SwapArtifact.composed", True),
    "modular_account/modular_account": Evidence(execution.delegates,
        "DelegateAgreement.init_ok DelegateAgreement.auth_ok DelegateArtifact.finishes",
        "DelegateSource.constructor DelegateSource.authentication",
        "DelegateArtifact.constructor DelegateArtifact.authentication", True),
    "multisig_1_of_n_account/multisig_1_of_n_account": Evidence(execution.signers,
        "SignerAgreement.init_ok SignerAgreement.auth_ok SignerArtifact.finishes",
        "SignerSource.constructor SignerSource.auth",
        "SignerArtifact.constructor SignerArtifact.authentication", True),
    "openzeppelin/multisig_smart_account/ed25519_verifier": Evidence(execution.key_fold,
        "KeyAgreement.verify_ok KeyAgreement.canonical_ok KeyAgreement.batch_ok KeyArtifact.terminates",
        "KeySource.verify KeySource.canonical KeySource.batch",
        "KeyArtifact.verification KeyArtifact.conversion KeyArtifact.collection", True),
    "records/records": Evidence(execution.records,
        "RecordsAgreement.save_ok RecordsAgreement.amount_ok RecordsAgreement.remove_ok RecordsArtifact.terminates",
        "RecordsSource.save RecordsSource.amount RecordsSource.remove",
        "RecordsArtifact.save RecordsArtifact.amount RecordsArtifact.remove", True),
    "openzeppelin/upgradeable/upgrader": Evidence(execution.upgrader,
        "UpgraderAgreement.init_ok UpgraderAgreement.upgrade_ok UpgraderAgreement.both_ok UpgraderArtifact.terminates",
        "UpgraderSource.init_source UpgraderSource.upgrade_source UpgraderSource.both_source",
        "UpgraderArtifact.registration UpgraderArtifact.forward UpgraderArtifact.migration", True),
    "deployer/deployer": Evidence(execution.deploy,
        "DeployAgreement.init_ok DeployAgreement.deploy_ok DeployArtifact.terminates",
        "DeployAgreement.init_source DeployAgreement.deploy_source",
        "DeployArtifact.registration DeployArtifact.deployment", True),
    "custom_types/custom_types": Evidence(execution.pair,
        "PairAgreement.getter_ok PairAgreement.increment_ok PairArtifact.terminates",
        "PairSource.getter PairSource.increment", "PairArtifact.getter PairArtifact.increment", True),
    "eth_abi/eth_abi": Evidence(execution.byte_sum,
        "WasmByteSum.execution ByteSumAgreement.agreement ByteSumArtifact.finishes",
        "ByteSumSource.agrees", "ByteSumArtifact.composed", True),
    "alloc/alloc": Evidence(execution.parity, "WasmParity.execution",
        "ParityAgreement.agrees", "ParityArtifact.composed"),
    "increment_with_pause/increment_with_pause": Evidence(execution.guarded,
        "GuardAgreement.init_ok GuardAgreement.increment_ok",
        "GuardSource.constructor GuardSource.increment",
        "GuardArtifact.registration GuardArtifact.update", True),
    "tallies/tallies": Evidence(execution.indexed,
        "IndexedAgreement.getter_ok IndexedAgreement.increment_ok",
        "IndexedSource.total_source IndexedSource.increment_source",
        "IndexedArtifact.total IndexedArtifact.increment", True),
    "upgrade/new_contract": Evidence(execution.owner,
        "MigrationAgreement.init_ok WasmMigration.constants MigrationAgreement.migrate_ok MigrationAgreement.upgrade_ok",
        "MigrationAgreement.init_source MigrationAgreement.constants_source "
        "MigrationAgreement.migrate_source MigrationAgreement.upgrade_source",
        "MigrationArtifact.registration MigrationArtifact.getters MigrationArtifact.migration "
        "MigrationArtifact.replacement", True),
    "upgrade/old_contract": Evidence(execution.owner,
        "OwnerAgreement.init_ok WasmOwner.constant OwnerAgreement.upgrade_ok",
        "OwnerAgreement.init_source OwnerAgreement.version_source OwnerAgreement.upgrade_source",
        "OwnerArtifact.registration OwnerArtifact.getter OwnerArtifact.replacement", True),
    "cross_contract/contract_b": Evidence(execution.word_dispatch, "WasmWordDispatch.agreement",
                                          "WordCallAgreement.agrees", "WordCallArtifact.composed", True),
    "hello_world/hello_world": Evidence(execution.memory, "TextAgreement.execution",
                                       "TextAgreement.agrees", "TextArtifact.composed"),
    "logging/logging": Evidence(execution.memory, "LogAgreement.execution",
                                "LogAgreement.agrees", "LogArtifact.composed"),
    "deep_contract_auth/a": Evidence(execution.scoped, "ScopeAgreement.agreement ScopeArtifact.terminates",
        "ScopeSource.agrees", "ScopeArtifact.composed", True),
    "deep_contract_auth/b": Evidence(execution.dispatch, "WasmDispatch.agreement",
                                     "DispatchAgreement.agrees", "DispatchArtifact.composed", True),
    "deep_contract_auth/c": Evidence(execution.authorization, "WasmAuthRequests.agreement",
                                     "AuthorizationAgreement.agrees", "AuthorizationArtifact.composed", True),
    "counter/counter": Evidence(execution.check, "CounterExecution.transfer", "CounterSource.agrees",
                                "Artifact.composed"),
    "deployer/contract": Evidence(execution.check_child, "ChildExecution.constructor ChildExecution.getter",
                                  "ChildSource.agrees", "ChildArtifact.composed"),
    "cross_contract/contract_a": Evidence(execution.arithmetic, "ExprCertificate.decoded_execution",
                                         "ArithmeticArtifact.agrees", "ArithmeticArtifact.composed"),
    "events/events": Evidence(execution.increment, "EventAgreement.transfer", "EventSource.agrees",
                              "EventArtifact.composed", True),
    "errors/errors": Evidence(execution.increment, "WasmLimit.agreement", "LimitAgreement.agrees",
                              "LimitArtifact.transfer", True),
    "simple_account/simple_account": Evidence(composition.account,
        "AccountAgreement.constructor AccountAgreement.authenticate",
        "AccountSource.constructor AccountSource.authentication",
        "AccountArtifact.registration AccountArtifact.authentication", True),
    "ml_dsa_account/ml_dsa_account": Evidence(composition.account,
        "ContextAgreement.registration ContextAgreement.authentication",
        "ContextSource.constructor ContextSource.authentication",
        "ContextArtifact.registration ContextArtifact.authentication", True),
    "pause/pause": Evidence(execution.flags, "WasmFlags.get_run WasmFlags.set_run",
                            "FlagAgreement.get_source FlagAgreement.set_source",
                            "FlagArtifact.getter FlagArtifact.setter"),
    "math/math": Evidence(execution.scale, "WasmScale.execution", "ScaleAgreement.agrees", "ScaleArtifact.composed"),
    "ttl/ttl": Evidence(execution.lifetime, "WasmBatch.agreement", "LifetimeAgreement.agrees",
                        "LifetimeArtifact.transfer", True),
}


def replay(soro, source, artifact):
    key = Path(source).relative_to("examples").with_suffix("").as_posix()
    claim = CLAIMS[key]
    proof = claim.build(soro, source, artifact) + claim.audit()
    subprocess.run(["lean", "-DwarningAsError=true", "--stdin"],
                   input=proof, text=True, check=True)
    return proof, claim.report()
