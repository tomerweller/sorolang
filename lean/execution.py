"""Instantiate reviewed execution theorems on supplied bytes, without lowering."""
from pathlib import Path
import argparse
import subprocess


def library(name):
    text = Path("lean", name + ".lean").read_text()
    return "\n".join(line for line in text.splitlines() if not line.startswith("import "))


def shared(soro, source):
    model = subprocess.check_output([soro, "emit-lean", source, "--shared"], text=True)
    if not model.startswith("import SoroHost\n"):
        raise ValueError("unexpected shared model")
    return "section\n" + model.removeprefix("import SoroHost\n") + "\nend"


def projection(soro, source):
    return subprocess.check_output([soro, "emit-lean", source, "--checked-ir"], text=True)


def check(soro, source, artifact):
    # The proof and its claim come from the checkout, never the supplied file.
    # Rust supplies the shared models and typed data projections. Lean
    # compares the latter with reviewed source tables, separately from
    # deriving the instruction stream from the supplied byte list.
    host = subprocess.check_output([soro, "lean-host"], text=True)
    child = Path("examples/deployer/contract.soro")
    proof = "\n".join([
        "import Lean", host,
        *(library(name) for name in ("WasmTarget", "WasmDecode", "WasmExpr",
                                     "WasmExecution", "WasmIncrement", "WasmStorage")),
        shared(soro, source), shared(soro, child), library("CounterExecution"),
        library("CheckedSource"), library("SourceAgreement"),
        "namespace Artifact",
        "open CounterExecution",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 8000000",
        f"def wasm : WasmDecode.Bytes := {list(artifact.read_bytes())}",
        f"def counter : CheckedSource.Program := {projection(soro, source)}",
        f"def child : CheckedSource.Program := {projection(soro, child)}",
        """theorem decoded : Decodes wasm := by unfold Decodes; decide +kernel
theorem execution : Preserves wasm := transfer decoded
theorem counterTable : counter = CounterSource.program := by decide +kernel
theorem childTable : child = ChildSource.program := by decide +kernel
theorem counterAgreement :
    CheckedSource.invoke CounterSource.host counter "increment" [] =
      (Soro_Counter.entry_increment >>= fun n => pure (some n)) :=
  CounterSource.agrees counterTable
theorem childAgreement :
    (∀ n, CheckedSource.invoke ChildSource.host child "__constructor" [n] =
      (Soro_Child.entry___constructor n >>= fun _ => pure none)) ∧
    CheckedSource.invoke ChildSource.host child "value" [] =
      (Soro_Child.entry_value >>= fun n => pure (some n)) :=
  ChildSource.agrees childTable
theorem composed (s : Soro_Counter.State) (wf : WellFormed s) :
    raw (action wasm) s = raw (CounterSource.encodedSource counter) s :=
  CounterSource.composed counterTable decoded s wf
#eval show Lean.CoreM Unit from do
  for claim in [``execution, ``CounterExecution.failure_paths, ``counterAgreement,
      ``childAgreement, ``composed] do
    for ax in ← Lean.collectAxioms claim do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {claim}"
end Artifact"""])
    return proof


def check_child(soro, source, artifact):
    proof = "\n".join([
        "import Lean", subprocess.check_output([soro, "lean-host"], text=True),
        *(library(name) for name in ("WasmTarget", "WasmDecode", "WasmExpr", "WasmHost",
                                     "WasmExecution", "WasmIncrement", "WasmStorage", "WasmAccess")),
        shared(soro, Path("examples/counter/counter.soro")), shared(soro, source),
        library("CounterExecution"), library("CheckedSource"), library("SourceAgreement"),
        library("ChildExecution"),
        "namespace ChildArtifact",
        "open ChildExecution WasmExecution Soro_Child",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 8000000",
        f"def wasm : WasmDecode.Bytes := {list(artifact.read_bytes())}",
        f"def program : CheckedSource.Program := {projection(soro, source)}",
        """theorem table : program = ChildSource.program := by decide +kernel
theorem decoded : WasmDecode.parseExact wasm metadata = some image := by decide +kernel
def code := (WasmDecode.parseExact wasm metadata).getD ⟨[],[],[],[]⟩
theorem linked : code = image := by rw [code,decoded]; rfl
theorem composed (x : WasmExpr.U) (s : State) (valid : Valid s) :
    Terminates (fun _ _ _ => True) (invoke code ctor [WasmExpr.pack x.val]) ∧
    Terminates (fun _ _ _ => True) (invoke code value []) ∧
    action code "__constructor" [x] = encoded program "__constructor" [x.val] ∧
    raw (action code "value" []) s = raw (encoded program "value" []) s := by
  rw [linked,init_run,value_run]
  obtain ⟨write,read⟩ := WasmAccess.finishes key (WasmExpr.pack x.val)
  exact ⟨write,read,ChildExecution.constructor table x,getter table s valid⟩
#eval show Lean.CoreM Unit from do
  for ax in ← Lean.collectAxioms ``composed do
    unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "unexpected axiom {ax}"
end ChildArtifact"""])
    return proof


def increment(soro, source, artifact):
    limited = source == Path("examples/errors/errors.soro")
    machine = "WasmLimit" if limited else "WasmEventRequests"
    agreement = ["LimitAgreement"] if limited else ["EventAgreement", "EventSource"]
    bridge = "LimitArtifact.lean.in" if limited else "EventArtifact.lean.in"
    return effects(soro, source, artifact, ["WasmIncrement", "ByteStorage", machine],
                   agreement, bridge)


def lifetime(soro, source, artifact):
    return effects(soro, source, artifact, ["WasmBatch"], ["LifetimeAgreement"],
                   "LifetimeArtifact.lean.in")


def pair(soro, source, artifact):
    return effects(soro, source, artifact, ["WasmFrames", "WasmScale", "WasmRecord", "WasmPair"],
                   ["PairSource", "PairAgreement"], "PairArtifact.lean.in", "CheckedPair")


def byte_sum(soro, source, artifact):
    return effects(soro, source, artifact, ["WasmByteSum"],
                   ["ByteSumSource", "ByteSumAgreement"], "ByteSumArtifact.lean.in",
                   "CheckedByteExpr")


def parity(soro, source, artifact):
    return effects(soro, source, artifact, ["WasmFrames", "WasmScale", "WasmParity"],
                   ["ParityAgreement"], "ParityArtifact.lean.in")


def scale(soro, source, artifact):
    return effects(soro, source, artifact, ["WasmFrames", "WasmScale"],
                   ["ScaleAgreement"], "ScaleArtifact.lean.in")


def flags(soro, source, artifact):
    return effects(soro, source, artifact, ["WasmIncrement", "WasmFlags"],
                   ["FlagAgreement"], "FlagArtifact.lean.in")


def guarded(soro, source, artifact):
    return effects(soro, source, artifact,
                   ["WasmIncrement", "WasmStorage", "WasmLimit", "WasmGuard", "WasmTracked"],
                   ["CheckedBytes", "CheckedAddress", "CheckedGuard", "GuardSource", "GuardAgreement"],
                   "GuardArtifact.lean.in")


def indexed(soro, source, artifact):
    return effects(soro, source, artifact,
                   ["WasmFrames", "WasmScale", "WasmAuthRequests", "WasmIndexed"],
                   ["ByteStorage", "IndexedSource", "IndexedAgreement"],
                   "IndexedArtifact.lean.in", "CheckedIndexed")


def deploy(soro, source, artifact):
    return effects(soro, source, artifact,
                   ["WasmAuthRequests", "WasmOwner", "WasmAddressRead", "WasmDeploy"],
                   ["CheckedAddress", "ByteStorage", "AddressStorage", "DeployAgreement"],
                   "DeployArtifact.lean.in", "CheckedBytes")


def swap(soro, source, artifact):
    return effects(soro, source, artifact,
                   ["WasmFrames", "WasmWide", "WasmSettlement", "SettlementFrames", "SignedLimbs"],
                   ["SwapSource", "SettlementArithmetic", "SwapAgreement"],
                   "SwapArtifact.lean.in", "CheckedSettlement")


def delegates(soro, source, artifact):
    return effects(soro, source, artifact,
                   ["WasmFrames", "WasmKeyFold", "WasmVectorFold", "WasmDelegates", "AddressFrames"],
                   ["DelegateSource", "DelegateAgreement"], "DelegateArtifact.lean.in", "CheckedAddressFold")


def signers(soro, source, artifact):
    return effects(soro, source, artifact,
                   ["WasmFrames", "WasmKeyFold", "WasmVectorFold", "WasmDelegates",
                    "WasmMemory", "WasmSigners", "SignerFrames"],
                   ["SignerSource", "SignerAgreement"], "SignerArtifact.lean.in", "CheckedMembership")


def key_fold(soro, source, artifact):
    return effects(soro, source, artifact, ["WasmFrames", "WasmKeyFold", "WasmVectorFold"],
                   ["CheckedByteFold", "KeySource", "KeyAgreement"],
                   "KeyArtifact.lean.in", "CheckedBytes")


def records(soro, source, artifact):
    return effects(soro, source, artifact, ["WasmEnumRecord", "WasmRecords"],
                   ["CheckedIndexedRecord", "RecordsSource", "RecordsAgreement"],
                   "RecordsArtifact.lean.in", "CheckedPair")


def upgrader(soro, source, artifact):
    return effects(soro, source, artifact,
                   ["WasmAuthRequests", "WasmOwner", "WasmAddressRead", "WasmMemory",
                    "WasmMemoryCall", "WasmUpgrader"],
                   ["CheckedAddress", "ByteStorage", "AddressStorage", "UpgraderSource",
                    "UpgraderAgreement"], "UpgraderArtifact.lean.in", "CheckedBytes")


def owner(soro, source, artifact):
    machines = ["WasmAuthRequests", "WasmOwner", "WasmAddressRead"]
    family = "Owner"
    if source.stem == "new_contract":
        machines.append("WasmMigration")
        family = "Migration"
    return effects(soro, source, artifact, machines,
                   ["CheckedAddress", "ByteStorage", "AddressStorage", family + "Agreement"],
                   family + "Artifact.lean.in", "CheckedBytes")


def word_dispatch(soro, source, artifact):
    return effects(soro, source, artifact,
                   ["WasmAuthRequests", "WasmMemory", "WasmMemoryCall", "WasmDispatch",
                    "WasmWordDispatch"], ["WordCallAgreement"], "WordCallArtifact.lean.in",
                   "CheckedDispatch")


def scoped(soro, source, artifact):
    return effects(soro, source, artifact,
                   ["WasmAuthRequests", "WasmMemory", "WasmMemoryCall", "WasmDispatch", "WasmScope"],
                   ["ScopeSource", "ScopeAgreement"], "ScopeArtifact.lean.in", "CheckedInvocation")


def dispatch(soro, source, artifact):
    return effects(soro, source, artifact,
                   ["WasmAuthRequests", "WasmMemory", "WasmMemoryCall", "WasmDispatch"],
                   ["DispatchAgreement"], "DispatchArtifact.lean.in", "CheckedBytes")


def authorization(soro, source, artifact):
    return effects(soro, source, artifact, ["WasmAuthRequests"],
                   ["AuthorizationAgreement"], "AuthorizationArtifact.lean.in", "CheckedBytes")


def effects(soro, source, artifact, machines, agreement, bridge, evaluator="CheckedSource"):
    proof = "\n".join([
        "import Lean", subprocess.check_output([soro, "lean-host"], text=True),
        *(library(name) for name in ("WasmTarget", "WasmDecode", "WasmExpr", "WasmHost",
                                     "WasmExecution", "WasmByteRequests", *machines)),
        shared(soro, source), library(evaluator), *(library(n) for n in agreement),
        Path("lean", bridge).read_text()
            .replace("@ARTIFACT@", str(list(artifact.read_bytes())))
            .replace("@PROJECTION@", projection(soro, source))])
    return proof


def memory(soro, source, artifact):
    logging = source == Path("examples/logging/logging.soro")
    family = "Log" if logging else "Text"
    bridge = Path("lean/MemoryArtifact.lean.in").read_text()
    return "\n".join([
        "import Lean", subprocess.check_output([soro, "lean-host"], text=True),
        *(library(n) for n in ("WasmTarget", "WasmDecode", "WasmExpr", "WasmMemory",
                               "MemoryEntry", "CheckedText")),
        shared(soro, source), library(family + "Agreement"),
        bridge.replace("@FAMILY@", family).replace("@LOGGING@", str(logging).lower())
              .replace("@INPUT@", "String" if logging else "Soro.Bytes")
              .replace("@ARTIFACT@", str(list(artifact.read_bytes())))
              .replace("@PROJECTION@", projection(soro, source))])


def arithmetic(soro, source, artifact):
    # Only extend the certificate inside the private corpus workspace,
    # after check-translation has reconstructed it from this source.
    certificate = artifact.with_suffix(".wasm.lean").read_text()
    bridge = Path("lean/ArithmeticAgreement.lean.in").read_text()
    proof = "\n".join([certificate, library("CheckedSource"),
                       bridge.replace("@ARTIFACT@", str(list(artifact.read_bytes())))
                       .replace("@PROJECTION@", projection(soro, source))])
    return proof


if __name__ == "__main__":
    if __package__:
        from .evidence import replay
    else:
        from evidence import replay
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--soro", default="target/debug/soro")
    parser.add_argument("--out", type=Path)
    programs = parser.add_mutually_exclusive_group()
    parser.set_defaults(source="counter/counter")
    for flag, source in (("child", "deployer/contract"), ("deploy", "deployer/deployer"),
                         ("events", "events/events"),
                         ("errors", "errors/errors"), ("ttl", "ttl/ttl"),
                         ("math", "math/math"), ("pause", "pause/pause"), ("parity", "alloc/alloc"),
                         ("owner", "upgrade/old_contract"), ("migration", "upgrade/new_contract"),
                         ("upgrader", "openzeppelin/upgradeable/upgrader"),
                         ("key-fold", "openzeppelin/multisig_smart_account/ed25519_verifier"),
                         ("signers", "multisig_1_of_n_account/multisig_1_of_n_account"),
                         ("delegates", "modular_account/modular_account"),
                         ("swap", "swap/swap"),
                         ("records", "records/records"),
                         ("pair", "custom_types/custom_types"), ("byte-sum", "eth_abi/eth_abi"),
                         ("guarded", "increment_with_pause/increment_with_pause"),
                         ("word-dispatch", "cross_contract/contract_b"), ("indexed", "tallies/tallies"),
                         ("scoped", "deep_contract_auth/a"),
                         ("auth", "deep_contract_auth/c"), ("dispatch", "deep_contract_auth/b"),
                         ("hello", "hello_world/hello_world"), ("logging", "logging/logging")):
        programs.add_argument("--" + flag, action="store_const", dest="source",
                              const=source, help=f"check examples/{source}.soro")
    args = parser.parse_args()
    source = Path("examples", args.source + ".soro")
    proof, _ = replay(args.soro, source, args.artifact)
    if args.out:
        args.out.write_text(proof)
