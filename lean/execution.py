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
    subprocess.run(["lean", "-DwarningAsError=true", "--stdin"],
                   input=proof, text=True, check=True)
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
    subprocess.run(["lean", "-DwarningAsError=true", "--stdin"],
                   input=proof, text=True, check=True)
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


def scale(soro, source, artifact):
    return effects(soro, source, artifact, ["WasmFrames", "WasmScale"],
                   ["ScaleAgreement"], "ScaleArtifact.lean.in")


def flags(soro, source, artifact):
    return effects(soro, source, artifact, ["WasmIncrement", "WasmFlags"],
                   ["FlagAgreement"], "FlagArtifact.lean.in")


def effects(soro, source, artifact, machines, agreement, bridge):
    proof = "\n".join([
        "import Lean", subprocess.check_output([soro, "lean-host"], text=True),
        *(library(name) for name in ("WasmTarget", "WasmDecode", "WasmExpr", "WasmHost",
                                     "WasmExecution", "WasmByteRequests", *machines)),
        shared(soro, source), library("CheckedSource"), *(library(n) for n in agreement),
        Path("lean", bridge).read_text()
            .replace("@ARTIFACT@", str(list(artifact.read_bytes())))
            .replace("@PROJECTION@", projection(soro, source))])
    subprocess.run(["lean", "-DwarningAsError=true", "--stdin"],
                   input=proof, text=True, check=True)
    return proof


def arithmetic(soro, source, artifact):
    # Only extend the certificate inside the private corpus workspace,
    # after check-translation has reconstructed it from this source.
    certificate = artifact.with_suffix(".wasm.lean").read_text()
    bridge = Path("lean/ArithmeticAgreement.lean.in").read_text()
    proof = "\n".join([certificate, library("CheckedSource"),
                       bridge.replace("@ARTIFACT@", str(list(artifact.read_bytes())))
                       .replace("@PROJECTION@", projection(soro, source))])
    subprocess.run(["lean", "-DwarningAsError=true", "--stdin"],
                   input=proof, text=True, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--soro", default="target/debug/soro")
    parser.add_argument("--out", type=Path)
    programs = parser.add_mutually_exclusive_group()
    programs.add_argument("--child", action="store_true", help="check the deployer child instead")
    programs.add_argument("--events", action="store_true", help="check the event counter instead")
    programs.add_argument("--errors", action="store_true", help="check the limited counter instead")
    programs.add_argument("--ttl", action="store_true", help="check all four lifetime exports")
    programs.add_argument("--math", action="store_true", help="check the local arithmetic call")
    programs.add_argument("--pause", action="store_true", help="check both boolean storage exports")
    args = parser.parse_args()
    if args.pause:
        proof = flags(args.soro, Path("examples/pause/pause.soro"), args.artifact)
    elif args.math:
        proof = scale(args.soro, Path("examples/math/math.soro"), args.artifact)
    elif args.ttl:
        proof = lifetime(args.soro, Path("examples/ttl/ttl.soro"), args.artifact)
    elif args.events or args.errors:
        name = "events" if args.events else "errors"
        proof = increment(args.soro, Path("examples", name, name + ".soro"), args.artifact)
    elif args.child:
        proof = check_child(args.soro, Path("examples/deployer/contract.soro"), args.artifact)
    else:
        proof = check(args.soro, Path("examples/counter/counter.soro"), args.artifact)
    if args.out:
        args.out.write_text(proof)
