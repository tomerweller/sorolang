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
                                     "WasmExecution", "WasmStorage")),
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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--soro", default="target/debug/soro")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    proof = check(args.soro, Path("examples/counter/counter.soro"), args.artifact)
    if args.out:
        args.out.write_text(proof)
