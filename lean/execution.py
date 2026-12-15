"""Instantiate reviewed execution theorems on supplied bytes, without lowering."""
from pathlib import Path
import argparse
import subprocess


def library(name):
    text = Path("lean", name + ".lean").read_text()
    return "\n".join(line for line in text.splitlines() if not line.startswith("import "))


def check(soro, source, artifact):
    # The proof and its claim come from the checkout, never the supplied file.
    # Rust contributes only the shared model. Lean must derive the decoded
    # instruction stream from the entire supplied byte list.
    host = subprocess.check_output([soro, "lean-host"], text=True)
    model = subprocess.check_output([soro, "emit-lean", source, "--shared"], text=True)
    if not model.startswith("import SoroHost\n"):
        raise ValueError("unexpected shared model")
    proof = "\n".join([
        "import Lean", host,
        *(library(name) for name in ("WasmTarget", "WasmDecode", "WasmExpr",
                                     "WasmExecution", "WasmStorage")),
        model.removeprefix("import SoroHost\n"), library("CounterExecution"),
        "namespace Artifact",
        "open CounterExecution",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 8000000",
        f"def wasm : WasmDecode.Bytes := {list(artifact.read_bytes())}",
        """theorem decoded : Decodes wasm := by unfold Decodes; decide +kernel
theorem execution : Preserves wasm := transfer decoded
#eval show Lean.CoreM Unit from do
  for claim in [``execution, ``CounterExecution.failure_paths] do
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
