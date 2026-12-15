"""Replay the shared-frame demonstration outside the fixed example corpus."""
from pathlib import Path
import subprocess
import tempfile

if __package__:
    from .execution import library, shared
else:
    from execution import library, shared


def repeat(soro, artifact):
    source = Path("tests/fixtures/effectful_repeat.soro")
    proof = "\n".join([
        "import Lean", subprocess.check_output([soro, "lean-host"], text=True),
        *(library(n) for n in ("WasmTarget", "WasmDecode", "WasmExpr", "WasmHost",
                               "WasmExecution", "WasmStorage", "WasmControl", "WasmLoop",
                               "WasmFrames", "EffectfulRepeat")),
        shared(soro, source), library("RepeatAgreement"),
        "namespace RepeatArtifact",
        "open EffectfulRepeat RepeatAgreement Soro_FoldStore",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 8000000",
        f"def wasm : WasmDecode.Bytes := {list(artifact.read_bytes())}",
        """theorem decoded : WasmDecode.parseExact wasm metadata = some module := by decide +kernel
theorem transfer (m : WasmDecode.Module)
    (h : WasmDecode.parseExact wasm metadata = some m) (a b : WasmExpr.U) :
    WasmExecution.Terminates (fun _ _ _ => True)
      (WasmExecution.enterExport m sumName [WasmExpr.pack a.val,WasmExpr.pack b.val] (a.val*13+43)) ∧
    execute m "sum" sumName a b (a.val*13+43) = (entry_sum a.val b.val >>= encode) ∧
    execute m "add" addName a b 30 = (entry_add a.val b.val >>= encode) := by
  rw [decoded] at h
  cases h
  rw [sum_export]
  exact ⟨finishes _ _ _,agreement a b⟩
#eval show Lean.CoreM Unit from do
  for ax in ← Lean.collectAxioms ``transfer do
    unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "unexpected axiom {ax}"
end RepeatArtifact"""])
    subprocess.run(["lean", "-DwarningAsError=true", "--stdin"],
                   input=proof, text=True, check=True)


def check(soro):
    with tempfile.TemporaryDirectory() as tmp:
        artifact = Path(tmp) / "effectful.wasm"
        subprocess.run([soro, "build", "tests/fixtures/effectful_repeat.soro", "--out", artifact],
                       check=True, stdout=subprocess.DEVNULL)
        repeat(soro, artifact)


if __name__ == "__main__":
    check("target/debug/soro")
