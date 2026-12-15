"""Replay shared-frame and host-request execution proofs."""
from pathlib import Path
import argparse
import subprocess
import tempfile

if __package__:
    from .execution import library, projection, shared
else:
    from execution import library, projection, shared


def repeat(soro, artifact):
    source = Path("tests/fixtures/effectful_repeat.soro")
    proof = "\n".join([
        "import Lean", subprocess.check_output([soro, "lean-host"], text=True),
        *(library(n) for n in ("WasmTarget", "WasmDecode", "WasmExpr", "WasmHost",
                               "WasmExecution", "WasmIncrement", "WasmStorage", "WasmControl", "WasmLoop",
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


def account(soro, source, artifact):
    context = source == Path("examples/ml_dsa_account/ml_dsa_account.soro")
    family = "Context" if context else "Account"
    prelude = [
        "import Lean", subprocess.check_output([soro, "lean-host"], text=True),
        *(library(n) for n in ("WasmTarget", "WasmDecode", "WasmExpr", "WasmHost",
                               "WasmExecution", "WasmByteRequests", "ByteStorage")),
        library("ContextSignature" if context else "AccountTransitions"),
        shared(soro, source), library(family + "Agreement"),
        library("CheckedBytes"), library(family + "Source")]
    bridge = Path("lean", family + "Artifact.lean.in").read_text()
    proof = "\n".join([*prelude, bridge.replace("@ARTIFACT@", str(list(artifact.read_bytes())))
                       .replace("@PROJECTION@", projection(soro, source))])
    subprocess.run(["lean", "-DwarningAsError=true", "--stdin"],
                   input=proof, text=True, check=True)
    return proof


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--soro", default="target/debug/soro")
    accounts = parser.add_mutually_exclusive_group()
    accounts.add_argument("--account", type=Path, help="replay a SimpleAccount WASM artifact")
    accounts.add_argument("--ml-dsa", type=Path, help="replay an MlDsaAccount WASM artifact")
    parser.add_argument("--out", type=Path, help="write the standalone account proof")
    args = parser.parse_args()
    if args.account or args.ml_dsa:
        name = "simple_account" if args.account else "ml_dsa_account"
        proof = account(args.soro, Path("examples", name, name + ".soro"), args.account or args.ml_dsa)
        if args.out:
            args.out.write_text(proof)
    elif args.out:
        parser.error("--out requires --account or --ml-dsa")
    else:
        check(args.soro)
