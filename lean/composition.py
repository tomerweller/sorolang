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


def account(soro, source, artifact):
    proof = "\n".join([
        "import Lean", subprocess.check_output([soro, "lean-host"], text=True),
        *(library(n) for n in ("WasmTarget", "WasmDecode", "WasmExpr", "WasmHost",
                               "WasmExecution", "AccountTransitions")),
        shared(soro, source), library("AccountAgreement"),
        library("CheckedBytes"), library("AccountSource"),
        "namespace AccountArtifact",
        "open AccountTransitions AccountAgreement WasmExecution Soro_SimpleAccount",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 8000000",
        f"def wasm : WasmDecode.Bytes := {list(artifact.read_bytes())}",
        f"def program : CheckedBytes.Program := {projection(soro, source)}",
        """theorem table : program = AccountSource.reviewed := by decide +kernel
def code := (WasmDecode.parseExact wasm spec).getD ⟨[],[],[],[]⟩
theorem decoded : WasmDecode.parseExact wasm spec = some image := by decide +kernel
theorem linked : code = image := by rw [code,decoded]; rfl
theorem finishes (pk p s c : Nat) :
    Terminates (fun _ _ _ => True) (invoke code ctor [pk]) ∧
    Terminates (fun _ _ _ => True) (invoke code auth [p,s,c]) := by
  rw [linked]
  exact terminates _ _ _ _
theorem registration (c : Registration h o) (pk : Soro.Bytes) (size : pk.length = 32) :
    (do enter "__constructor" [.bytes "Bytes" pk]
        play h (invoke code ctor [o.word pk]) none) =
      (CheckedBytes.invoke AccountSource.host program "__constructor" [.bytes pk] >>=
        fun _ => pure 2) := by
  rw [AccountSource.constructor table pk size]
  exact AccountAgreement.constructor code linked c pk size
theorem authentication (c : Authentication h o) (p s : Soro.Bytes) (ctx : List Soro.Val)
    (hp : p.length = 32) (hs : s.length = 64) (hc : context &&& 255 = 75)
    (st : State) (valid : ValidRead (authState p s ctx st)) :
    raw (do enter "__check_auth" [.bytes "Bytes" p,.bytes "Bytes" s,.vector ctx]
            play h (invoke code auth [o.word p,o.word s,context]) none) st =
      raw (CheckedBytes.invoke AccountSource.host program "__check_auth"
        [.bytes p,.bytes s,.vector ctx] >>= fun _ => pure 2) st := by
  rw [AccountSource.authentication table p s ctx hp hs]
  exact authenticate code linked c p s ctx hp hs hc st valid
#eval show Lean.CoreM Unit from do
  for claim in [``finishes, ``registration, ``authentication] do
    for ax in ← Lean.collectAxioms claim do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax}"
end AccountArtifact"""])
    subprocess.run(["lean", "-DwarningAsError=true", "--stdin"],
                   input=proof, text=True, check=True)
    return proof


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--soro", default="target/debug/soro")
    parser.add_argument("--account", type=Path, help="replay a SimpleAccount WASM artifact")
    parser.add_argument("--out", type=Path, help="write the standalone account proof")
    args = parser.parse_args()
    if args.account:
        proof = account(args.soro, Path("examples/simple_account/simple_account.soro"), args.account)
        if args.out:
            args.out.write_text(proof)
    elif args.out:
        parser.error("--out requires --account")
    else:
        check(args.soro)
