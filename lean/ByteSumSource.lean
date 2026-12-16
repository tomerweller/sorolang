import CheckedByteExpr
import examples.eth_abi.eth_abi

namespace ByteSumSource
open Soro Soro_EthAbi
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def reviewed : CheckedByteExpr.Program := ⟨"exec",false,"input",[
  .check (.var "input") .le 128 none,
  .check (.var "input") .ge 96 (some 1),
  .bind "b" (.fromBE (.slice (.var "input") 32 64)),
  .bind "c" (.fromBE (.slice (.var "input") 64 96)),
  .ret (.concat (.slice (.var "input") 0 32) (.toBE (.wrap (.var "b") (.var "c"))))]⟩

def enter (name : String) (xs : Bytes) : SoroM Unit := modify fun s => {s with
  entry := name, scope := [.bytes "Bytes" xs], pending := [],
  active := if s.ancestors.isEmpty then [] else s.active}
def host : CheckedByteExpr.Host SoroM where
  enter := enter
  slice := sliceM
  fromBE := fromBE
  reject
    | none => throw .trap
    | some code => if code = errorCode .err_Decode then throw (.contract .err_Decode) else throw .decode
  invalid := throw .decode

def value (bs : Bytes) := bs.foldl (fun n b => 256*n + Int.ofNat b.toNat) (0 : Int)
def chunk (xs : Bytes) (i : Nat) := (xs.drop i).take 32
def answer (xs : Bytes) := chunk xs 0 ++
  beBytes ((value (chunk xs 32) + value (chunk xs 64)) % 2^256)

theorem length (xs : Bytes) (i : Nat) (h : i+32 ≤ xs.length) :
    (chunk xs i).length = 32 := by simp [chunk]; omega

theorem parsed (xs : Bytes) (i : Nat) (h : i+32 ≤ xs.length) :
    fromBE (chunk xs i) = pure (value (chunk xs i)) := by
  simp [fromBE,length xs i h,value]

theorem sliced (xs : Bytes) (lo hi : Nat) (eq : hi = lo+32) (h : hi ≤ xs.length) :
    sliceM xs lo hi = pure (chunk xs lo) := by
  have diff : ((hi : Int)-lo).toNat = 32 := by omega
  simp [sliceM,chunk,diff,show ¬ hi < lo by omega,show ¬ xs.length < hi by omega]
  omega

def compute (xs : Bytes) : SoroM Bytes := do
  let b ← fromBE (← sliceM xs 32 64)
  let c ← fromBE (← sliceM xs 64 96)
  return (← sliceM xs 0 32) ++ beBytes ((b+c) % 2^256)

theorem evaluate (hp : p = reviewed) (xs : Bytes) :
    CheckedByteExpr.invoke host p "exec" xs = (do
      enter "exec" xs
      if xs.length ≤ 128 then
        if xs.length ≥ 96 then compute xs else throw (.contract .err_Decode)
      else throw .trap) := by
  subst p
  simp [CheckedByteExpr.invoke,CheckedByteExpr.body,CheckedByteExpr.eval,reviewed,host,
    errorCode,compute,List.lookup]

theorem agrees (hp : p = reviewed) (xs : Bytes) :
    CheckedByteExpr.invoke host p "exec" xs = entry_exec xs := by
  rw [evaluate hp]
  by_cases upper : xs.length ≤ 128 <;> by_cases lower : xs.length ≥ 96 <;>
    simp [entry_exec,enter,f_exec,compute,upper,lower,
      show (xs.length : Int) ≤ 128 ↔ xs.length ≤ 128 by omega,
      show (xs.length : Int) ≥ 96 ↔ xs.length ≥ 96 by omega]

theorem compute_ok (xs : Bytes) (lower : xs.length ≥ 96) :
    compute xs = pure (answer xs) := by
  have a : sliceM xs 0 32 = pure (chunk xs 0) := sliced xs 0 32 rfl (by omega)
  have b : sliceM xs 32 64 = pure (chunk xs 32) := sliced xs 32 64 rfl (by omega)
  have c : sliceM xs 64 96 = pure (chunk xs 64) := sliced xs 64 96 rfl lower
  simp only [compute,a,b,c,pure_bind,parsed xs 32 (by omega),parsed xs 64 lower,answer]
end ByteSumSource
