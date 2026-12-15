import EffectfulRepeat
import tests.fixtures.effectful_repeat

namespace RepeatAgreement
open Soro Soro_FoldStore EffectfulRepeat WasmStorage
open WasmExpr (pack U)
set_option maxHeartbeats 3000000

def write (x : Int) : SoroM Unit := do
  storageWrite ⟨2,"last",[]⟩ (some (.number "u32" x))
  modify fun s => {s with s_last := some x}

def host : WasmStorage.Host SoroM where
  read _ := throw .decode
  write k n := if k = key then write n else throw .decode
  renew _ _ := throw .decode
  overflow := throw .arithmetic
  invalid := throw .decode

def encode (x : Int) : SoroM Nat := pure (pack x.toNat)

theorem check_bind (a b : Nat) (k : Int → SoroM Nat) :
    (checked 32 false ((a : Int) + b) >>= k) =
      if a+b < 2^32 then k (a+b : Nat) else throw .arithmetic := by
  by_cases ok : a+b < 2^32
  · have good : inRange 32 false ((a : Int)+b) = true := by unfold inRange; simp; omega
    rw [checked,ite_eq_left ok,good]
    rfl
  · have bad : inRange 32 false ((a : Int)+b) = false := by unfold inRange; simp; omega
    rw [checked,ite_eq_right ok,bad]
    rfl

theorem put_then (a : Nat) (next : WasmExecution.Trace) :
    handle host (.request WasmStorage.put [key,pack a,2] (fun _ => next)) none =
      (do write a; handle host next none) := by
  have payload : pack a / 2^32 = a := by unfold pack; omega
  rw [handle]
  simp only [respond,WasmStorage.put,tag,payload,↓reduceIte,host]

theorem repeat_agrees (n i a : Nat) :
    handle host (fold n i a) none =
      (repeatFrom f_accumulate n i a >>= encode) := by
  induction n generalizing i a with
  | zero => simp only [fold,handle,repeatFrom,pure_bind,encode,Int.toNat_natCast]
  | succ n ih =>
    have callback : f_accumulate a i =
        (do write a; checked 32 false ((a : Int)+i)) := by
      simp only [f_accumulate,write,bind_assoc,bind_pure]
    rw [fold,put_then,repeatFrom,callback]
    simp only [bind_assoc,check_bind]
    split
    · rw [ih]
    · rfl

def enter (name : String) (a b : U) : SoroM Unit :=
  modify fun s => {s with
    entry := name, scope := [.number "u32" a.val,.number "u32" b.val],
    pending := [], active := if s.ancestors.isEmpty then [] else s.active}

theorem valid (a : U) : inRange 32 false a.val = true := by
  unfold inRange
  simp
  omega

def execute (m : WasmDecode.Module) (name : String) (exportName : WasmDecode.Bytes)
    (a b : U) (fuel : Nat) : SoroM Nat := do
  enter name a b
  handle host (WasmExecution.enterExport m exportName [pack a.val,pack b.val] fuel) none

theorem agreement (a b : U) :
    execute module "sum" sumName a b (a.val*13+43) = (entry_sum a.val b.val >>= encode) ∧
    execute module "add" addName a b 30 = (entry_add a.val b.val >>= encode) := by
  constructor
  · rw [execute,sum_export,repeat_agrees]
    simp only [entry_sum,valid,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      f_sum,repeatSteps,Int.toNat_natCast,bind_pure,bind_assoc,enter]
  · rw [execute,add_export]
    simp only [entry_add,valid,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      f_add,bind_pure,bind_assoc,enter,check_bind,plus]
    split <;> rfl
end RepeatAgreement
