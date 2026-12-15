import BalanceHook
import SupplyHookRuntime
import SupplyHookFrames
import IdBalance
namespace BalanceMath
open WasmExecution WasmDecode
open SupplyHook (wide thin widen narrow sign arithmetic sub add le leOps)
open WideCompare (saved)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Same numeric imports as SupplyLimit, in a different directory.
def imports : List Import := SupplyHook.imports.take 14 ++
  [RenounceFrames.lookup,EmptySeeds.itemFn,EmptySeeds.lengthFn,SupplyHook.join2,sub,add,
   AssetCall.invokeFn,([100],[48],3),([118],[100],2),([118],[50],2),RenounceFrames.remove] ++
  SupplyHook.imports.drop 23
def holding : Import := ([],[83],2)
def slots : List Import := imports ++ List.replicate 5 ([],[],0) ++ [SupplyHook.limit,holding] ++
  List.replicate 44 ([],[],0) ++ [RankFrames.triple,wide,thin]
def wideOps : Ops := [(32,0),(34,1),(66,255),(131,0),(66,11),(81,0),(4,126),
  (32,1),(66,2),(124,0),(5,0),(32,1),(16,28),(34,2),(66,63),(135,0),(32,2),(66,63),
  (135,0),(32,2),(32,1),(16,29),(16,30),(11,0)]
def narrowOps : Ops := [(32,0),(34,1),(66,255),(131,0),(66,13),(81,0),(4,126),
  (32,1),(66,2),(125,0),(5,0),(32,1),(16,31),(33,2)] ++
  SupplyHook.checkHigh 32 ++ SupplyHook.checkHigh 33 ++ [(32,2),(32,1),(16,34),(16,17),(11,0)]
structure Image where
  up : Body
  down : Body
  key : CheckedRole.Helper
def decode (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  guard (d.imports == imports &&
    d.exports.lookup "get_max_balance".toUTF8.toList == some 40 &&
    d.exports.lookup "get_id_balance".toUTF8.toList == some 41)
  let up ← d.lookup 87
  let down ← d.lookup 88
  let key ← RemovalImage.helper d 86 3
  guard (up.arity == 1 && down.arity == 1)
  return ⟨up.code,down.code,key⟩
def accepts (i : Image) :=
  i.up == (2,wideOps ++ [(11,0)]) && i.down == (2,narrowOps ++ [(11,0)]) &&
    WasmKeyMemory.check i.key.imports 3 i.key.body == some i.key.ptr
def helper (b : Body) (x : Nat) := run imports 40 b.2.dropLast [] (CheckedRole.localArgs [x])
theorem helpers {i : Image} (ok : accepts i = true) :
    WasmKeyMemory.check i.key.imports 3 i.key.body = some i.key.ptr ∧ (∀ x, helper i.up x = widen x) ∧
      (∀ x, helper i.down x = narrow x) := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨up,down⟩,valid⟩ := ok
  rw [up,down]
  refine ⟨valid,fun x => ?_,fun x => ?_⟩
  · exact Eq.trans (b := SupplyHook.wideBranch x) rfl (SupplyHook.wide_eq x)
  · exact Eq.trans (b := SupplyHook.narrowBranch x) rfl (SupplyHook.narrow_eq x)
theorem math_run {j : Nat} {fn : Import} (link : slots[j]? = some fn) (arity : fn.2.2 = 2)
    (f x y : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    run slots (f+5) ((16,87)::(32,y)::(16,87)::(16,j)::(16,88)::tail) (x::s) l =
      arithmetic fn x (l y) fun r => run slots f tail (r::s) l :=
  SupplyHook.arithmetic_run (up := 87) (down := 88) (by decide +kernel) (by decide +kernel)
    link arity f x y tail s l
def save : Ops := [(66,1),(16,4),(26,0),(66,2)]
def debitTail : Ops := [(66,IdBalance.key),(32,0),(32,1),(16,86),(32,3),(16,87),
  (32,2),(16,87),(16,18),(16,88)] ++ save
def debitOps := (32,0)::(32,1)::(16,41)::(33,3)::(32,2)::(32,3)::leOps 4 392 debitTail
structure Debit where
  math : Image
  code : Body
def debitImage (idx : Nat) (bs md : Bytes) : Option Debit := do
  let i ← decode bs md
  let d ← ExportSlice.directory md bs
  let f ← d.lookup (d.imports.length + idx)
  guard (f.arity == 3)
  return ⟨i,f.code⟩
def validDebit (d : Debit) := accepts d.math && d.code == (3,debitOps ++ [(11,0)])
def debit (d : Debit) (a b w : Nat) :=
  run slots 39 d.code.2.dropLast [] (CheckedRole.localArgs [a,b,w])
def write (k z : Nat) := Trace.request SetterFrames.write [k,z,1] fun _ => .result 2
def decrease (a b w n : Nat) := Trace.request RankFrames.triple [IdBalance.key,a,b] fun k =>
  arithmetic sub n w (write k)
def requests (a b w : Nat) := Trace.request holding [a,b] fun n => le w n 392 (decrease a b w n)
theorem save_run (f k z : Nat) (l : Locals) : run slots (f+5) save [z,k] l = write k z := by
  rw [save,CheckedView.const_run _ (f+4),CheckedView.call (is := slots) (i := 4)
    (fn := SetterFrames.write) (by decide +kernel) (f+3) _ [1,z,k] _ rfl]
  rfl
theorem decrease_run (f : Nat) (l : Locals) :
    run slots (f+15) debitTail [] l = decrease (l 0) (l 1) (l 2) (l 3) := by
  simp only [debitTail,List.cons_append,List.nil_append]
  rw [CheckedView.const_run _ (f+14),RankFrames.load _ (f+13),RankFrames.load _ (f+12),
    CheckedView.call (is := slots) (i := 86) (fn := RankFrames.triple) (by decide +kernel)
      (f+11) _ [l 1,l 0,IdBalance.key] _ rfl,decrease]
  apply congrArg (Trace.request _ _)
  funext k
  rw [RankFrames.load _ (f+10),math_run (j := 18) (fn := sub) rfl rfl (f+5)]
  simp only [save_run]
theorem guarded (a b w n : Nat) (l : Locals) (ha : l 0 = a) (hb : l 1 = b) (hw : l 2 = w) :
    run slots 33 (leOps 4 392 debitTail) [n,w] (update l 3 n) = le w n 392 (decrease a b w n) := by
  refine SupplyHook.le_run (slots := slots) (by decide +kernel) (by decide +kernel)
    15 4 w n 392 debitTail (update l 3 n) (decrease a b w n) ?_
  intro k
  rw [show 15+3+k = (k+3)+15 by omega,decrease_run]
  subst a b w
  rfl
theorem debit_start (l : Locals) :
    run slots 39 debitOps [] l = requests (l 0) (l 1) (l 2) := by
  rw [debitOps,RankFrames.load _ 38,RankFrames.load _ 37,requests,
    CheckedView.call (is := slots) (i := 41) (fn := holding) (by decide +kernel)
      36 _ [l 1,l 0] l rfl]
  apply congrArg (Trace.request _ _)
  funext n
  have load (f : Nat) (tail : Ops) :
      run slots (f+3) ((33,3)::(32,2)::(32,3)::tail) [n] l =
        run slots f tail [n,l 2] (update l 3 n) := rfl
  rw [load 33]
  exact guarded _ _ _ _ l rfl rfl rfl
theorem debit_run {d : Debit} (ok : validDebit d = true) (a b w : Nat) :
    debit d a b w = requests a b w := by
  have body := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp ok).2
  simp only [debit,body,List.dropLast_concat]
  exact debit_start (CheckedRole.localArgs [a,b,w])
theorem debit_ends {d : Debit} (ok : validDebit d = true) (a b w : Nat) :
    RankFrames.Ends (debit d a b w) := by
  rw [debit_run ok]
  exact .request fun n _ => SupplyHook.leEnds w n 392
    (.request fun k _ => SupplyHook.arithmeticEnds sub n w (write k) fun _ => .request fun _ _ => .result)
end BalanceMath
