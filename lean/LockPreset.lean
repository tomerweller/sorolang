import LockSave
import PeriodWrite
import ScopedBatch
namespace LockPreset
open WasmDecode WasmExecution
open WasmExpr (pack)
open LockSave (frame slots effect)
open ScopedBatch (tag guard_run)
open ListedWrite (gate)
open SupplyPreset (probe)
open EmptySeeds (lengthFn)
open Nonnegative (denied guardOps)
open RankFrames (Ends)
set_option maxRecDepth 16384
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
structure Image where
  setter : PresetMark.Image
  main : Body
  aux : CheckedRole.Helper
def decode (g j : Nat) (bs md : Bytes) : Option Image := do
  let dir ← ExportSlice.directory md bs
  let setter ← PeriodWrite.decode g bs md
  let main ← dir.lookup (← dir.exports.lookup "preset_locks".toUTF8.toList)
  let aux ← RemovalImage.helper dir 86 3
  guard (dir.imports == LockMath.imports && main.arity == 4 && setter.g == 57 &&
    dir.imports.length+j == 41 && dir.exports.lookup "is_preset_completed".toUTF8.toList == some 39 &&
    RenounceImage.literal dir.data 35 12 "total_locked" &&
    RenounceImage.literal dir.data 47 13 "LockedDetails" &&
    RenounceImage.literal dir.data 92 19 "lockup_state_preset" &&
    111 ≤ aux.ptr && 111 ≤ setter.shared.pair.ptr)
  return ⟨setter,main.code,aux⟩
def size := (32,2)::(16,17)::(66,pack 512)::(88,0)::(guardOps 1 389 ++ LockFold.entryOps LockSave.ops)
def query := (32,0)::(16,39)::(80,0)::(guardOps 1 395 ++ size)
def ops := tag 0 77 ++ (tag 1 77 ++ (tag 2 75 ++ (tag 3 77 ++
  (32,3)::(16,57)::(26,0)::query)))
def accepts (i : Image) := PeriodWrite.accepts i.setter &&
  WasmKeyMemory.check i.aux.imports 3 i.aux.body == some i.aux.ptr &&
  i.main == (6,ops ++ [(11,0)])
def checked (v : Nat) (k : Nat → Trace) := Trace.request lengthFn [v] fun len =>
  if len ≤ pack 512 then .request lengthFn [v] k else denied 389
def requests (a v x : Nat) (k : Nat → Trace) := Trace.request gate [x] fun _ =>
  .request probe [a] fun t => if t = 0 then checked v k else denied 395
def trace (i : Image) (a b v x n : Nat) :=
  frame (n*23+92) i.main.2.dropLast [] (CheckedRole.localArgs [a,b,v,x])
theorem size_run (f : Nat) (l : Locals) :
    frame (f+9) size [] l = .request lengthFn [l 2] fun len =>
      if len ≤ pack 512 then frame (f+3) (LockFold.entryOps LockSave.ops) [] l else denied 389 := by
  refine Eq.trans (b := Trace.request lengthFn [l 2] fun len =>
    if (if (if len ≤ pack 512 then 1 else 0 : Nat) = 0 then 1 else 0 : Nat) = 0 then
      frame (f+3) (LockFold.entryOps LockSave.ops) [] l else denied 389) ?_ ?_
  · rfl
  apply congrArg (Trace.request _ _)
  funext len
  by_cases h : len ≤ pack 512 <;> simp [h]
theorem query_run (f : Nat) (l : Locals) :
    frame (f+8) query [] l = .request probe [l 0] fun t =>
      if t = 0 then frame (f+3) size [] l else denied 395 := by
  refine Eq.trans (b := Trace.request probe [l 0] fun t =>
    if (if (if t = 0 then 1 else 0 : Nat) = 0 then 1 else 0 : Nat) = 0 then
      frame (f+3) size [] l else denied 395) ?_ ?_
  · rfl
  apply congrArg (Trace.request _ _)
  funext t
  by_cases h : t = 0 <;> simp [h]
theorem entry_run (f : Nat) (l : Locals) (a : l 0 &&& 255 = 77) (b : l 1 &&& 255 = 77)
    (v : l 2 &&& 255 = 75) (x : l 3 &&& 255 = 77) :
    frame (f+27) ops [] l = .request gate [l 3] fun _ => frame f query [] l := by
  rw [frame,ops,guard_run _ (f+20) 0 77 _ l a,guard_run _ (f+14) 1 77 _ l b,
    guard_run _ (f+8) 2 75 _ l v,guard_run _ (f+2) 3 77 _ l x]
  rfl
theorem sound {i : Image} (ok : accepts i = true) (a b v x n : Nat)
    (ha : a &&& 255 = 77) (hb : b &&& 255 = 77) (hv : v &&& 255 = 75) (hx : x &&& 255 = 77)
    (bound : n < 2^32) :
    PeriodWrite.Runs i.setter a 4 x ∧
    WasmKeyMemory.check i.aux.imports 3 i.aux.body = some i.aux.ptr ∧
    ∃ k, trace i a b v x n = requests a v x k ∧
      k (pack n) = LockFold.walk LockFold.sumFn v (effect a b v) n 0 11 := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  let l := CheckedRole.localArgs [a,b,v,x]
  obtain ⟨k,init,loop⟩ := LockSave.fold_run l n bound
  refine ⟨PeriodWrite.sound ok.1.1 ha rfl hx,ok.1.2,k,?_,loop⟩
  simp only [trace,ok.2,List.dropLast_concat]
  rw [entry_run (n*23+65) l ha hb hv hx,requests]
  apply congrArg (Trace.request _ _)
  funext _
  rw [query_run (n*23+57)]
  apply congrArg (Trace.request _ _)
  funext t
  rw [size_run (n*23+51),checked]
  split
  · apply congrArg (Trace.request _ _)
    funext len
    rw [init]
    rfl
  · rfl
end LockPreset
