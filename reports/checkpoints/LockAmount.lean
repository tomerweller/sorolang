import LockExpiry
import LockSubtract
import LockRuntime
import ScopedBatch
namespace LockAmount
open WasmDecode WasmExecution
open WasmExpr (pack)
open LockFold (walk iter)
open SingletonSeeds (module)
open EmptySeeds (lengthFn)
open LockMath (minusFn)
open LockSum (field)
open CountFrames (fromBytes)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
def details : Import := ([],[92],2)
def expired : Import := ([],[93],3)
def slots := LockMath.imports ++ List.replicate 5 ([],[],0) ++ [details] ++
  List.replicate 7 ([],[],0) ++ [expired] ++ List.replicate 42 ([],[],0) ++ [minusFn]
def layout : LockFold.Layout := ⟨5,9,10,46,by decide⟩
def loopOps : Ops := [(2,64),(3,64)] ++ iter layout ++ [(11,0),(11,0),(32,6)]
def setup : Ops := [(32,8),(33,5),(66,11),(33,6),(32,5),(16,17),(33,9),(66,pack 0),(33,7)]
def vectorOps : Ops := [(34,8),(66,255),(131,0),(66,75),(82,0),(4,64),(0,0),(11,0)]
def projections : Ops := [(34,2),(66,pack 35),(66,pack 12),(16,3),(16,13)] ++
  LockSum.amount ++ [(32,2),(66,LockDetails.locks),(16,13)] ++ vectorOps
def ops : Ops := ScopedBatch.tag 0 77 ++ ScopedBatch.tag 1 77 ++ [(32,0),(32,1),(16,38)] ++
  projections ++ setup ++ loopOps ++ [(16,89)]
structure Image where
  main : Body
  math : LockMath.Image
def decode (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let f ← d.lookup (← d.exports.lookup "get_locked_amount".toUTF8.toList)
  guard (f.arity == 2 && d.exports.lookup "get_locked_details".toUTF8.toList == some 38 &&
    RenounceImage.literal d.data 35 12 "total_locked")
  return ⟨f.code,← LockMath.decode bs md⟩
def accepts (i : Image) := LockMath.accepts i.math && i.main == (9,ops ++ [(11,0)])

-- A void block has its own operand stack. Save the outer operands, run
-- through the following local.get, then restore them below its result.
-- No local is read or changed by the remaining binary call.
def block (fuel : Nat) (xs : Ops) (s : List Nat) (l : Locals) : Trace := Id.run do
  let (2,64)::body := xs | return .invalid
  let some (inner,(32,j)::[(16,k)]) := splitLabel 0 [] body | return .invalid
  let code := (2,64)::(inner ++ [(11,0),(32,j)])
  return (frames (module slots) fuel [] code [] l).continueWith fun z =>
    run slots 2 [(16,k)] (z::s) l
def before (fuel : Nat) : Nat → Processor
  | 0 => block fuel
  | n+1 => transition slots (before fuel n)
def trace (i : Image) (n a b : Nat) :=
  before (n*23+8) 50 i.main.2.dropLast [] (CheckedRole.localArgs [a,b])
def minus (t z : Nat) := Trace.request minusFn [t,z] Trace.result
theorem restore (v n j a : Nat) (k : Nat → Trace) :
    (walk expired v Trace.result n j a).continueWith k = walk expired v k n j a := by
  induction n generalizing j a with
  | zero => rfl
  | succ n ih =>
    rw [walk,walk,Trace.continueWith]
    apply congrArg (Trace.request _ _)
    funext w
    split
    · simp only [Trace.continueWith,ih]
    · rfl
theorem block_run (n t : Nat) (l : Locals) (idx : l 7 = pack 0) (size : l 9 = pack n)
    (seed : l 6 = 11) (bound : n < 2^32) :
    block (n*23+8) (loopOps ++ [(16,89)]) [t] l = walk expired (l 5) (minus t) n 0 11 := by
  have init : block (n*23+8) (loopOps ++ [(16,89)]) [t] l =
      (LockFold.exec slots layout [(32,6)] (n*23+6) l).continueWith (minus t) := rfl
  have eq := LockFold.loop_run (is := slots) (p := layout) (fn := expired) rfl rfl rfl
    [(32,6)] 2 Trace.result (fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ => rfl)
    (l 5) n 0 n 11 l (Nat.zero_add _) bound trivial rfl seed idx size
  rw [init,eq,restore]
def after (n : Nat) := before (n*23+8)
def tailOps := setup ++ loopOps ++ [(16,89)]
def init (l : Locals) := update (update l 5 (l 8)) 6 11
def afterLen : Ops := [(33,9),(66,pack 0),(33,7)] ++ loopOps ++ [(16,89)]
theorem setup_run (n t : Nat) (l : Locals) (bound : n < 2^32) :
    ∃ k, after n 9 tailOps [t] l = .request lengthFn [l 8] k ∧
      k (pack n) = walk expired (l 8) (minus t) n 0 11 := by
  refine ⟨fun len => after n 3 afterLen [len,t] (init l),rfl,?_⟩
  exact block_run n t (update (update (init l) 9 (pack n)) 7 (pack 0)) rfl rfl rfl bound
def readVec (n t v : Nat) (l : Locals) := after n 15 (vectorOps ++ tailOps) [v,t] l
theorem vec_run (n t v : Nat) (l : Locals) (tag : v &&& 255 = 75) (bound : n < 2^32) :
    ∃ k, readVec n t v l = .request lengthFn [v] k ∧
      k (pack n) = walk expired v (minus t) n 0 11 := by
  change ∃ k, (if (if v &&& 255 = 75 then 0 else 1 : Nat) = 0 then
    after n 9 tailOps [t] (update l 8 v) else Trace.trap) = _ ∧ _
  rw [ite_eq_left tag,ite_eq_left rfl]
  exact setup_run n t (update l 8 v) bound
def amountOps : Ops := LockSum.amount ++ [(32,2),(66,LockDetails.locks),(16,13)] ++ vectorOps ++ tailOps
def readTotal (n t : Nat) (l : Locals) := after n 30 amountOps [t] l
theorem total_run (n t : Nat) (l : Locals) (tag : t &&& 255 = 11 ∨ t &&& 255 = 69) :
    readTotal n t l = .request field [l 2,LockDetails.locks] fun v =>
      readVec n t v (update (update l 3 t) 4 (t &&& 255)) := by
  refine Eq.trans (b := if ((if t &&& 255 = 11 then 0 else 1 : Nat) &&&
    (if t &&& 255 = 69 then 0 else 1 : Nat)) = 0 then
      Trace.request field [l 2,LockDetails.locks] fun v =>
        readVec n t v (update (update l 3 t) 4 (t &&& 255)) else .trap) ?_ ?_
  · rfl
  rcases tag with h|h <;> simp [h]
def requests (n : Nat) (l : Locals) := Trace.request details [l 0,l 1] fun d =>
  .request fromBytes [pack 35,pack 12] fun key =>
    .request field [d,key] fun t => readTotal n t (update l 2 d)
theorem guard_run (n f j : Nat) (rest : Ops) (l : Locals) (h : l j &&& 255 = 77) :
    after n (f+7) (ScopedBatch.tag j 77 ++ rest) [] l = after n (f+1) rest [] l := by
  refine Eq.trans (b := if (if l j &&& 255 = 77 then 0 else 1 : Nat) = 0 then
    after n (f+1) rest [] l else .trap) ?_ ?_
  · rfl
  rw [ite_eq_left h,ite_eq_left rfl]
theorem sound {i : Image} (ok : accepts i = true) (n a b : Nat) (ha : a &&& 255 = 77)
    (hb : b &&& 255 = 77) :
    LockMath.accepts i.math = true ∧ trace i n a b = requests n (CheckedRole.localArgs [a,b]) := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  refine ⟨ok.1,?_⟩
  let l := CheckedRole.localArgs [a,b]
  simp only [trace,ok.2,List.dropLast_concat]
  change after n 50 ops [] l = _
  simp only [ops,List.append_assoc]
  rw [guard_run n 43 0 _ l ha,guard_run n 37 1 _ l hb]
  rfl
end LockAmount
