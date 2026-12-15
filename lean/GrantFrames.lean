import RemovalGate
namespace GrantFrames
open WasmDecode WasmExecution RemovalEffects
open WasmExpr (pack U)
open CheckedView (call const_run push)
open RankFrames (load)
open SetterFrames (tee keep write)
open TransferFrames (reply runPair)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def grant : Import := ([],[9],3)
def appendMember : Import := ([],[10],3)
def newGroup : Import := ([],[11],1)
def plus : Import := ([],[12],2)
def length : Import := ([118],[51],1)

structure Slots where
  entry : Nat
  append : Nat
  group : Nat
  len : Nat
  add : Option Nat

structure Bound (is : List Import) (q : Slots) : Prop where
  entry : is[q.entry]? = some grant
  append : is[q.append]? = some appendMember
  group : is[q.group]? = some newGroup
  len : is[q.len]? = some length
  add : ∀ j, q.add = some j → is[j]? = some plus

def caller (w : RemovalCallers.Slots) (q : Slots) :=
  RemovalCallers.withdraw {w with revoke := q.entry}
def entry (a r c : Nat) := Trace.request authorize [c,r] fun _ =>
  .request grant [a,r,c] fun _ => .result 2
def grantOps (p : Links) (q : Slots) : Ops :=
  [(32,0),(32,1),(16,p.rank),(66,2),(82,0),(69,0),(4,64),(32,0),(32,1),(32,2),
   (16,q.append),(26,0),(11,0),(66,2)]
def grantTrace (a r c : Nat) := Trace.request rank [a,r] fun i =>
  if i = 2 then .request appendMember [a,r,c] fun _ => .result 2 else .result 2

def groupOps (p : Links) (q : Slots) (ptr : Nat) :=
  (16,p.roles)::(34,1)::(16,q.len)::(66,pack 256)::(84,0)::
  RemovalFrames.guardOps p 2010 (RenounceFrames.make p.base ptr 13 ++
    [(32,1),(32,0),(16,p.append),(66,1),(16,p.put),(26,0),(66,2)])
def groupTrace (ptr r : Nat) := Trace.request roles [] fun xs =>
  .request length [xs] fun n => if n < pack 256 then
    RenounceFrames.vec ptr 13 fun k => .request push [xs,r] fun ys =>
      .request write [k,ys,1] fun _ => .result 2
  else TransferBranches.abort 2010

variable {is : List Import} {p : Links} {q : Slots} {w : RemovalCallers.Slots}
theorem caller_run (b : RemovalCallers.Bound is w) (h : Bound is q) (l : Locals)
    (r : IndexedFrames.symbol (l 1)) (a : l 0 &&& 255 = 77) (c : l 2 &&& 255 = 77) :
    run is 34 (caller w q) [] l = entry (l 0) (l 1) (l 2) := by
  let u := update l 3 (l 1 &&& 255)
  rw [caller,RemovalCallers.withdraw,RemovalCallers.addr_run is 27 _ _ _ a,
    AdminFrames.sym_run is 16 _ _ _ _ r,RemovalCallers.addr_run is 10 2 u _ c,
    entry,load is 10,load is 9,call b.authorize 8 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext _
  exact call h.entry 3 [(26,0),(66,2)] [l 2,l 1,l 0] u rfl

theorem grant_run (b : Linked is p) (h : Bound is q) (l : Locals) :
    run is 14 (grantOps p q) [] l = grantTrace (l 0) (l 1) (l 2) := by
  rw [grantOps,load is 13,load is 12,call b.rank 11 _ _ _ rfl,grantTrace]
  apply congrArg (Trace.request _ _)
  funext i
  refine Eq.trans (b := if (if (if i = 2 then 0 else 1 : Nat) = 0 then 1 else 0 : Nat) = 0
    then Trace.result 2 else run is 4 [(16,q.append),(26,0),(66,2)] [l 2,l 1,l 0] l) ?_ ?_
  · rfl
  by_cases eq : i = 2
  · simp only [eq,↓reduceIte,show ¬(1:Nat) = 0 by decide]
    exact call h.append 3 _ _ _ rfl
  · simp [eq]

theorem lt_step (is : List Import) (f n : Nat) (t : Ops) (l : Locals) :
    run is (f+2) ((66,pack 256)::(84,0)::t) [n] l =
      run is f t [if n < pack 256 then 1 else 0] l := rfl

theorem group_run (b : Linked is p) (h : Bound is q) (ptr : Nat) (l : Locals) :
    run is 20 (groupOps p q ptr) [] l = groupTrace ptr (l 0) := by
  rw [groupOps,call b.roles 19 _ _ _ rfl,groupTrace]
  apply congrArg (Trace.request _ _)
  funext xs
  rw [tee is 18,call h.len 17 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext n
  rw [lt_step is 15,RemovalFrames.guard_run b 10,RenounceFrames.make_run b.base 8]
  by_cases lt : n < pack 256
  · simp only [lt,↓reduceIte,show ¬(1:Nat) = 0 by decide]
    apply congrArg (RenounceFrames.vec _ _)
    funext k
    refine Eq.trans (keep b.base.base.2.1 5 _ [l 0,xs] [k] (update l 1 xs) rfl) ?_
    apply congrArg (Trace.request _ _)
    funext ys
    exact call b.put 3 [(26,0),(66,2)] [1,ys,k] _ rfl
  · simp [lt]

def plusOps : Ops :=
  [(32,0),(66,32),(136,0),(32,1),(66,32),(136,0)] ++ WasmExpr.arithmeticOps .add 2
theorem plus_run (is : List Import) (f : Nat) (l : Locals) :
    run is (f+17) plusOps [] l =
      reply (WasmExpr.checkedWord .add (l 0 >>> 32) (l 1 >>> 32)) := by
  let x := ((l 0 >>> 32) + (l 1 >>> 32)) % 2^64
  refine Eq.trans (b := if (if x > 4294967295 then 1 else 0 : Nat) = 0 then
    Trace.result ((x <<< 32) % 2^64 ||| 4) else .trap) ?_ ?_
  · rfl
  change _ = reply (WasmExpr.box x)
  unfold WasmExpr.box
  split <;> rfl

theorem addition (leaf : ExportSlice.Leaf) (arity : leaf.arity = 2)
    (body : leaf.code = WasmExpr.helperBody .add) (a b : U) :
    runPair leaf (pack a.val) (pack b.val) =
      reply (WasmExpr.encoded (WasmExpr.arith .add a b)) := by
  rw [← WasmExpr.checked_correct,TransferFrames.pair_body leaf arity plusOps body,plus_run _ 2]
  change reply (WasmExpr.checkedWord .add (pack a.val >>> 32) (pack b.val >>> 32)) = _
  rw [WasmExpr.unpack,WasmExpr.unpack]

theorem group_done (ptr r : Nat) : RankFrames.Ends (groupTrace ptr r) := by
  unfold groupTrace
  iterate 2 (apply Terminates.request; intro _ _)
  split
  · unfold RenounceFrames.vec
    iterate 5 (apply Terminates.request; intro _ _)
    exact .result
  · exact .request fun _ _ => .trap
end GrantFrames
