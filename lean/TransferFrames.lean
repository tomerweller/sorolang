import RenounceFrames
namespace TransferFrames
open WasmDecode WasmExecution
open WasmExpr (pack shortSymbol)
open CheckedView (call const_run)
open RankFrames (load)
open SetterFrames (keep drop_run event)
open MemberFrames (newMap)
open RenounceFrames (vec)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Links where
  cancel : Nat
  nominate : Nat
  empty : Nat
  append : Nat
  sym : Nat
  map : Nat
  add : Nat
  log : Nat

structure Linked (is : List Import) (p : Links) (cancel nominate : Import) : Prop where
  cancelLink : is[p.cancel]? = some cancel
  cancelArity : cancel.2.2 = 1
  nominateLink : is[p.nominate]? = some nominate
  nominateArity : nominate.2.2 = 2
  empty : is[p.empty]? = some CheckedView.vector
  append : is[p.append]? = some CheckedView.push
  sym : is[p.sym]? = some CountFrames.fromBytes
  map : is[p.map]? = some newMap
  add : is[p.add]? = some MemberFrames.insert
  log : is[p.log]? = some event

def field := shortSymbol "new_admin"
def send (p : Links) (topic deadline : Nat) : Ops :=
  [(16,p.empty),(66,pack topic),(66,pack 24),(16,p.sym),(16,p.append),(32,2),(16,p.append),
   (16,p.map),(66,field),(32,0),(16,p.add),(66,pack deadline),(66,pack 17),(16,p.sym),
   (32,1),(16,p.add),(16,p.log),(26,0),(66,2)]
def branch (p : Links) : Ops :=
  [(32,1),(66,4),(81,0),(4,126),(32,0),(16,p.cancel),(5,0),
   (32,0),(32,1),(16,p.nominate),(11,0),(26,0)]

def emitTrace (topic deadline old next w : Nat) := vec topic 24 fun v =>
  .request CheckedView.push [v,old] fun topics => .request newMap [] fun m =>
    .request MemberFrames.insert [m,field,next] fun half =>
    .request CountFrames.fromBytes [pack deadline,pack 17] fun key =>
    .request MemberFrames.insert [half,key,w] fun data =>
    .request event [topics,data] fun _ => .result 2

variable {is : List Import} {p : Links} {cancel nominate : Import}
theorem send_run (h : Linked is p cancel nominate) (f topic deadline : Nat) (l : Locals) :
    run is (f+20) (send p topic deadline) [] l = emitTrace topic deadline (l 2) (l 0) (l 1) := by
  unfold send emitTrace vec
  rw [call h.empty (f+19) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext v
  rw [const_run is (f+18),const_run is (f+17),GroupFrames.symbol_call h.sym (f+16)]
  apply congrArg (Trace.request _ _)
  funext t
  rw [call h.append (f+15) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext u
  rw [load is (f+14),call h.append (f+13) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext topics
  refine Eq.trans (keep h.map (f+12) _ [] [topics] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext m
  rw [const_run is (f+11),load is (f+10)]
  refine Eq.trans (keep h.add (f+9) _ [l 0,field,m] [topics] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext half
  rw [const_run is (f+8),const_run is (f+7),GroupFrames.symbol_call h.sym (f+6)]
  apply congrArg (Trace.request _ _)
  funext k
  rw [load is (f+5)]
  refine Eq.trans (keep h.add (f+4) _ [l 1,k,half] [topics] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext data
  exact call h.log (f+3) [(26,0),(66,2)] [data,topics] l rfl

theorem choose (is : List Import) (p : Links) (f : Nat) (l : Locals) (tail : Ops) :
    run is (f+6) (branch p ++ tail) [] l =
      if (if l 1 = 4 then 1 else 0 : Nat) = 0 then
        run is f ((16,p.nominate)::(26,0)::tail) [l 1,l 0] l else
        run is (f+1) ((16,p.cancel)::(26,0)::tail) [l 0] l := rfl

def requests (cancel nominate : Import) (topic deadline old next w : Nat) : Trace :=
  let k := fun _ : Nat => emitTrace topic deadline old next w
  if w = 4 then .request cancel [next] k else .request nominate [next,w] k

theorem runs (h : Linked is p cancel nominate) (topic deadline : Nat) (l : Locals) :
    run is 28 (branch p ++ send p topic deadline) [] l =
      requests cancel nominate topic deadline (l 2) (l 0) (l 1) := by
  rw [choose is p 22,call h.nominateLink 21 _ [_,_] _ h.nominateArity,
    call h.cancelLink 22 _ [_] _ h.cancelArity]
  simp only [drop_run is 20,drop_run is 21,send_run h 0,send_run h 1,requests]
  by_cases zero : l 1 = 4 <;> simp [zero]

theorem done (cancel nominate : Import) (topic deadline old next w : Nat) :
    RankFrames.Ends (requests cancel nominate topic deadline old next w) := by
  have eventDone : RankFrames.Ends (emitTrace topic deadline old next w) := by
    unfold emitTrace vec
    iterate 9 (apply Terminates.request; intro x _)
    exact .result
  unfold requests
  split <;> exact .request fun _ _ => eventDone

-- Nomination computes the TTL by calling checked u32 subtraction. Execute
-- its actual decoded frame and reuse the general arithmetic theorem.
def subtractOps : Ops :=
  [(32,0),(66,32),(136,0),(32,1),(66,32),(136,0)] ++ WasmExpr.arithmeticOps .sub 2

def reply : Option Nat → Trace
  | none => .trap
  | some w => .result w

theorem subtract_run (is : List Import) (f : Nat) (l : Locals) :
    run is (f+17) subtractOps [] l =
      reply (WasmExpr.checkedWord .sub (l 0 >>> 32) (l 1 >>> 32)) := by
  let x := sub64 (l 0 >>> 32) (l 1 >>> 32)
  refine Eq.trans (b := if (if x > 4294967295 then 1 else 0 : Nat) = 0 then
    Trace.result ((x <<< 32) % 2^64 ||| 4) else .trap) ?_ ?_
  · rfl
  change _ = reply (WasmExpr.box x)
  unfold WasmExpr.box
  split <;> rfl

def runPair (leaf : ExportSlice.Leaf) (a b : Nat) : Trace := Id.run do
  if leaf.arity != 2 then return .invalid
  let (11,0)::rev := leaf.code.2.reverse | return .invalid
  return run leaf.imports 19 rev.reverse [] (CheckedRole.localArgs [a,b])

theorem pair_body (leaf : ExportSlice.Leaf) (arity : leaf.arity = 2)
    (ops : Ops) (body : leaf.code = (1,ops ++ [(11,0)])) (a b : Nat) :
    runPair leaf a b = run leaf.imports 19 ops [] (CheckedRole.localArgs [a,b]) := by
  simp [runPair,arity,body]

theorem subtract (leaf : ExportSlice.Leaf) (arity : leaf.arity = 2)
    (body : leaf.code = WasmExpr.helperBody .sub)
    (a b : WasmExpr.U) :
    runPair leaf (pack a.val) (pack b.val) =
      reply (WasmExpr.encoded (WasmExpr.arith .sub a b)) := by
  rw [← WasmExpr.checked_correct,pair_body leaf arity subtractOps body,subtract_run _ 2]
  change reply (WasmExpr.checkedWord .sub (pack a.val >>> 32) (pack b.val >>> 32)) = _
  rw [WasmExpr.unpack,WasmExpr.unpack]
end TransferFrames
