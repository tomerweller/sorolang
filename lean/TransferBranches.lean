import TransferImage
namespace TransferBranches
open WasmDecode WasmExecution WasmStorage
open WasmExpr (pack shortSymbol)
open RenounceFrames (make make_run vec lookup ledger remove)
open CheckedView (call const_run)
open SetterFrames (keep drop_run write)
open MemberFrames (errorWord newMap setLocal)
open RankFrames (load)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def cmp : Import := ([120],[48],2)
def maximum : Import := ([120],[56],0)
def address := shortSymbol "address"
structure Links extends base : RenounceFrames.Links where
  compare : Nat
  maxLive : Nat
  sub : Nat
  add : Nat
  put : Nat
  extend : Nat

structure Linked (is : List Import) (p : Links) (sub : Import) : Prop where
  base : RenounceFrames.Linked is p.base
  compare : is[p.compare]? = some cmp
  maxLive : is[p.maxLive]? = some maximum
  subtract : is[p.sub]? = some sub
  arity : sub.2.2 = 2
  add : is[p.add]? = some MemberFrames.insert
  put : is[p.put]? = some write
  extend : is[p.extend]? = some IndexedFrames.ttl

def abort (n : Nat) := Trace.request MemberFrames.fail [errorWord n] fun _ => .trap
def deleteOps (p : Links) (ptr : Nat) := make p.base ptr 12 ++
  [(66,0),(16,p.del),(26,0),(66,2)]
def matchOps (p : Links) (ptr : Nat) :=
  [(66,0),(81,0),(69,0),(4,64),(66,errorWord 2202),(16,p.abort),(0,0),(11,0)] ++ deleteOps p ptr
def guardOps (j tag : Nat) : Ops :=
  [(34,j),(66,255),(131,0),(66,tag),(82,0),(4,64),(0,0),(11,0),(32,j)]
def accountOps (p : Links) (ptr : Nat) :=
  [(34,3),(66,address),(16,p.field)] ++ (guardOps 4 77 ++
    ((32,0)::(16,p.compare)::matchOps p ptr))
def required (p : Links) (tail : Ops) :=
  [(167,0),(4,126),(32,1),(66,0),(16,p.get)] ++ (guardOps 2 76 ++
    ([(5,0),(66,errorWord 2200),(16,p.abort),(0,0),(11,0)] ++ tail))
def cancelOps (p : Links) (ptr : Nat) := make p.base ptr 12 ++
  ((34,1)::(66,0)::(16,p.has)::required p (accountOps p ptr))

def deleted (ptr : Nat) := vec ptr 12 fun k => .request remove [k,0] fun _ => .result 2
def account (ptr next m : Nat) := Trace.request lookup [m,address] fun a =>
  if a &&& 255 = 77 then .request cmp [a,next] fun b =>
    if b = 0 then deleted ptr else abort 2202
  else .trap
def cancel (ptr next : Nat) := vec ptr 12 fun k =>
  .request hasKey [k,0] fun b => if b%2^32 = 0 then abort 2200 else
    .request fetch [k,0] fun m => if m &&& 255 = 76 then account ptr next m else .trap

variable {is : List Import} {p : Links} {sub : Import}
theorem guard_run (is : List Import) (f j tag w : Nat) (tail : Ops) (l : Locals) :
    run is (f+7) (guardOps j tag ++ tail) [w] l =
      if w &&& 255 = tag then run is f tail [w] (update l j w) else .trap := by
  refine Eq.trans (b := if (if w &&& 255 = tag then 0 else 1 : Nat) = 0 then
    run is f tail [update l j w j] (update l j w) else .trap) ?_ ?_
  · rfl
  rw [show update l j w j = w by simp [update]]
  by_cases t : w &&& 255 = tag <;> simp [t]

theorem delete_run (h : Linked is p sub) (ptr : Nat) (l : Locals) :
    run is 10 (deleteOps p ptr) [] l = deleted ptr := by
  rw [deleteOps,make_run h.base 5,deleted]
  apply congrArg (vec _ _)
  funext k
  exact call h.base.del 3 [(26,0),(66,2)] [0,k] l rfl

theorem match_step (is : List Import) (p : Links) (f b : Nat) (tail : Ops) (l : Locals) :
    run is (f+5) ([(66,0),(81,0),(69,0),(4,64),(66,errorWord 2202),(16,p.abort),(0,0),(11,0)] ++ tail)
      [b] l = if (if (if b = 0 then 1 else 0 : Nat) = 0 then 1 else 0 : Nat) = 0 then
        run is (f+1) tail [] l else run is f ((16,p.abort)::(0,0)::tail) [errorWord 2202] l := rfl

theorem match_run (h : Linked is p sub) (ptr b : Nat) (l : Locals) :
    run is 14 (matchOps p ptr) [b] l = if b = 0 then deleted ptr else abort 2202 := by
  rw [matchOps,match_step is p 9,delete_run h,call h.base.abort 8 _ _ _ rfl]
  by_cases eq : b = 0 <;> simp [eq] <;> rfl

theorem account_run (h : Linked is p sub) (ptr m : Nat) (l : Locals) :
    run is 26 (accountOps p ptr) [m] l = account ptr (l 0) m := by
  simp only [accountOps,List.cons_append,List.nil_append,account]
  rw [SetterFrames.tee is 25,const_run is 24,call h.base.field 23 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext a
  rw [guard_run is 16,load is 15,call h.compare 14 _ _ _ rfl]
  simp only [match_run h]
  rfl

theorem required_step (is : List Import) (p : Links) (f b : Nat) (tail : Ops) (l : Locals) :
    run is (f+4) (required p tail) [b] l = if b%2^32 = 0 then
      run is (f+1) ((16,p.abort)::(0,0)::tail) [errorWord 2200] l else
      run is f ((16,p.get)::(guardOps 2 76 ++ tail)) [0,l 1] l := rfl

theorem cancel_run (h : Linked is p sub) (ptr : Nat) (l : Locals) :
    run is 46 (cancelOps p ptr) [] l = cancel ptr (l 0) := by
  rw [cancelOps,make_run h.base 41,cancel]
  apply congrArg (vec _ _)
  funext k
  rw [RenounceFrames.probe_run h.base 38]
  apply congrArg (Trace.request _ _)
  funext b
  rw [required_step is p 34,call h.base.abort 34 _ _ _ rfl,call h.base.base.2.2.2 33 _ _ _ rfl]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext m
  rw [guard_run is 26,account_run h]
  rfl

def renewOps (p : Links) (ptr : Nat) := make p.base ptr 12 ++
  [(66,0),(32,2),(32,2),(16,p.extend),(26,0),(66,2)]
def saveOps (p : Links) (ptr field : Nat) := make p.base ptr 12 ++
  ([(16,p.map),(66,address),(32,0),(16,p.add),(66,pack field),(66,pack 17),(16,p.sym),
    (32,1),(16,p.add),(66,0),(16,p.put),(26,0)] ++ renewOps p ptr)
def updateOps (p : Links) (ptr field : Nat) :=
  [(32,1),(16,p.now),(16,p.sub),(33,2)] ++ saveOps p ptr field
def checkOps (p : Links) (tail : Ops) :=
  [(80,0),(4,64),(66,errorWord 2201),(16,p.abort),(0,0),(11,0)] ++ tail
def lower : Ops := [(90,0),(173,0)]
def bounds (p : Links) : Ops :=
  [(88,0),(4,126),(32,1),(16,p.now),(90,0),(173,0),(5,0),(66,0),(11,0)]
def nominateOps (p : Links) (ptr field : Nat) :=
  (32,1)::(16,p.maxLive)::(bounds p ++ checkOps p (updateOps p ptr field))

def renewed (ptr ttl : Nat) := vec ptr 12 fun k =>
  .request IndexedFrames.ttl [k,0,ttl,ttl] fun _ => .result 2
def saved (ptr field next w ttl : Nat) := vec ptr 12 fun k =>
  .request newMap [] fun m => .request MemberFrames.insert [m,address,next] fun partialMap =>
    .request CountFrames.fromBytes [pack field,pack 17] fun key =>
    .request MemberFrames.insert [partialMap,key,w] fun record =>
    .request write [k,record,0] fun _ => renewed ptr ttl
def updated (sub : Import) (ptr field next w : Nat) := Trace.request ledger [] fun now =>
  .request sub [w,now] (saved ptr field next w)
def nominate (sub : Import) (ptr field next w : Nat) := Trace.request maximum [] fun last =>
  if w ≤ last then .request ledger [] fun n =>
    if w ≥ n then updated sub ptr field next w else abort 2201
  else abort 2201

theorem renew_run (h : Linked is p sub) (ptr : Nat) (l : Locals) :
    run is 12 (renewOps p ptr) [] l = renewed ptr (l 2) := by
  rw [renewOps,make_run h.base 7,renewed]
  apply congrArg (vec _ _)
  funext k
  exact call h.extend 3 [(26,0),(66,2)] [l 2,l 2,0,k] l rfl

theorem save_run (h : Linked is p sub) (ptr field : Nat) (l : Locals) :
    run is 29 (saveOps p ptr field) [] l = saved ptr field (l 0) (l 1) (l 2) := by
  rw [saveOps,make_run h.base 24,saved]
  apply congrArg (vec _ _)
  funext k
  simp only [List.cons_append,List.nil_append]
  refine Eq.trans (keep h.base.map 23 _ [] [k] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext m
  rw [const_run is 22,load is 21]
  refine Eq.trans (keep h.add 20 _ [l 0,address,m] [k] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext half
  rw [const_run is 19,const_run is 18,GroupFrames.symbol_call h.base.sym 17]
  apply congrArg (Trace.request _ _)
  funext key
  rw [load is 16]
  refine Eq.trans (keep h.add 15 _ [l 1,key,half] [k] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext record
  rw [const_run is 14,call h.put 13 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  rw [drop_run is 12,renew_run h]

theorem update_run (h : Linked is p sub) (ptr field : Nat) (l : Locals) :
    run is 33 (updateOps p ptr field) [] l = updated sub ptr field (l 0) (l 1) := by
  simp only [updateOps,List.cons_append,List.nil_append,updated]
  rw [load is 32]
  refine Eq.trans (keep h.base.now 31 _ [] [l 1] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext now
  rw [call h.subtract 30 _ [_,_] _ h.arity]
  apply congrArg (Trace.request _ _)
  funext ttl
  rw [setLocal is 29,save_run h]
  rfl

theorem check_step (is : List Import) (p : Links) (f b : Nat) (tail : Ops) (l : Locals) :
    run is (f+3) (checkOps p tail) [b] l = if (if b = 0 then 1 else 0 : Nat) = 0 then
      run is (f+1) tail [] l else run is f ((16,p.abort)::(0,0)::tail) [errorWord 2201] l := rfl

theorem check_run (h : Linked is p sub) (ptr field b : Nat) (l : Locals) :
    run is 35 (checkOps p (updateOps p ptr field)) [b] l =
      if b = 0 then abort 2201 else updated sub ptr field (l 0) (l 1) := by
  rw [check_step is p 32,update_run h,call h.base.abort 31 _ _ _ rfl]
  by_cases e : b = 0 <;> simp [e] <;> rfl

theorem high (is : List Import) (p : Links) (f last : Nat) (tail : Ops) (l : Locals) :
    run is (f+3) (bounds p ++ tail) [last,l 1] l =
      if l 1 ≤ last then run is f ((16,p.now)::(lower ++ tail)) [l 1] l
      else run is f tail [0] l := by
  refine Eq.trans (b := if (if l 1 ≤ last then 1 else 0 : Nat) = 0 then
    run is f tail [0] l else run is f ((16,p.now)::(lower ++ tail)) [l 1] l) ?_ ?_
  · rfl
  by_cases e : l 1 ≤ last <;> simp [e]

theorem low (is : List Import) (f n : Nat) (tail : Ops) (l : Locals) :
    run is (f+2) (lower ++ tail) [n,l 1] l =
      run is f tail [(if l 1 ≥ n then 1 else 0)%2^32] l := rfl

theorem nominate_run (h : Linked is p sub) (ptr field : Nat) (l : Locals) :
    run is 43 (nominateOps p ptr field) [] l = nominate sub ptr field (l 0) (l 1) := by
  rw [nominateOps,load is 42,nominate]
  refine Eq.trans (keep h.maxLive 41 _ [] [l 1] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext last
  rw [high is p 38]
  split
  · refine Eq.trans (keep h.base.now 37 _ [] [l 1] l rfl) ?_
    apply congrArg (Trace.request _ _)
    funext n
    rw [low is 35,check_run h]
    by_cases e : l 1 ≥ n <;> simp [e]
  · rw [check_step is p 35]
    simp only [↓reduceIte,show ¬(1:Nat) = 0 by decide]
    rw [call h.base.abort 34 _ _ _ rfl]
    rfl

theorem ends (sub : Import) (ptr field next w : Nat) :
    RankFrames.Ends (cancel ptr next) ∧ RankFrames.Ends (nominate sub ptr field next w) := by
  have err (n : Nat) : RankFrames.Ends (abort n) := .request fun _ _ => .trap
  constructor
  · unfold cancel vec
    iterate 4 (apply Terminates.request; intro z _)
    split
    · exact err _
    apply Terminates.request
    intro m _
    split
    · unfold account
      apply Terminates.request
      intro a _
      split
      · apply Terminates.request
        intro b _
        split
        · unfold deleted vec
          iterate 4 (apply Terminates.request; intro z _)
          exact .result
        · exact err _
      · exact .trap
    · exact .trap
  · unfold nominate
    apply Terminates.request
    intro last _
    split
    · apply Terminates.request
      intro n _
      split
      · unfold updated saved renewed vec
        iterate 14 (apply Terminates.request; intro z _)
        exact .result
      · exact err _
    · exact err _
end TransferBranches
