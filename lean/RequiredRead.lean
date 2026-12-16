import TransferBranches

namespace RequiredRead
open WasmExecution WasmDecode WasmStorage
open CheckedView (call const_run)
open TransferBranches (guardOps guard_run abort)
open MemberFrames (errorWord setLocal)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- The key is already on the stack. Keep the local slots explicit:
-- later reads must not overwrite values needed by the continuation.
structure Read where
  key : Nat
  value : Nat
  dest : Nat
  cls : Nat
  tag : Nat
  missing : Nat

def branch (p : RenounceFrames.Links) (r : Read) (tail : Ops) :=
  [(167,0),(4,126),(32,r.key),(66,r.cls),(16,p.get)] ++
  (guardOps r.value r.tag ++
    ([(5,0),(66,errorWord r.missing),(16,p.abort),(0,0),(11,0),(33,r.dest)] ++ tail))

def ops (p : RenounceFrames.Links) (r : Read) (tail : Ops) :=
  (34,r.key)::(66,r.cls)::(16,p.has)::branch p r tail

def requests (r : Read) (k : Nat) (next : Nat → Trace) :=
  Trace.request hasKey [k,r.cls] fun b =>
    if b%2^32 = 0 then abort r.missing else
      .request fetch [k,r.cls] fun w => if w &&& 255 = r.tag then next w else .trap

def locals (r : Read) (l : Locals) (k w : Nat) :=
  update (update (update l r.key k) r.value w) r.dest w

-- A required value used directly as a call target remains on the stack.
def stackedBranch (p : RenounceFrames.Links) (r : Read) (tail : Ops) :=
  [(167,0),(4,126),(32,r.key),(66,r.cls),(16,p.get)] ++
    (guardOps r.value r.tag ++ [(5,0),(66,errorWord r.missing),(16,p.abort),(0,0),(11,0)]) ++ tail
def stacked (p : RenounceFrames.Links) (r : Read) (tail : Ops) :=
  (34,r.key)::(66,r.cls)::(16,p.has)::stackedBranch p r tail
theorem stacked_step (is : List Import) (p : RenounceFrames.Links) (r : Read)
    (tail : Ops) (l : Locals) (b f : Nat) :
    run is (f+4) (stackedBranch p r tail) [b] l =
      if b%2^32 = 0 then run is (f+1) ((16,p.abort)::(0,0)::tail) [errorWord r.missing] l
      else run is f ((16,p.get)::(guardOps r.value r.tag ++ tail)) [r.cls,l r.key] l := rfl
theorem stacked_run {is : List Import} {p : RenounceFrames.Links} (h : RenounceFrames.Linked is p)
    (r : Read) (tail : Ops) (l : Locals) (k f : Nat) :
    run is (f+15) (stacked p r tail) [k] l =
      requests r k fun w => run is f tail [w] (update (update l r.key k) r.value w) := by
  rw [stacked,SetterFrames.tee is (f+14),const_run is (f+13),
    call h.base.2.2.1 (f+12) _ _ _ rfl,requests]
  apply congrArg (Trace.request _ _)
  funext b
  rw [stacked_step is p r tail _ _ (f+8),call h.abort (f+8) _ _ _ rfl,
    call h.base.2.2.2 (f+7) _ _ _ rfl,show update l r.key k r.key = k by simp [update]]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext w
  exact guard_run is f r.value r.tag w tail _

theorem step (is : List Import) (p : RenounceFrames.Links) (r : Read)
    (tail : Ops) (l : Locals) (b f : Nat) :
    run is (f+4) (branch p r tail) [b] l =
      if b%2^32 = 0 then
        run is (f+1) ((16,p.abort)::(0,0)::(33,r.dest)::tail) [errorWord r.missing] l
      else run is f ((16,p.get)::(guardOps r.value r.tag ++ (33,r.dest)::tail)) [r.cls,l r.key] l :=
  rfl

theorem runLinked {is : List Import} {p : RenounceFrames.Links}
    (has : is[p.has]? = some hasKey) (get : is[p.get]? = some fetch)
    (fail : is[p.abort]? = some MemberFrames.fail)
    (r : Read) (tail : Ops) (l : Locals) (k f : Nat) :
    run is (f+16) (ops p r tail) [k] l =
      requests r k fun w => run is f tail [] (locals r l k w) := by
  rw [ops,SetterFrames.tee is (f+15),const_run is (f+14),call has (f+13) _ _ _ rfl,
      requests]
  apply congrArg (Trace.request _ _)
  funext b
  rw [step is p r _ _ _ (f+9),call fail (f+9) _ _ _ rfl,call get (f+8) _ _ _ rfl,
      show update l r.key k r.key = k by simp [update]]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext w
  rw [guard_run is (f+1),setLocal is f]
  rfl

theorem runs {is : List Import} {p : RenounceFrames.Links} (h : RenounceFrames.Linked is p)
    (r : Read) (tail : Ops) (l : Locals) (k f : Nat) :
    run is (f+16) (ops p r tail) [k] l =
      requests r k fun w => run is f tail [] (locals r l k w) :=
  runLinked h.base.2.2.1 h.base.2.2.2 h.abort r tail l k f

theorem ends (r : Read) (k : Nat) (next : Nat → Trace)
    (done : ∀ w, RankFrames.Ends (next w)) : RankFrames.Ends (requests r k next) := by
  unfold requests
  apply Terminates.request
  intro b _
  split
  · exact .request fun _ _ => .trap
  apply Terminates.request
  intro w _
  split
  · exact done w
  · exact .trap
end RequiredRead
