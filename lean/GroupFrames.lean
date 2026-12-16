import CountFrames
namespace GroupFrames
open WasmDecode WasmExecution WasmStorage
open CheckedView (vector push call)
open CountFrames (fromBytes)
open WasmExpr (pack)
open IndexedFrames (ttl)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure Links extends CheckedView.Links where
  sym : Nat
  extend : Nat

structure Linked (is : List Import) (p : Links) : Prop where
  base : CheckedView.Linked is p.toLinks
  sym : is[p.sym]? = some fromBytes
  extend : is[p.extend]? = some ttl

def make (p : Links) (ptr : Nat) : Ops :=
  [(16,p.newVec),(66,pack ptr),(66,pack 13),(16,p.sym),(16,p.append)]
def probe (p : Links) (ptr j : Nat) := make p ptr ++ [(34,j),(66,1),(16,p.has),(167,0)]
def renew (p : Links) (ptr : Nat) := make p ptr ++
  [(66,1),(66,pack 1537920),(66,pack 1555200),(16,p.extend),(26,0)]
def guardVec : Ops := [(34,2),(66,255),(131,0),(66,75),(82,0),(4,64),(0,0),(11,0),(32,2)]
def read (p : Links) (ptr : Nat) := probe p ptr 1 ++
  ([(4,126),(32,1),(66,1),(16,p.get)] ++ guardVec ++ [(5,0),(16,p.newVec),(11,0)])
def ops (p : Links) (ptr : Nat) :=
  probe p ptr 0 ++ ((4,64)::(renew p ptr ++ ((11,0)::read p ptr)))

def withKey (ptr : Nat) (k : Nat → Trace) :=
  Trace.request vector [] fun v => .request fromBytes [pack ptr,pack 13] fun w =>
    .request push [v,w] k
def finalRead (ptr : Nat) := withKey ptr fun k =>
  .request hasKey [k,1] fun b => if b%2^32 = 0 then .request vector [] Trace.result else
    .request fetch [k,1] fun w => if w &&& 255 = 75 then .result w else .trap
def requests (ptr : Nat) := withKey ptr fun k =>
  .request hasKey [k,1] fun b => if b%2^32 = 0 then finalRead ptr else
    withKey ptr fun v => .request ttl [v,1,pack 1537920,pack 1555200] fun _ => finalRead ptr

variable {is : List Import} {p : Links}
theorem symbol_call {idx : Nat} (link : is[idx]? = some fromBytes)
    (f ptr len : Nat) (tail : Ops) (l : Locals) (s : List Nat) :
    run is (f+1) ((16,idx)::tail) (pack len::pack ptr::s) l =
      .request fromBytes [pack ptr,pack len] fun w => run is f tail (w::s) l := by
  rw [run_succ,transition,link]
  simp [fromBytes]

theorem make_run (h : Linked is p) (f ptr : Nat) (tail : Ops) (l : Locals) :
    run is (f+5) (make p ptr ++ tail) [] l =
      withKey ptr fun k => run is f tail [k] l := by
  simp only [make,List.cons_append,List.nil_append,withKey]
  rw [call h.base.1 (f+4) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext v
  rw [CheckedView.const_run is (f+3),CheckedView.const_run is (f+2),symbol_call h.sym (f+1)]
  apply congrArg (Trace.request _ _)
  funext w
  exact call h.base.2.1 f tail [w,v] l rfl

theorem probe_run (h : Linked is p) (f ptr j : Nat) (tail : Ops) (l : Locals) :
    run is (f+9) (probe p ptr j ++ tail) [] l =
      withKey ptr fun k => .request hasKey [k,1] fun b =>
        run is f tail [b%2^32] (update l j k) := by
  rw [probe,List.append_assoc,make_run h (f+4)]
  apply congrArg (withKey _)
  funext k
  exact call h.base.2.2.1 (f+1) ((167,0)::tail) [1,k] (update l j k) rfl

theorem renew_run (h : Linked is p) (f ptr : Nat) (tail : Ops) (l : Locals) :
    run is (f+10) (renew p ptr ++ tail) [] l =
      withKey ptr fun k => .request ttl [k,1,pack 1537920,pack 1555200] fun _ =>
        run is f tail [] l := by
  rw [renew,List.append_assoc,make_run h (f+5)]
  apply congrArg (withKey _)
  funext k
  exact call h.extend (f+1) ((26,0)::tail) [pack 1555200,pack 1537920,1,k] l rfl

theorem choose (is : List Import) (f i v b : Nat) (l : Locals) :
    run is (f+3) ([(4,126),(32,1),(66,1),(16,i)] ++ guardVec ++ [(5,0),(16,v),(11,0)]) [b] l =
      if b = 0 then run is (f+2) [(16,v)] [] l else run is f ((16,i)::guardVec) [1,l 1] l := rfl

theorem guard_run (is : List Import) (f w : Nat) (l : Locals) :
    run is (f+9) guardVec [w] l = if w &&& 255 = 75 then .result w else .trap := by
  refine Eq.trans (b := if (if w &&& 255 = 75 then 0 else 1 : Nat) = 0 then
    Trace.result w else .trap) ?_ ?_
  · rfl
  by_cases tag : w &&& 255 = 75 <;> simp [tag]

theorem read_run (h : Linked is p) (f ptr : Nat) (l : Locals) :
    run is (f+22) (read p ptr) [] l = finalRead ptr := by
  rw [read,probe_run h (f+13)]
  unfold finalRead
  apply congrArg (withKey _)
  funext k
  apply congrArg (Trace.request _ _)
  funext b
  rw [choose is (f+10),call h.base.1 (f+11) _ _ _ rfl,call h.base.2.2.2 (f+9) _ _ _ rfl]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext w
  exact guard_run is f w _

theorem cond_run (is : List Import) (p : Links) (ptr b : Nat) (l : Locals) :
    run is 33 ((4,64)::(renew p ptr ++ ((11,0)::read p ptr))) [b] l =
      if b = 0 then run is 32 (read p ptr) [] l
      else run is 32 (renew p ptr ++ read p ptr) [] l := rfl

theorem runs (h : Linked is p) (ptr : Nat) (l : Locals) :
    run is 42 (ops p ptr) [] l = requests ptr := by
  rw [ops,probe_run h 33]
  unfold requests
  apply congrArg (withKey _)
  funext k
  apply congrArg (Trace.request _ _)
  funext b
  rw [cond_run,read_run h 10,renew_run h 22]
  simp only [read_run h 0]

theorem done (ptr : Nat) : RankFrames.Ends (requests ptr) := by
  have last : RankFrames.Ends (finalRead ptr) := by
    unfold finalRead withKey
    iterate 4 (apply Terminates.request; intro w _)
    split
    · exact .request fun _ _ => .result
    apply Terminates.request
    intro w _
    split
    · exact .result
    · exact .trap
  unfold requests withKey
  iterate 4 (apply Terminates.request; intro w _)
  split
  · exact last
  · exact .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ => last
end GroupFrames
