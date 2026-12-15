import CheckedView
import WasmKeyMemory

namespace IndexedFrames
open WasmExecution WasmDecode WasmStorage
open WasmExpr (pack)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

-- Internal call marker, never a host import. Its runtime executes the
-- selected private body with the caller's current linear memory.
def pair : Import := ([],[],2)
def ttl : Import := ([108],[55],4)
structure Links where
  helper : Nat
  has : Nat
  get : Nat
  extend : Nat

def Linked (is : List Import) (p : Links) :=
  is[p.helper]? = some pair ∧ is[p.has]? = some hasKey ∧
  is[p.get]? = some fetch ∧ is[p.extend]? = some ttl

def symbol (w : Nat) := w &&& 255 = 14 ∨ w &&& 255 = 74
def guardOps (j : Nat) : Ops :=
  [(66,255),(131,0),(34,j),(66,14),(82,0),(32,j),(66,74),(82,0),(113,0),(4,64),(0,0),(11,0)]
def make (p : Links) (key : Nat) : Ops := [(66,key),(32,0),(16,p.helper)]
def probe (p : Links) (key j : Nat) : Ops :=
  make p key ++ [(34,j),(66,1),(16,p.has),(167,0)]
def renew (p : Links) (key t r : Nat) : Ops :=
  make p key ++ [(66,1),(66,pack t),(66,pack r),(16,p.extend),(26,0)]
def read (p : Links) (key : Nat) : Ops :=
  probe p key 3 ++ ([(4,126),(32,3),(66,1),(16,p.get),(34,3)] ++ guardOps 4 ++
    [(32,3),(5,0),(66,2),(11,0)])
def ops (p : Links) (key t r : Nat) : Ops :=
  (32,0)::(guardOps 1 ++ (probe p key 2 ++ ((4,64)::(renew p key t r ++
    ((11,0)::read p key)))))

def withKey (key role : Nat) (k : Nat → Trace) :=
  Trace.request pair [key,role] k
def readTrace (key role : Nat) := withKey key role fun k =>
  .request hasKey [k,1] fun b => if b % 2^32 = 0 then .result 2 else
    .request fetch [k,1] fun w =>
      if ((if w &&& 255 = 14 then 0 else 1 : Nat) &&&
          (if w &&& 255 = 74 then 0 else 1 : Nat)) = 0 then .result w else .trap
def requests (key role t r : Nat) := withKey key role fun k =>
  .request hasKey [k,1] fun b =>
    if b % 2^32 = 0 then readTrace key role else withKey key role fun v =>
      .request ttl [v,1,pack t,pack r] fun _ => readTrace key role

theorem guard_run (is : List Import) (f j w : Nat) (tail : Ops) (l : Locals) :
    run is (f+11) (guardOps j ++ tail) [w] l =
      if ((if w &&& 255 = 14 then 0 else 1 : Nat) &&&
          (if w &&& 255 = 74 then 0 else 1 : Nat)) = 0 then
        run is (f+1) tail [] (update l j (w &&& 255)) else .trap := by
  let a := update l j (w &&& 255)
  refine Eq.trans (b := if ((if w &&& 255 = 14 then 0 else 1 : Nat) &&&
      (if a j = 74 then 0 else 1 : Nat)) = 0 then run is (f+1) tail [] a else .trap) ?_ ?_
  · rfl
  rw [show a j = w &&& 255 by simp [a,update]]

variable {is : List Import} {p : Links}
theorem make_run (h : Linked is p) (f key : Nat) (tail : Ops) (l : Locals) :
    run is (f+3) (make p key ++ tail) [] l =
      withKey key (l 0) fun k => run is f tail [k] l := by
  exact CheckedView.call h.1 f tail [l 0,key] l rfl

theorem probe_run (h : Linked is p) (f key j : Nat) (tail : Ops) (l : Locals) :
    run is (f+7) (probe p key j ++ tail) [] l =
      withKey key (l 0) fun k => .request hasKey [k,1] fun b =>
        run is f tail [b%2^32] (update l j k) := by
  rw [probe,List.append_assoc,make_run h (f+4)]
  apply congrArg (withKey _ _)
  funext k
  exact CheckedView.call h.2.1 (f+1) ((167,0)::tail) [1,k] (update l j k) rfl

theorem renew_run (h : Linked is p) (f key t r : Nat) (tail : Ops) (l : Locals) :
    run is (f+8) (renew p key t r ++ tail) [] l =
      withKey key (l 0) fun k => .request ttl [k,1,pack t,pack r] fun _ =>
        run is f tail [] l := by
  rw [renew,List.append_assoc,make_run h (f+5)]
  apply congrArg (withKey _ _)
  funext k
  exact CheckedView.call h.2.2.2 (f+1) ((26,0)::tail) [pack r,pack t,1,k] l rfl

theorem branch (is : List Import) (f i b : Nat) (l : Locals) :
    run is (f+3) ([(4,126),(32,3),(66,1),(16,i),(34,3)] ++ guardOps 4 ++
      [(32,3),(5,0),(66,2),(11,0)]) [b] l =
      if b = 0 then Trace.result 2 else
        run is f ((16,i)::(34,3)::(guardOps 4 ++ [(32,3)])) [1,l 3] l := rfl

theorem tee (is : List Import) (f w : Nat) (tail : Ops) (l : Locals) :
    run is (f+1) ((34,3)::tail) [w] l = run is f tail [w] (update l 3 w) := rfl

theorem read_run (h : Linked is p) (f key : Nat) (l : Locals) :
    run is (f+24) (read p key) [] l = readTrace key (l 0) := by
  rw [read,probe_run h (f+17)]
  unfold readTrace
  apply congrArg (withKey _ _)
  funext k
  apply congrArg (Trace.request _ _)
  funext b
  rw [branch is (f+14),CheckedView.call h.2.2.1 (f+13) _ _ _ rfl]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext w
  rw [tee is (f+12),guard_run is (f+1)]
  rfl

theorem conditional (is : List Import) (p : Links) (f key t r b : Nat) (l : Locals) :
    run is (f+1) ((4,64)::(renew p key t r ++ ((11,0)::read p key))) [b] l =
      if b = 0 then run is f (read p key) [] l
      else run is f (renew p key t r ++ read p key) [] l := rfl

theorem first (is : List Import) (f role : Nat) (tail : Ops) :
    run is (f+1) ((32,0)::tail) [] (fun i => [role][i]?.getD 0) =
      run is f tail [role] (fun i => [role][i]?.getD 0) := rfl

theorem runs (h : Linked is p) (key t r role : Nat) (ok : symbol role) :
    run is 51 (ops p key t r) [] (fun i => [role][i]?.getD 0) = requests key role t r := by
  have test : ((if role &&& 255 = 14 then 0 else 1 : Nat) &&&
      (if role &&& 255 = 74 then 0 else 1 : Nat)) = 0 := by
    rcases ok with a|a <;> rw [a] <;> rfl
  rw [ops,first is 50,guard_run is 39,ite_eq_left test,probe_run h 33]
  unfold requests
  apply congrArg (withKey _ _)
  funext k
  apply congrArg (Trace.request _ _)
  funext b
  rw [conditional is p 32,read_run h 8,renew_run h 24]
  simp only [read_run h 0]
  <;> rfl

theorem finishes (key role t r : Nat) : Terminates (fun _ _ _ => True) (requests key role t r) := by
  have done : Terminates (fun _ _ _ => True) (readTrace key role) := by
    unfold readTrace withKey
    iterate 2 (apply Terminates.request; intro w _)
    split
    · exact .result
    · apply Terminates.request
      intro w _
      repeat' first | split | exact .result | exact .trap
  unfold requests withKey
  iterate 2 (apply Terminates.request; intro w _)
  split
  · exact done
  · exact .request fun _ _ => .request fun _ _ => done
end IndexedFrames
