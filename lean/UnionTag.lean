import WideCompare
namespace UnionTag
open WasmExecution WasmDecode
open WideCompare (cmp call_run constant direct_run)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- A short case label can be compared directly with an immediate tag.
-- An object tag must instead be compared by value with obj_cmp.
def ops (j name fn : Nat) : Ops :=
  [(34,j),(66,64),(131,0),(80,0),(4,127),(32,j),(66,name),(81,0),
   (5,0),(32,j),(66,name),(16,fn),(66,0),(81,0),(11,0)]
def test (w name : Nat) (yes no : Trace) :=
  if w &&& 64 = 0 then if w = name then yes else no
  else .request cmp [w,name] fun r => if r = 0 then yes else no
theorem branch (is : List Import) (f j name fn w : Nat) (tail : Ops) (l : Locals) :
    run is (f+7) (ops j name fn ++ tail) [w] l =
      if (if w &&& 64 = 0 then 1 else 0 : Nat) = 0 then
        run is f ((16,fn)::(66,0)::(81,0)::tail) [name,w] (update l j w)
      else run is f ((81,0)::tail) [name,w] (update l j w) := by
  let u := update l j w
  refine Eq.trans (b := if (if w &&& 64 = 0 then 1 else 0 : Nat) = 0 then
    run is f ((16,fn)::(66,0)::(81,0)::tail) [name,u j] u
    else run is f ((81,0)::tail) [name,u j] u) ?_ ?_
  · rfl
  rw [show u j = w by simp [u,update]]
theorem selectArm (is : List Import) (f x y : Nat) (rest yes no tail : Ops) (l : Locals)
    (splitEq : arms 0 [] none rest = some (yes,no,tail)) :
    run is (f+2) ((81,0)::(4,126)::rest) [y,x] l =
      if x = y then run is f (yes ++ tail) [] l else run is f (no ++ tail) [] l := by
  rw [show run is (f+2) ((81,0)::(4,126)::rest) [y,x] l =
    run is (f+1) ((4,126)::rest) [if x = y then 1 else 0] l from rfl]
  rw [run_succ,transition,splitEq]
  by_cases eq : x = y <;> simp [eq]
theorem cases_run {is : List Import} {fn : Nat} (link : is[fn]? = some cmp)
    (f j name w : Nat) (rest yes no tail : Ops) (l : Locals)
    (splitEq : arms 0 [] none rest = some (yes,no,tail))
    (hit miss : Trace)
    (left : ∀ k, run is (f+k) (yes ++ tail) [] (update l j w) = hit)
    (right : ∀ k, run is (f+k) (no ++ tail) [] (update l j w) = miss) :
    run is (f+11) (ops j name fn ++ (4,126)::rest) [w] l = test w name hit miss := by
  rw [branch is (f+4),selectArm is (f+2) w name rest yes no tail _ splitEq,
    call_run link (f+3),test,left 2,right 2]
  by_cases small : w &&& 64 = 0
  · simp [small]
  simp only [small,↓reduceIte]
  apply congrArg (Trace.request _ _)
  funext r
  rw [constant is (f+2),selectArm is f r 0 rest yes no tail _ splitEq]
  split
  · exact left 0
  · exact right 0
end UnionTag
