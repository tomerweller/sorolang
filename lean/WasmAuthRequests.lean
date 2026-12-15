import WasmByteRequests

namespace WasmAuthRequests
open WasmDecode WasmExecution
open WasmByteRequests (tagOps tag_run)

def authFn : Import := ([97],[48],1)
def requireOps (i : Nat) : Ops := [(32,i),(16,0),(26,0)]

theorem require_run (rest : List Import) (fuel i : Nat) (tail : Ops) (l : Locals) :
    run (authFn::rest) (fuel+3) (requireOps i ++ tail) [] l =
      .request authFn [l i] fun _ => run (authFn::rest) fuel tail [] l := by rfl

def image (name : Bytes) : Module :=
  ⟨[authFn],[1],[(name,1)],[(0,tagOps 0 77 ++ requireOps 0 ++ [(66,2),(11,0)])]⟩

def request (w : Nat) : Trace :=
  if w &&& 255 = 77 then .request authFn [w] fun _ => .result 2 else .trap

theorem execution (name : Bytes) (w : Nat) :
    invoke (image name) name [w] = request w := by
  have lookup : ([(name,1)] : List Export).lookup name = some 1 := by simp
  refine Eq.trans (b := run [authFn] 13 (tagOps 0 77 ++ (requireOps 0 ++ [(66,2)]))
      [] (fun i => [w][i]?.getD 0)) ?_ ?_
  · unfold invoke image
    rw [lookup]
    rfl
  rw [tag_run 6,require_run _ 4]
  rfl

theorem finishes (name : Bytes) (w : Nat) :
    Terminates (fun _ _ _ => True) (invoke (image name) name [w]) := by
  rw [execution,request]
  split
  · exact .request fun _ _ => .result
  · exact .trap

variable {m : Type → Type} [Monad m] [LawfulMonad m]
theorem agreement (h : Runtime m Unit) (name : Bytes) (w : Nat) (auth : m Unit)
    (tag : w &&& 255 = 77) (law : h.call authFn [w] () = (do auth; pure (2,()))) :
    play h (invoke (image name) name [w]) () = (do auth; pure 2) := by
  simp only [execution,request,tag,↓reduceIte,play,law,bind_assoc,pure_bind]
end WasmAuthRequests
