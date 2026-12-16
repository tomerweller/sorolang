import WasmDispatch

namespace WasmWordDispatch
open WasmExecution WasmDecode
open WasmExpr (pack U u32Guard)
open WasmByteRequests (tagOps tag_run vectorFn pushFn)
open WasmDispatch (callFn)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def imports := [vectorFn,pushFn,callFn]
def receipt : Ops := [(34,3),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0),(32,3)]
def send (sym : Nat) : Ops :=
  [(32,0),(66,sym),(16,0),(32,1),(16,1),(32,2),(16,1),(16,2)] ++ receipt
def image (name : Bytes) (sym : Nat) : Module :=
  ⟨imports,[3],[(name,3)],[(1,tagOps 0 77 ++ u32Guard 1 ++ u32Guard 2 ++ send sym ++ [(11,0)])]⟩

def requests (sym a x y : Nat) : Trace :=
  .request vectorFn [] fun empty =>
  .request pushFn [empty,x] fun one =>
  .request pushFn [one,y] fun two =>
  .request callFn [a,sym,two] fun w =>
  if w % 2^32 = 4 then .result w else .trap

theorem guard_run (fs : List Import) (fuel i : Nat) (l : Locals) (tail : Ops)
    (ok : l i % 2^32 = 4) :
    run fs (fuel+5) (u32Guard i ++ tail) [] l = run fs fuel tail [] l := by
  refine Eq.trans (b := if (if l i % 2^32 = 4 then 0 else 1 : Nat) = 0 then
    run fs fuel tail [] l else run fs fuel ((0,0)::tail) [] l) ?_ ?_
  · rfl
  simp only [ok,↓reduceIte]

theorem reply_run (fuel w : Nat) (l : Locals) :
    run imports (fuel+7) receipt [w] l = if w % 2^32 = 4 then .result w else .trap := by
  refine Eq.trans (b := if (if w % 2^32 = 4 then 0 else 1 : Nat) = 0 then
    Trace.result w else .trap) ?_ ?_
  · rfl
  by_cases ok : w % 2^32 = 4 <;> simp [ok]

theorem send_run (fuel sym : Nat) (l : Locals) :
    run imports (fuel+15) (send sym) [] l = requests sym (l 0) (l 1) (l 2) := by
  refine Eq.trans (b := Trace.request vectorFn [] fun empty =>
    .request pushFn [empty,l 1] fun one =>
    .request pushFn [one,l 2] fun two =>
    .request callFn [l 0,sym,two] fun w => run imports (fuel+7) receipt [w] l) ?_ ?_
  · rfl
  simp only [reply_run,requests]

theorem packed (n : Nat) : pack n % 2^32 = 4 := by unfold pack; omega

theorem execution (name : Bytes) (sym a x y : Nat) (tag : a &&& 255 = 77) :
    invoke (image name sym) name [a,pack x,pack y] = requests sym a (pack x) (pack y) := by
  have lookup : ([(name,3)] : List Export).lookup name = some 3 := by simp
  let l : Locals := fun i => [a,pack x,pack y][i]?.getD 0
  refine Eq.trans (b := run imports 39 (tagOps 0 77 ++ (u32Guard 1 ++
    (u32Guard 2 ++ send sym))) [] l) ?_ ?_
  · unfold invoke image
    rw [lookup]
    rfl
  rw [tag_run 32,ite_eq_left (show l 0 &&& 255 = 77 from tag),
      guard_run _ 28 1 l _ (packed x),guard_run _ 23 2 l _ (packed y),send_run 8]
  rfl

theorem finishes (sym a x y : Nat) :
    Terminates (fun _ _ _ => True) (requests sym a x y) := by
  unfold requests
  repeat' first | exact .trap | exact .result | apply Terminates.request; intro w _ | split

variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure Laws (h : Runtime m Unit) (sym a x y empty one two : Nat) (child : m U) : Prop where
  tag : a &&& 255 = 77
  vector : h.call vectorFn [] () = pure (empty,())
  first : h.call pushFn [empty,pack x] () = pure (one,())
  second : h.call pushFn [one,pack y] () = pure (two,())
  call : h.call callFn [a,sym,two] () = (do let z ← child; pure (pack z.val,()))

theorem agreement {h : Runtime m Unit} {child : m U}
    (c : Laws h sym a x y empty one two child) (name : Bytes) :
    play h (invoke (image name sym) name [a,pack x,pack y]) () =
      (do let z ← child; pure (pack z.val)) := by
  simp only [execution _ _ _ _ _ c.tag,requests,play,c.vector,c.first,c.second,c.call,
    bind_assoc,pure_bind,packed,↓reduceIte]
end WasmWordDispatch
