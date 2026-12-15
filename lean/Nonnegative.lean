import WideCompare
import SignedLimbs
import MemberFrames
namespace Nonnegative
open WasmExecution WasmDecode
open WideCompare (cmp call_run constant)
open MemberFrames (fail errorWord)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- Signed immediates compare directly against the encoding of zero.
-- For a boxed amount the comparison result, not the object handle, is signed.
def compareOps (j fn : Nat) : Ops :=
  [(34,j),(66,64),(131,0),(80,0),(4,127),(32,j),(66,11),(89,0),
   (5,0),(32,j),(66,11),(16,fn),(66,0),(89,0),(11,0)]
def guardOps (err code : Nat) : Ops :=
  [(69,0),(4,64),(66,errorWord code),(16,err),(0,0),(11,0)]
def denied (code : Nat) := Trace.request fail [errorWord code] fun _ => .trap
def test (w code : Nat) (next : Trace) :=
  if w &&& 64 = 0 then if signed64 w ≥ 11 then next else denied code
  else Trace.request cmp [w,11] fun r => if signed64 r ≥ 0 then next else denied code

theorem branch (is : List Import) (f j fn w : Nat) (tail : Ops) (l : Locals) :
    run is (f+7) (compareOps j fn ++ tail) [w] l =
      if (if w &&& 64 = 0 then 1 else 0 : Nat) = 0 then
        run is f ((16,fn)::(66,0)::(89,0)::tail) [11,w] (update l j w)
      else run is f ((89,0)::tail) [11,w] (update l j w) := by
  let u := update l j w
  refine Eq.trans (b := if (if w &&& 64 = 0 then 1 else 0 : Nat) = 0 then
    run is f ((16,fn)::(66,0)::(89,0)::tail) [11,u j] u
    else run is f ((89,0)::tail) [11,u j] u) ?_ ?_
  · rfl
  rw [show u j = w by simp [u,update]]
variable {is : List Import} {fn err : Nat}
theorem decision (link : is[err]? = some fail) (f code : Nat) (tail : Ops) (l : Locals)
    (p : Prop) [Decidable p] :
    run is (f+5) (guardOps err code ++ tail) [if p then 1 else 0] l =
      if p then run is (f+3) tail [] l else denied code := by
  split
  · rfl
  change run is (f+2) ((16,err)::(0,0)::tail) [errorWord code] l = _
  rw [CheckedView.call link (f+1) _ _ _ rfl]
  rfl
theorem signedStep (x y : Nat) (l : Locals) :
    next Outcome.ok (89,0) [y,x] l =
      .ok [if signed64 x ≥ signed64 y then 1 else 0] l := rfl
theorem selectArm (link : is[err]? = some fail) (f x y code : Nat) (tail : Ops) (l : Locals) :
    run is (f+6) ((89,0)::(guardOps err code ++ tail)) [y,x] l =
      if signed64 x ≥ signed64 y then run is (f+3) tail [] l else denied code := by
  rw [run_succ,transition,signedStep]
  exact decision link f code tail l (signed64 x ≥ signed64 y)
  all_goals simp
theorem guard_run (link : is[fn]? = some cmp) (failure : is[err]? = some fail)
    (f j w code : Nat) (tail : Ops) (l : Locals) (next : Trace)
    (done : ∀ k, run is (f+3+k) tail [] (update l j w) = next) :
    run is (f+15) (compareOps j fn ++ (guardOps err code ++ tail)) [w] l =
      test w code next := by
  rw [branch is (f+8),selectArm failure (f+2),call_run link (f+7),test,
    show signed64 11 = 11 by decide,done 2]
  by_cases small : w &&& 64 = 0
  · simp [small]
  simp only [small,↓reduceIte]
  apply congrArg (Trace.request _ _)
  funext r
  rw [constant is (f+6),selectArm failure f,show signed64 0 = 0 by decide,done 0]

structure Represents (n : Int) (w : Nat) : Prop where
  fits : SignedLimbs.fits n
  word : w < 2^64
  small : w &&& 64 = 0 → SignedLimbs.small n ∧ w = SignedLimbs.immediate n 11
  tag : w &&& 255 = 11 ∨ w &&& 255 = 69

theorem agreement {m : Type → Type} [Monad m] [LawfulMonad m] (h : Runtime m σ)
    (st : σ) (n : Int) (w code : Nat) (next : Trace) (rep : Represents n w)
    (compare : w &&& 64 ≠ 0 → ∃ r, h.call cmp [w,11] st = pure (r,st) ∧
      (signed64 r ≥ 0 ↔ n ≥ 0)) :
    play h (test w code next) st =
      (if n ≥ 0 then play h next st else play h (denied code) st) := by
  unfold test
  split
  · rename_i small
    obtain ⟨ok,eq⟩ := rep.small small
    have sign : signed64 w ≥ 11 ↔ n ≥ 0 := by
      rw [eq,SignedLimbs.signed_immediate n ok]
      omega
    by_cases pos : n ≥ 0
    · rw [ite_eq_left (sign.mpr pos),ite_eq_left pos]
    · rw [ite_eq_right (mt sign.mp pos),ite_eq_right pos]
  · rename_i boxed
    obtain ⟨r,call,sign⟩ := compare boxed
    rw [play,call,pure_bind]
    change play h (if signed64 r ≥ 0 then next else denied code) st = _
    by_cases pos : n ≥ 0
    · rw [ite_eq_left (sign.mpr pos),ite_eq_left pos]
    · rw [ite_eq_right (mt sign.mp pos),ite_eq_right pos]
end Nonnegative
