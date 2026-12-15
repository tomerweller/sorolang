import SupplyHook
import SupplyRead
namespace SupplyHook
open WasmExecution WasmDecode
open SignedLimbs (small fits limb immediate extension retag widen_limbs narrow_iff signed_immediate)
open SupplyRead (Amount validate)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
abbrev Host (m : Type → Type) := Runtime m Unit
structure Numbers where
  num : Int → Nat
  big : Int → Nat
def maxValue : Amount := ⟨2^127-1,by unfold fits; decide⟩
variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure Numeric (h : Host m) (o : Numbers) (overflow : m Amount) : Prop where
  rep : ∀ x : Amount, Nonnegative.Represents x.val (o.num x.val)
  imm : ∀ x : Amount, o.num x.val &&& 255 = 11 →
    small x.val ∧ o.num x.val = immediate x.val 11 ∧ o.big x.val = immediate x.val 13
  bigImm : ∀ x, -(2^128) ≤ x ∧ x < 2^128 → o.big x &&& 255 = 13 →
    small x ∧ o.num x = immediate x 11 ∧ o.big x = immediate x 13
  compare : ∀ x y : Amount, (o.num x.val ||| o.num y.val) &&& 64 ≠ 0 →
    ∃ r, h.call WideCompare.cmp [o.num x.val,o.num y.val] () = pure (r,()) ∧
      (signed64 r ≤ 0 ↔ x.val ≤ y.val)
  signCmp : ∀ x : Amount, o.num x.val &&& 64 ≠ 0 →
    ∃ r, h.call WideCompare.cmp [o.num x.val,11] () = pure (r,()) ∧ (signed64 r ≥ 0 ↔ x.val ≥ 0)
  parts : ∀ x : Amount, o.num x.val &&& 255 ≠ 11 →
    h.call hi [o.num x.val] () = pure (limb x.val 1,()) ∧
    h.call lo [o.num x.val] () = pure (limb x.val 0,()) ∧
    h.call join4 [limb x.val 3,limb x.val 2,limb x.val 1,limb x.val 0] () = pure (o.big x.val,())
  subtract : ∀ x y : Amount, h.call sub [o.big x.val,o.big y.val] () = pure (o.big (x.val-y.val),())
  plus : ∀ x y : Amount, h.call add [o.big x.val,o.big y.val] () = pure (o.big (x.val+y.val),())
  limbs : ∀ x, -(2^128) ≤ x ∧ x < 2^128 → o.big x &&& 255 ≠ 13 →
    h.call limb1 [o.big x] () = pure (limb x 1,()) ∧
    h.call limb3 [o.big x] () = pure (limb x 3,()) ∧
    h.call limb2 [o.big x] () = pure (limb x 2,()) ∧
    h.call limb0 [o.big x] () = pure (limb x 0,())
  pair : ∀ x, fits x → o.big x &&& 255 ≠ 13 →
    h.call join2 [limb x 1,limb x 0] () = pure (o.num x,())
  maximum : h.call join2 [2^63-1,2^64-1] () = pure (o.num maxValue.val,())
  trap : ∀ k : Amount → m Nat, h.trap = (overflow >>= k)
variable {h : Host m} {o : Numbers} {overflow : m Amount}
theorem widen_ok (c : Numeric h o overflow) (x : Amount) :
    play h (widen (o.num x.val)) () = pure (o.big x.val) := by
  unfold widen
  split
  · rename_i sm
    obtain ⟨_,ex,ew⟩ := c.imm x sm
    rw [ex,ew,(retag x.val).1]; rfl
  · rename_i obj
    obtain ⟨high,low,join⟩ := c.parts x obj
    obtain ⟨a,b⟩ := widen_limbs x.val x.property
    rw [a,b] at join
    simp only [play,high,low,pure_bind,show sign (limb x.val 1) = extension x.val from rfl,join]
theorem narrow_ok (c : Numeric h o overflow) (x : Int) (range : -(2^128) ≤ x ∧ x < 2^128) :
    play h (narrow (o.big x)) () = (do return o.num (← validate overflow x).val) := by
  unfold narrow
  split
  · rename_i sm
    obtain ⟨sx,ex,ew⟩ := c.bigImm x range sm
    have ok : -(2^127) ≤ x ∧ x < 2^127 := by unfold small at sx; omega
    rw [ew,(retag x).2,← ex]
    rw [validate,dite_eq_left ok,pure_bind]; rfl
  · rename_i obj
    obtain ⟨h1,h3,h2,h0⟩ := c.limbs x range obj
    have eq := narrow_iff x range
    simp only [play,h1,h3,pure_bind,show sign (limb x 1) = extension x from rfl]
    by_cases ok : -(2^127) ≤ x ∧ x < 2^127
    · obtain ⟨a,b⟩ := eq.mpr ok
      rw [validate,dite_eq_left ok,pure_bind]
      simp only [a,b,↓reduceIte,play,h2,h0,c.pair x ok obj,pure_bind]
    · have bad : ¬(limb x 3 = extension x ∧ limb x 2 = extension x) := fun good => ok (eq.mp good)
      by_cases top : limb x 3 = extension x
      · have mid : limb x 2 ≠ extension x := fun e => bad ⟨top,e⟩
        simp only [top,↓reduceIte,play,h2,pure_bind,mid,validate,ok]
        exact c.trap _
      · simp only [top,↓reduceIte,play,validate,ok]
        exact c.trap _
theorem le_ok (c : Numeric h o overflow) (x y : Amount) (code : Nat) (next : Trace) :
    play h (le (o.num x.val) (o.num y.val) code next) () =
      play h (if x.val ≤ y.val then next else Nonnegative.denied code) () := by
  unfold le
  split
  · rename_i both
    rw [Nat.and_or_distrib_right,Nat.or_eq_zero_iff] at both
    obtain ⟨sx,ex⟩ := (c.rep x).small both.1
    obtain ⟨sy,ey⟩ := (c.rep y).small both.2
    have ord : signed64 (o.num x.val) ≤ signed64 (o.num y.val) ↔ x.val ≤ y.val := by
      rw [ex,ey,signed_immediate x.val sx,signed_immediate y.val sy]
      omega
    simp only [ord]
  · rename_i obj
    obtain ⟨r,call,order⟩ := c.compare x y obj
    rw [play,call,pure_bind]
    change play h (if signed64 r ≤ 0 then next else Nonnegative.denied code) () = _
    simp only [order]
end SupplyHook
