import SignedLimbs
import SettlementFrames
import SwapSource
namespace SettlementArithmetic
open Soro Soro_Swap WasmExecution SettlementFrames SignedLimbs
open WasmDecode (signed64)
open SwapSource (Valid)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

abbrev Machine := Runtime SoroM Unit
structure Numbers where
  num : Int → Nat
  wide : Int → Nat

-- Handles are logical names. Only tagged immediate words have a prescribed
-- payload. The host projects and reassembles limbs in most-significant-first order.
structure Laws (h : Machine) (o : Numbers) : Prop where
  tag : ∀ x, Valid x → tagged (o.num x)
  imm : ∀ x, Valid x → o.num x &&& 255 = 11 →
    small x ∧ o.num x = immediate x 11 ∧ o.wide x = immediate x 13
  wideImm : ∀ x, -(2^128) ≤ x ∧ x < 2^128 → o.wide x &&& 255 = 13 →
    small x ∧ o.num x = immediate x 11 ∧ o.wide x = immediate x 13
  compare : ∀ x y, Valid x → Valid y → (o.num x ||| o.num y) &&& 64 ≠ 0 →
    ∃ r, h.call compareFn [o.num x,o.num y] () = pure (r,()) ∧ (signed64 r ≥ 0 ↔ x ≥ y)
  parts : ∀ x, Valid x → o.num x &&& 255 ≠ 11 →
    h.call hi [o.num x] () = pure (limb x 1,()) ∧
    h.call lo [o.num x] () = pure (limb x 0,()) ∧
    h.call join4 [limb x 3,limb x 2,limb x 1,limb x 0] () = pure (o.wide x,())
  subtract : ∀ x y, Valid x → Valid y →
    h.call subFn [o.wide x,o.wide y] () = pure (o.wide (x-y),())
  limbs : ∀ x, -(2^128) ≤ x ∧ x < 2^128 → o.wide x &&& 255 ≠ 13 →
    h.call limb1 [o.wide x] () = pure (limb x 1,()) ∧
    h.call limb3 [o.wide x] () = pure (limb x 3,()) ∧
    h.call limb2 [o.wide x] () = pure (limb x 2,()) ∧
    h.call limb0 [o.wide x] () = pure (limb x 0,())
  pair : ∀ x, Valid x → o.wide x &&& 255 ≠ 13 →
    h.call join2 [limb x 1,limb x 0] () = pure (o.num x,())
  overflow : h.trap = throw .arithmetic

theorem fits_iff (x : Int) : Valid x ↔ fits x := by
  have general (w : Nat) : inRange (w+1) true x = true ↔ -(2^w) ≤ x ∧ x < 2^w := by
    simp [inRange]
  exact general 127

theorem direct (a b : Nat) (ta : tagged a) (tb : tagged b) (both : (a ||| b) &&& 64 = 0) :
    a &&& 255 = 11 ∧ b &&& 255 = 11 := by
  rw [Nat.and_or_distrib_right,show (64 : Nat) = 255 &&& 64 by decide,
    ← Nat.and_assoc,← Nat.and_assoc b] at both
  rcases ta with h|h <;> rcases tb with k|k <;> rw [h,k] at both <;>
    first | exact ⟨h,k⟩ | contradiction

theorem compare_ok (c : Laws h o) (x y : Int) (hx : Valid x) (hy : Valid y)
    (e : Nat) (next : Trace) :
    play h (atLeast (o.num x) (o.num y) e next) () =
      play h (if x ≥ y then next else reject e) () := by
  unfold atLeast
  split
  · rename_i both
    obtain ⟨tx,ty⟩ := direct _ _ (c.tag x hx) (c.tag y hy) both
    obtain ⟨sx,ex,_⟩ := c.imm x hx tx
    obtain ⟨sy,ey,_⟩ := c.imm y hy ty
    have ord : signed64 (o.num x) ≥ signed64 (o.num y) ↔ x ≥ y := by
      rw [ex,ey,signed_immediate x sx,signed_immediate y sy]
      exact WasmSettlement.immediate x y
    by_cases hxy : x ≥ y
    · rw [ite_eq_left (ord.mpr hxy),ite_eq_left hxy]
    · rw [ite_eq_right (mt ord.mp hxy),ite_eq_right hxy]
  · rename_i someObject
    obtain ⟨r,call,order⟩ := c.compare x y hx hy someObject
    rw [play,call,pure_bind]
    change play h (if signed64 r ≥ 0 then next else reject e) () = _
    by_cases hxy : x ≥ y
    · rw [ite_eq_left (order.mpr hxy),ite_eq_left hxy]
    · rw [ite_eq_right (mt order.mp hxy),ite_eq_right hxy]

theorem widen_ok (c : Laws h o) (x : Int) (hx : Valid x) (k : Nat → Trace) :
    play h (widen (o.num x) k) () = play h (k (o.wide x)) () := by
  unfold widen
  split
  · rename_i sm
    obtain ⟨_,ex,ew⟩ := c.imm x hx sm
    rw [ex,ew,(retag x).1]
  · rename_i obj
    obtain ⟨high,low,join⟩ := c.parts x hx obj
    obtain ⟨a,b⟩ := widen_limbs x ((fits_iff x).mp hx)
    rw [a,b] at join
    simp only [play,high,low,pure_bind,show sign (limb x 1) = extension x from rfl,join]

theorem narrow_ok (c : Laws h o) (x : Int) (range : -(2^128) ≤ x ∧ x < 2^128)
    (k : Nat → Trace) :
    play h (narrow (o.wide x) k) () =
      (do let z ← checked 128 true x; play h (k (o.num z)) ()) := by
  unfold narrow
  split
  · rename_i sm
    obtain ⟨sx,ex,ew⟩ := c.wideImm x range sm
    have ok := (fits_iff x).mpr (by unfold fits; unfold small at sx; omega)
    unfold Valid at ok
    rw [ew,(retag x).2,← ex]
    simp [checked,ok]
  · rename_i obj
    obtain ⟨h1,h3,h2,h0⟩ := c.limbs x range obj
    have eq := narrow_iff x range
    simp only [play,h1,h3,pure_bind,show sign (limb x 1) = extension x from rfl]
    by_cases ok : inRange 128 true x = true
    · obtain ⟨a,b⟩ := eq.mpr ((fits_iff x).mp ok)
      simp [a,b,play,h2,h0,c.pair x ok obj,checked,ok]
    · have bad : ¬(limb x 3 = extension x ∧ limb x 2 = extension x) :=
        fun good => ok ((fits_iff x).mpr (eq.mp good))
      by_cases top : limb x 3 = extension x
      · have mid : limb x 2 ≠ extension x := fun h => bad ⟨top,h⟩
        simp [top,mid,play,h2,checked,ok,c.overflow]
      · simp [top,play,checked,ok,c.overflow]

theorem change_ok (c : Laws h o) (x y : Int) (hx : Valid x) (hy : Valid y) (k : Nat → Trace) :
    play h (changeDue (o.num x) (o.num y) k) () =
      (do let z ← checked 128 true (x-y); play h (k (o.num z)) ()) := by
  have range : -(2^128) ≤ x-y ∧ x-y < 2^128 := by
    rw [fits_iff] at hx hy
    unfold fits at hx hy
    omega
  rw [changeDue,widen_ok c x hx,widen_ok c y hy,play,c.subtract x y hx hy,pure_bind]
  exact narrow_ok c _ range k
end SettlementArithmetic
