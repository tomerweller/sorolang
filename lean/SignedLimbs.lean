import WasmDecode
namespace SignedLimbs
open WasmDecode
set_option maxHeartbeats 4000000

def limb (x : Int) (i : Nat) : Nat := ((x / (2 : Int)^(64*i)) % 2^64).toNat
def fits (x : Int) := -(2^127) ≤ x ∧ x < 2^127
def small (x : Int) := -(2^55) ≤ x ∧ x < 2^55
def immediate (x : Int) (tag : Int) := ((256*x+tag)%2^64).toNat

theorem signed_immediate (x : Int) (h : small x) :
    signed64 (immediate x 11) = 256*x+11 := by
  unfold signed64 immediate
  rw [Int.ofNat_eq_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  simp only [Int.bmod_def,show ((2^64 : Nat) : Int) = 2^64 by decide,Int.emod_emod]
  unfold small at h
  split <;> omega

theorem retag (x : Int) :
    (immediate x 11 + 2) % 2^64 = immediate x 13 ∧
    sub64 (immediate x 13) 2 = immediate x 11 := by
  unfold immediate sub64
  constructor <;> omega
def extension (x : Int) := shrSigned64 (limb x 1) 63

theorem sign_bit (x : Int) :
    extension x = if x % 2^128 < 2^127 then 0 else 2^64-1 := by
  unfold extension shrSigned64 signed64 limb
  rw [Int.ofNat_eq_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  have div : x / 2^64 / 2^64 = x / 2^128 := Int.ediv_ediv_of_nonneg (by decide)
  simp only [Int.bmod_def,show 63%64 = 63 from rfl,show 64*1 = 64 from rfl,
    show ((2^64 : Nat) : Int) = 2^64 by decide, Int.emod_emod]
  split <;> split <;> omega

theorem top (x : Int) (range : -(2^128) ≤ x ∧ x < 2^128) :
    limb x 3 = (if x < 0 then 2^64-1 else 0) ∧
    limb x 2 = (if x < 0 then 2^64-1 else 0) := by
  unfold limb
  split <;> constructor <;> omega

theorem narrow_iff (x : Int) (range : -(2^128) ≤ x ∧ x < 2^128) :
    (limb x 3 = extension x ∧ limb x 2 = extension x) ↔ fits x := by
  rw [(top x range).1,(top x range).2,sign_bit]
  unfold fits
  split <;> split <;> omega

theorem widen_limbs (x : Int) (ok : fits x) :
    limb x 3 = extension x ∧ limb x 2 = extension x := by
  have range : -(2^128) ≤ x ∧ x < 2^128 := by unfold fits at ok; omega
  exact (narrow_iff x range).mpr ok
end SignedLimbs
