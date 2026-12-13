import Std

namespace Soro
set_option maxHeartbeats 800000

-- Source values use 32 bits. The Soroban word stores them above a 32-bit tag.
def pack (x : BitVec 32) : BitVec 64 := (x.zeroExtend 64 <<< 32) ||| 4
def unpack (w : BitVec 64) : BitVec 32 := (w >>> 32).truncate 32

theorem roundtrip (x : BitVec 32) : unpack (pack x) = x := by
  unfold unpack pack
  bv_decide

theorem canonical (w : BitVec 64) (h : w.truncate 32 = 4) :
    pack (unpack w) = w := by
  unfold unpack pack
  bv_decide

-- The exact unsigned overflow predicate and re-tagging used by the WASM subset.
def finish (w : BitVec 64) : Option (BitVec 64) :=
  if w > 4294967295 then none else some ((w <<< 32) ||| 4)

theorem checkedAdd (x y : BitVec 32) :
    finish ((pack x >>> 32) + (pack y >>> 32)) =
    (if x + y < x then none else some (pack (x + y))) := by
  have overflow : ((pack x >>> 32) + (pack y >>> 32)) > 4294967295 ↔ x + y < x := by
    unfold pack
    bv_decide
  unfold finish
  simp only [overflow]
  split
  · rfl
  · apply congrArg some
    unfold pack
    bv_decide

theorem checkedSub (x y : BitVec 32) :
    finish ((pack x >>> 32) - (pack y >>> 32)) =
    (if x < y then none else some (pack (x - y))) := by
  have underflow : ((pack x >>> 32) - (pack y >>> 32)) > 4294967295 ↔ x < y := by
    unfold pack
    bv_decide
  unfold finish
  simp only [underflow]
  split
  · rfl
  · apply congrArg some
    unfold pack
    bv_decide

-- Signed object halves and immediate retagging, abstracting the host object table.
theorem halves (x : Int) :
    (x / 18446744073709551616) * 18446744073709551616 +
    x % 18446744073709551616 = x := by omega

theorem immediate (x : BitVec 56) :
    (((x.zeroExtend 64 <<< 8) ||| 11) + 2 : BitVec 64) =
    ((x.zeroExtend 64 <<< 8) ||| 13) := by bv_decide

#print axioms roundtrip
#print axioms canonical
#print axioms checkedAdd
#print axioms checkedSub
#print axioms halves
#print axioms immediate
end Soro
