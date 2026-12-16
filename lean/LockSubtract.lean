import LockMath
import SupplyHookRuntime
namespace LockMath
open WasmDecode WasmExecution
open SignedLimbs (small immediate signed_immediate)
open SupplyRead (Amount validate)
open SupplyHook (Numeric Numbers Host arithmetic sub)
set_option maxHeartbeats 600000
set_option maxRecDepth 16384
def unpack (x : Nat) := shrSigned64 x 8
def shift (n : Nat) := (n <<< 8) % 2^64
def word (x : Int) := (x % 2^64).toNat
theorem unpack_ok (x : Int) (h : small x) : unpack (immediate x 11) = word x := by
  unfold unpack shrSigned64 word
  rw [signed_immediate x h,show 8%64 = 8 by decide]
  omega
theorem sub_ok (x y : Int) : sub64 (word x) (word y) = word (x-y) := by
  unfold word sub64
  omega
theorem repack (x : Int) : shift (word x) ||| 11 = immediate x 11 := by
  have eq : shift (word x) = 2^8 * (word x % 2^56) := by
    unfold shift
    rw [Nat.shiftLeft_eq]
    omega
  rw [eq,← Nat.two_pow_add_eq_or_of_lt (by decide : 11 < 2^8)]
  unfold word SignedLimbs.immediate
  omega
theorem roundTrip (x : Int) (range : -(2^56) ≤ x ∧ x < 2^56) :
    unpack (shift (word x)) = word x ↔ small x := by
  unfold unpack shift word shrSigned64 signed64 small
  rw [Nat.shiftLeft_eq,Int.ofNat_eq_natCast,Int.bmod_def,show 8%64 = 8 by decide,
    show ((2^64 : Nat) : Int) = 2^64 by decide]
  split <;> omega
def candidate (x y : Nat) := sub64 (unpack x) (unpack y)
def fallback (x y : Nat) := arithmetic sub x y Trace.result
def fastResult (x y : Nat) :=
  let z := candidate x y
  if unpack (shift z) = z then Trace.result (shift z ||| 11) else fallback x y
def finish : Ops := [(32,4),(66,8),(134,0),(66,11),(132,0),(15,0)]
theorem returnShift (l : Locals) :
    inside slow finish [] l = Trace.result (shift (l 4) ||| 11) := rfl
theorem testBit (l : Locals) (tail : Ops) (w : Nat) :
    inside slow ((32,4)::(82,0)::(13,0)::tail) [w] l =
      (if (if w = l 4 then 0 else 1 : Nat) = 0 then inside slow tail [] l
       else fallback (l 0) (l 1)) := rfl
theorem left (l : Locals) (tail : Ops) (w : Nat) :
    inside slow ((66,8)::(134,0)::tail) [w] l =
      inside slow tail [(w <<< (8%64)) % 2^64] l := rfl
theorem rightStep (l : Locals) (tail : Ops) (w : Nat) (s : List Nat)
    (h : next Outcome.ok (135,0) [8,w] l = .ok s l) :
    inside slow ((135,0)::tail) [8,w] l = inside slow tail s l := by
  rw [inside,h]
  all_goals simp
theorem right (l : Locals) (tail : Ops) (w : Nat) :
    inside slow ((66,8)::(135,0)::tail) [w] l =
      inside slow tail [shrSigned64 w 8] l := by
  exact rightStep l tail w _ rfl
theorem shifts (l : Locals) (tail : Ops) (w : Nat) :
    inside slow ((66,8)::(134,0)::(66,8)::(135,0)::tail) [w] l =
      inside slow tail [shrSigned64 ((w <<< (8%64)) % 2^64) 8] l := by rw [left,right]
theorem testShift (l : Locals) (tail : Ops) :
    inside slow ((66,8)::(134,0)::(66,8)::(135,0)::(32,4)::(82,0)::(13,0)::tail) [l 4] l =
      (if (if unpack (shift (l 4)) = l 4 then 0 else 1 : Nat) = 0 then
        inside slow tail [] l else fallback (l 0) (l 1)) := by
  rw [shifts,testBit,show 8%64 = 8 by decide]
  rfl
theorem checkShift (l : Locals) :
    inside slow (fast.drop 24) [l 4] l =
      (if (if unpack (shift (l 4)) = l 4 then 0 else 1 : Nat) = 0 then
        Trace.result (shift (l 4) ||| 11) else fallback (l 0) (l 1)) := by
  rw [← returnShift]
  exact testShift l finish
def unpacked (l : Locals) := update (update l 2 (unpack (l 0))) 3 (unpack (l 1))
theorem inputs (l : Locals) (tail : Ops) :
    inside slow ((32,0)::(66,8)::(135,0)::(33,2)::(32,1)::(66,8)::(135,0)::(33,3)::tail) [] l =
      inside slow tail [] (unpacked l) := rfl
theorem difference (l : Locals) (tail : Ops) :
    inside slow ((32,2)::(32,3)::(125,0)::(34,4)::tail) [] l =
      inside slow tail [sub64 (l 2) (l 3)] (update l 4 (sub64 (l 2) (l 3))) := rfl
theorem subLocals (x y : Nat) :
    let l := CheckedRole.localArgs [x,y]
    inside slow (fast.drop 12) [] l =
      (if (if unpack (shift (candidate x y)) = candidate x y then 0 else 1 : Nat) = 0 then
        Trace.result (shift (candidate x y) ||| 11) else fallback x y) := by
  intro l
  refine (inputs l (fast.drop 20)).trans ?_
  refine (difference (unpacked l) (fast.drop 24)).trans ?_
  have a2 : unpacked l 2 = unpack x := by simp [unpacked,update,show l 0 = x from rfl]
  have a3 : unpacked l 3 = unpack y := by simp [unpacked,update,show l 1 = y from rfl]
  rw [a2,a3,← candidate]
  let u := update (unpacked l) 4 (candidate x y)
  have h := checkShift u
  have u4 : u 4 = candidate x y := by simp only [u,update,↓reduceIte]
  rw [u4,show u 0 = x from rfl,show u 1 = y from rfl] at h
  exact h
theorem dispatch {i : Image} (ok : accepts i = true) (x y : Nat) :
    subtract i x y = if x &&& 255 = 11 ∧ y &&& 255 = 11 then fastResult x y else fallback x y := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  simp only [subtract,ok.2]
  change (if (if x &&& 255 = 11 then 0 else 1 : Nat) = 0 then
    inside slow (fast.drop 6) [] (CheckedRole.localArgs [x,y]) else fallback x y) = _
  by_cases a : x &&& 255 = 11
  · simp only [a,↓reduceIte,true_and]
    change (if (if y &&& 255 = 11 then 0 else 1 : Nat) = 0 then
      inside slow (fast.drop 12) [] (CheckedRole.localArgs [x,y]) else fallback x y) = _
    by_cases b : y &&& 255 = 11
    · simp only [b,↓reduceIte]
      refine (subLocals x y).trans ?_
      simp [fastResult]
    · simp [b]
  · simp [a]
variable {m : Type → Type} [Monad m] [LawfulMonad m] {h : Host m} {o : Numbers}
    {overflow : m Amount} {i : Image}
theorem subtract_eq (ok : accepts i = true) (c : Numeric h o overflow)
    (canonical : ∀ z, small z → o.num z = immediate z 11) (x y : Amount) :
    play (limbs h i) (subtract i (o.num x.val) (o.num y.val)) () =
      (do return o.num (← validate overflow (x.val-y.val)).val) := by
  have slowEq : play (limbs h i) (fallback (o.num x.val) (o.num y.val)) () =
      (do return o.num (← validate overflow (x.val-y.val)).val) := by
    have range : -(2^128) ≤ x.val-y.val ∧ x.val-y.val < 2^128 := by
      have a := x.property
      have b := y.property
      unfold SignedLimbs.fits at a b
      omega
    rw [fallback,arithmetic_eq ok c (limbs h i) (fun _ => rfl) (fun _ => rfl) sub x y _ range
      (c.subtract x y)]
    simp [play]
  rw [dispatch ok]
  split
  · rename_i both
    obtain ⟨sx,ex,_⟩ := c.imm x both.1
    obtain ⟨sy,ey,_⟩ := c.imm y both.2
    have range : -(2^56) ≤ x.val-y.val ∧ x.val-y.val < 2^56 := by
      unfold small at sx sy
      omega
    have eq : candidate (o.num x.val) (o.num y.val) = word (x.val-y.val) := by
      rw [candidate,ex,ey,unpack_ok _ sx,unpack_ok _ sy,sub_ok]
    unfold fastResult
    dsimp only
    rw [eq]
    split
    · rename_i good
      have tiny := (roundTrip _ range).mp good
      have fit : -(2^127) ≤ x.val-y.val ∧ x.val-y.val < 2^127 := by omega
      rw [repack,play,validate,dite_eq_left fit,pure_bind,canonical _ tiny]
    · exact slowEq
  · exact slowEq
theorem subtract_ends (ok : accepts i = true) (x y : Nat) :
    RankFrames.Ends (subtract i x y) := by
  have slowEnd : RankFrames.Ends (fallback x y) :=
    SupplyHook.arithmeticEnds _ _ _ _ fun _ => .result
  rw [dispatch ok]
  split
  · unfold fastResult
    dsimp only
    split
    · exact .result
    · exact slowEnd
  · exact slowEnd
end LockMath
