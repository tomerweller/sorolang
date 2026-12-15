import PointBody
namespace PointRuntime
open WasmExecution WasmDecode WideCompare PointGuards PointBody
open WasmExpr (pack)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def modulus : Nat := 21888242871839275222246405745257275088548364400416034343698204186575808495617
theorem assembled : limbs.foldl (fun n limb => n*2^64+limb) 0 = modulus := by decide +kernel
def fieldMul (x y : Nat) := (x*y)%modulus
def fieldSub (x y : Nat) := ((Int.ofNat x - Int.ofNat y) % Int.ofNat modulus).toNat
def square (y : Nat) := fieldMul y y
def rhs (x : Nat) := fieldSub (fieldMul (square x) x) 17
def number (bs : List UInt8) := bs.foldl (fun n b => 256*n + b.toNat) 0
def left (bs : List UInt8) := number (bs.take 32)
def right (bs : List UInt8) := number ((bs.drop 32).take 32)
def eval (reject : Nat → m Nat) [Pure m] (x y : Nat) : m Nat :=
  if x = 0 ∧ y = 0 then reject 3302
  else if x < modulus ∧ y < modulus then
    if square y = rhs x then pure 2 else reject 3303
  else reject 3303

variable {m : Type → Type} [Monad m] [LawfulMonad m] {σ : Type}
  {h : Runtime m σ} {st : σ} {failWith : Nat → m Nat}
structure Operand (n word : Nat) (p v : Nat) (h : Runtime m σ) (st : σ) : Prop where
  first : Represents n word
  second : Represents p v
  compare : CompareLaw h st n p word v

structure Arithmetic (h : Runtime m σ) (st : σ) (x y a b : Nat) where
  yy : Nat
  xx : Nat
  xxx : Nat
  result : Nat
  y2 : h.call mul [b,b] st = pure (yy,st)
  x2 : h.call mul [a,a] st = pure (xx,st)
  xxValue : Represents (square x) xx
  x3 : h.call mul [xx,a] st = pure (xxx,st)
  xxxValue : Represents (fieldMul (square x) x) xxx
  diff : h.call sub [xxx,4364] st = pure (result,st)
  values : Operand (square y) yy (rhs x) result h st

structure Laws (h : Runtime m σ) (st : σ) (failWith : Nat → m Nat)
    (point : Nat) (bs : List UInt8) where
  x : Nat
  y : Nat
  r : Nat
  lo : Nat
  hi : Nat
  first : h.call slice [point,pack 0,pack 32] st = pure (lo,st)
  second : h.call slice [point,pack 32,pack 64] st = pure (hi,st)
  xBytes : h.call fromBE [lo] st = pure (x,st)
  yBytes : h.call fromBE [hi] st = pure (y,st)
  prime : h.call parts limbs st = pure (r,st)
  xZero : Operand (left bs) x 0 12 h st
  yZero : left bs = 0 → Operand (right bs) y 0 12 h st
  xRange : ¬(left bs = 0 ∧ right bs = 0) → Operand (left bs) x modulus r h st
  yRange : ¬(left bs = 0 ∧ right bs = 0) → left bs < modulus → Operand (right bs) y modulus r h st
  arithmetic : ¬(left bs = 0 ∧ right bs = 0) → left bs < modulus → right bs < modulus →
    Arithmetic h st (left bs) (right bs) x y
  failure : ∀ e, e = 3302 ∨ e = 3303 →
    h.call fail [errorWord e] st = (do let _ ← failWith e; pure (2,st))
  stops : ∀ e, e = 3302 ∨ e = 3303 → ∀ k : Nat → m Nat, (failWith e >>= k) = failWith e

theorem checked_eq (c : Operand x a y b h st) (t : Test) (k : Nat → Trace) :
    play h (check t a b k) st = play h (k (result t x y)) st :=
  agreement h st t c.first c.second c.compare k k (fun w => play h (k w) st)
    (fun _ => rfl) (fun _ => rfl)
theorem reject_eq (c : Laws h st failWith point bs) (e : Nat) (he : e = 3302 ∨ e = 3303) :
    play h (reject e) st = failWith e := by
  simp only [reject,play,c.failure e he,bind_assoc,pure_bind,c.stops e he]

theorem equation_eq (c : Laws h st failWith point bs)
    (ar : Arithmetic h st x y a b) :
    play h (equation a b 4364) st =
      if square y = rhs x then pure 2 else failWith 3303 := by
  simp only [equation,play,ar.y2,ar.x2,ar.x3,ar.diff,pure_bind]
  rw [checked_eq ar.values]
  by_cases eq : square y = rhs x <;>
    simp [result,eq,reject_eq c 3303 (.inr rfl),play]

theorem range_eq (c : Laws h st failWith point bs) (nz : ¬(left bs = 0 ∧ right bs = 0)) :
    play h (guardTrace false c.x c.y c.r 3303 (equation c.x c.y 4364)) st =
      eval failWith (left bs) (right bs) := by
  simp only [guardTrace,Bool.false_eq_true,↓reduceIte,eval,nz]
  rw [checked_eq (c.xRange nz)]
  by_cases hx : left bs < modulus
  · simp [result,hx,checked_eq (c.yRange nz hx)]
    by_cases hy : right bs < modulus
    · simp [hy,equation_eq c (c.arithmetic nz hx hy)]
    · simp [hy,reject_eq c 3303 (.inr rfl)]
  · simp [result,hx,reject_eq c 3303 (.inr rfl)]

theorem agreement (c : Laws h st failWith point bs) :
    play h (requests point) st = eval failWith (left bs) (right bs) := by
  simp only [requests,PointBody.read,play,c.first,c.second,c.xBytes,c.yBytes,c.prime,pure_bind,checked]
  rw [guardTrace,checked_eq c.xZero]
  by_cases hx : left bs = 0
  · simp [result,hx,checked_eq (c.yZero hx)]
    by_cases hy : right bs = 0
    · simp [hy,reject_eq c 3302 (.inl rfl),eval]
    · have nz : ¬(left bs = 0 ∧ right bs = 0) := fun h => hy h.2
      simp [hy,range_eq c nz,hx]
  · have nz : ¬(left bs = 0 ∧ right bs = 0) := fun h => hx h.1
    simp [result,hx,range_eq c nz]

abbrev Ends := Terminates (fun _ _ _ => True)
theorem check_done (t : Test) (a b : Nat) (k : Nat → Trace) (done : ∀ w, Ends (k w)) :
    Ends (check t a b k) := by
  unfold check compareTrace
  split
  · exact done _
  · exact .request fun _ _ => done _
theorem guard_done (either : Bool) (x y z e : Nat) (k : Trace) (done : Ends k) :
    Ends (guardTrace either x y z e k) := by
  have bad : Ends (reject e) := .request fun _ _ => .trap
  apply check_done
  intro w
  split
  · apply check_done
    intro v
    split <;> assumption
  · split <;> assumption
theorem ends (point : Nat) : Ends (requests point) := by
  refine .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ =>
    .request fun _ _ => ?_
  apply guard_done
  apply guard_done
  refine .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ => ?_
  apply check_done
  intro w
  split
  · exact .request fun _ _ => .trap
  · exact .result
end PointRuntime
