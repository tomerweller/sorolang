import WasmExpr

/- Signed payloads: arithmetic right-shift of the input word, signed
   64-bit arithmetic, then a wrap and sign-extension equality check. -/
namespace WasmSigned
open WasmExpr

def Fits (x : Int) := -(2^31) ≤ x ∧ x < 2^31
abbrev I := { x : Int // Fits x }

def pack32 (x : Int) : Nat := (x % 2^32).toNat * 2^32 + 5
def shift32 (word : Nat) : Int := (Int.ofNat word).bmod (2^64) / 2^32

private theorem shifted (x : Int) (h : Fits x) :
    ((x % 4294967296) * 4294967296 + 5).bmod 18446744073709551616 / 4294967296 = x := by
  unfold Fits at h
  rw [Int.bmod_def]
  split <;> omega

theorem unpack (x : I) : shift32 (pack32 x.val) = x.val := by
  have pos : 0 ≤ x.val % 2^32 := Int.emod_nonneg _ (by decide)
  unfold shift32 pack32
  rw [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg pos]
  exact shifted x.val x.property

theorem signExtension (x : Int) : x.bmod (2^32) = x ↔ Fits x := by
  unfold Fits
  rw [Int.bmod_def]
  split <;> omega

def result (op : Op) (x y : Int) : Int :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x.tdiv y
  | .rem => x.tmod y

theorem no_wrap (op : Op) (x y : I) :
    (result op x.val y.val).bmod (2^64) = result op x.val y.val := by
  obtain ⟨x,hx⟩ := x
  obtain ⟨y,hy⟩ := y
  unfold Fits at hx hy
  have product := Nat.mul_le_mul (show x.natAbs ≤ 2^31 by omega) (show y.natAbs ≤ 2^31 by omega)
  rw [← Int.natAbs_mul] at product
  have quot : (x.tdiv y).natAbs ≤ x.natAbs := by
    rw [Int.natAbs_tdiv]; exact Nat.div_le_self _ _
  have rem : (x.tmod y).natAbs ≤ x.natAbs := by
    rw [Int.natAbs_tmod]; exact Nat.mod_le _ _
  have bound (z : Int) (h : -(2^63) ≤ z ∧ z < 2^63) : z.bmod (2^64) = z := by
    rw [Int.bmod_def]
    split <;> omega
  apply bound
  cases op <;> simp only [result] <;> omega

def checkedResult (op : Op) (x y : Int) : Option Int :=
  if (op = .div ∨ op = .rem) ∧ y = 0 then none else
  let z := result op x y
  if -(2^31) ≤ z ∧ z < 2^31 then some z else none

def same32 (z : Int) : Bool := decide (z.bmod (2^32) = z)
def wrap64 (z : Int) : Int := z.bmod (2^64)

def execute (op : Op) (a b : Nat) : Option Nat :=
  let x := shift32 a
  let y := shift32 b
  if (op = .div ∨ op = .rem) ∧ y = 0 then none else
  if op = .div ∧ x = -(2^63) ∧ y = -1 then none else
  let z := wrap64 (result op x y)
  if same32 z then some (pack32 z) else none

theorem preservation (op : Op) (x y : I) :
    execute op (pack32 x.val) (pack32 y.val) =
      (checkedResult op x.val y.val).map pack32 := by
  have hx := x.property
  unfold Fits at hx
  have ne : x.val ≠ -(2^63) := by omega
  simp only [execute, unpack, ne, false_and, and_false, ↓reduceIte, wrap64, no_wrap,
    same32, decide_eq_true_eq, signExtension, Fits, checkedResult]
  split
  · rfl
  · split <;> rfl

inductive Tree where
  | first | second | lit (n : I)
  | bin (op : Op) (l r : Tree)

def narrow32 (n : Int) : Option I :=
  if h : -(2^31) ≤ n ∧ n < 2^31 then some ⟨n,h⟩ else none

def apply32 (op : Op) (x y : Int) : Option I :=
  if (op = .div ∨ op = .rem) ∧ y = 0 then none else narrow32 (result op x y)

def source (x y : I) : Tree → Option I
  | .first => some x
  | .second => some y
  | .lit n => some n
  | .bin op l r => do apply32 op (← source x y l).val (← source x y r).val

def target (x y : Nat) : Tree → Option Nat
  | .first => some x
  | .second => some y
  | .lit n => some (pack32 n.val)
  | .bin op l r => do execute op (← target x y l) (← target x y r)

def encode (n : I) := pack32 n.val

theorem tree_correct (x y : I) (t : Tree) :
    target (encode x) (encode y) t = (source x y t).map encode := by
  induction t with
  | first | second | lit => rfl
  | bin op l r il ir =>
    simp only [target, source, il, ir]
    cases source x y l <;> cases source x y r <;> try rfl
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, encode, preservation,
      checkedResult, apply32, narrow32]
    split
    · rfl
    · split <;> rfl

def operation : Op → UInt8
  | .add => 124 | .sub => 125 | .mul => 126 | .div => 127 | .rem => 129

def emit : Tree → Nat → Nat × Ops
  | .first, i => (i,[(32,0)])
  | .second, i => (i,[(32,1)])
  | .lit n, i => (i,[(66,encode n)])
  | .bin op l r, i =>
    let (j,a) := emit l i
    let (k,b) := emit r j
    (k+1,a ++ [(66,32),(135,0)] ++ b ++ [(66,32),(135,0),(operation op,0),
      (34,k),(167,0),(172,0),(32,k),(82,0),(4,64),(0,0),(11,0),(32,k),
      (66,32),(134,0),(66,5),(132,0)])

def body (t : Tree) : WasmDecode.Body :=
  let guardOps : Nat → Ops := fun i => [(32,i),(167,0),(65,5),(71,0),(4,64),(0,0),(11,0)]
  let (k,c) := emit t 2
  (k-2,guardOps 0 ++ guardOps 1 ++ c ++ [(11,0)])

def decoded (name : Bytes) (t : Tree) : WasmDecode.Module :=
  ⟨[],[2],[(name,0)],[body t]⟩

def serialize : WasmDecode.Instruction → Bytes
  | (66,n) => const64 n
  | (65,n) => 65 :: signed n 5
  | (32,n) => 32 :: leb n
  | (34,n) => 34 :: leb n
  | (4,n) => [4,n.toUInt8]
  | (op,_) => [op]

def binary (name a b : Bytes) (t : Tree) : Bytes :=
  let (n,code) := body t
  let locals := if n = 0 then [0] else [1] ++ leb n ++ [126]
  [0,97,115,109,1,0,0,0,1,7,1,96,2,126,126,1,126,2,1,0,3,2,1,0,7] ++
    sized ([1] ++ sized name ++ [0,0]) ++ [10] ++
    sized ([1] ++ sized (locals ++ code.flatMap serialize)) ++ metadata name a b 5

-- Interpret decoded instructions. A scratch value is live only between
-- local.tee and the second local.get; reject aliasing either parameter.
inductive Value where
  | word (n : Nat)
  | payload (n : Int)

inductive Outcome where
  | ok (n : Nat)
  | trap
  | invalid

def run (x y : Nat) : Ops → List Value → Outcome
  | [(11,0)], [.word w] => .ok w
  | (32,0)::c, s => run x y c (.word x::s)
  | (32,1)::c, s => run x y c (.word y::s)
  | (66,n)::c, s => run x y c (.word n::s)
  | (135,0)::c, .word 32::.word w::s => run x y c (.payload (shift32 w)::s)
  | (124,0)::c, .payload b::.payload a::s => run x y c (.payload (wrap64 (a+b))::s)
  | (125,0)::c, .payload b::.payload a::s => run x y c (.payload (wrap64 (a-b))::s)
  | (126,0)::c, .payload b::.payload a::s => run x y c (.payload (wrap64 (a*b))::s)
  | (127,0)::c, .payload b::.payload a::s =>
    if b = 0 then .trap else if a = -(2^63) ∧ b = -1 then .trap
    else run x y c (.payload (wrap64 (a.tdiv b))::s)
  | (129,0)::c, .payload b::.payload a::s =>
    if b = 0 then .trap else run x y c (.payload (wrap64 (a.tmod b))::s)
  | (34,i)::(167,0)::(172,0)::(32,j)::(82,0)::(4,64)::(0,0)::(11,0)::(32,k)::
      (66,32)::(134,0)::(66,5)::(132,0)::c, .payload v::s =>
    if i ≥ 2 ∧ i = j ∧ i = k then
      if same32 v then run x y c (.word (pack32 v)::s) else .trap
    else .invalid
  | (167,0)::(65,5)::(71,0)::(4,64)::(0,0)::(11,0)::c, .word w::s =>
    if w % 2^32 = 5 then run x y c s else .trap
  | _, _ => .invalid

theorem fresh (t : Tree) (i : Nat) : i ≤ (emit t i).1 := by
  induction t generalizing i with
  | first | second | lit => exact Nat.le_refl _
  | bin op l r il ir =>
    simp only [emit]
    exact Nat.le_succ_of_le (Nat.le_trans (il i) (ir _))

def tailOps (op : Op) (k : Nat) : Ops :=
  [(operation op,0),(34,k),(167,0),(172,0),(32,k),(82,0),(4,64),(0,0),(11,0),
    (32,k),(66,32),(134,0),(66,5),(132,0)]

def resume (x y : Nat) (c : Ops) (s : List Value) : Option Nat → Outcome
  | none => .trap
  | some w => run x y c (.word w::s)

private theorem check_run (x y : Nat) (v : Int) (c : Ops) (s : List Value) :
    (if same32 v then run x y c (.word (pack32 v)::s) else .trap) =
      resume x y c s (if same32 v then some (pack32 v) else none) := by
  split <;> rfl

theorem finish_run (x y a b k : Nat) (hk : k ≥ 2) (op : Op) (c : Ops) (s : List Value) :
    run x y (tailOps op k ++ c) (.payload (shift32 b)::.payload (shift32 a)::s) =
      resume x y c s (execute op a b) := by
  cases op <;> simp [tailOps, operation, run, execute, result, hk]
  case div =>
    split
    · rfl
    · split
      · rfl
      · exact check_run _ _ _ _ _
  case rem =>
    split
    · rfl
    · exact check_run _ _ _ _ _
  all_goals exact check_run _ _ _ _ _

theorem run_emit (x y : Nat) (t : Tree) (i : Nat) (hi : 2 ≤ i) (c : Ops) (s : List Value) :
    run x y ((emit t i).2 ++ c) s =
      resume x y c s (target x y t) := by
  induction t generalizing i c s with
  | first | second | lit => rfl
  | bin op l r il ir =>
    let j := (emit l i).1
    let k := (emit r j).1
    have hj : 2 ≤ j := Nat.le_trans hi (fresh l i)
    have hk : 2 ≤ k := Nat.le_trans hj (fresh r j)
    simp only [emit, List.append_assoc, List.cons_append, List.nil_append, target]
    rw [il i hi]
    cases target x y l with
    | none => rfl
    | some a =>
      change run x y ((emit r j).2 ++ (66,32)::(135,0)::(tailOps op k ++ c)) (.payload (shift32 a)::s) = _
      rw [ir j hj]
      cases target x y r with
      | none => rfl
      | some b => exact finish_run x y a b k hk op c s

theorem run_body (x y : Nat) (t : Tree) :
    run x y (body t).2 [] =
      if x % 2^32 = 5 ∧ y % 2^32 = 5 then
        match target x y t with
        | none => .trap
        | some w => .ok w
      else .trap := by
  change (if x % 2^32 = 5 then
    (if y % 2^32 = 5 then run x y ((emit t 2).2 ++ [(11,0)]) [] else .trap) else .trap) = _
  rw [run_emit _ _ _ _ (by decide)]
  by_cases hx : x % 2^32 = 5 <;> by_cases hy : y % 2^32 = 5 <;>
    simp [hx,hy] <;> cases target x y t <;> rfl

def invoke (wasm : Bytes) (x y : Nat) : Outcome :=
  match WasmDecode.parse wasm with
  | some ⟨[],[2],[(_,0)],[(_,code)]⟩ => run x y code []
  | _ => .invalid

theorem invoke_eq {wasm name : Bytes} {t : Tree}
    (parsed : WasmDecode.parse wasm = some (decoded name t)) (x y : Nat) :
    invoke wasm x y =
      if x % 2^32 = 5 ∧ y % 2^32 = 5 then
        match target x y t with
        | none => .trap
        | some w => .ok w
      else .trap := by
  rw [invoke, parsed]
  exact run_body x y t

theorem tag (n : I) : encode n % 2^32 = 5 := by
  unfold encode pack32
  omega

end WasmSigned
