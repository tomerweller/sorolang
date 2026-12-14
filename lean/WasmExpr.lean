import Std

namespace WasmExpr

abbrev U := Fin (2^32)
abbrev Bytes := List UInt8
inductive Op where | add | sub | mul | div | rem
  deriving DecidableEq
inductive Cmp where | eq | ne | lt | le | gt | ge
  deriving DecidableEq
inductive Expr where
  | first | second | lit (n : U)
  | bin (op : Op) (l r : Expr)
  | branch (c : Cmp) (l r yes no : Expr)
  | applyFn (index : Nat) (l r body : Expr)

def pack (n : Nat) := n * 2^32 + 4

def narrow (n : Int) : Option U :=
  if h : 0 ≤ n ∧ n < 2^32 then some ⟨n.toNat, by omega⟩ else none

def arith (op : Op) (a b : U) : Option U :=
  match op with
  | .add => narrow (↑a.val + ↑b.val)
  | .sub => narrow (↑a.val - ↑b.val)
  | .mul => narrow (↑a.val * ↑b.val)
  | .div => if b.val = 0 then none else narrow ↑(a.val / b.val)
  | .rem => if b.val = 0 then none else narrow ↑(a.val % b.val)

def test (c : Cmp) (x y : Nat) : Bool :=
  match c with
  | .eq => decide (x = y)
  | .ne => decide (x ≠ y)
  | .lt => decide (x < y)
  | .le => decide (x ≤ y)
  | .gt => decide (x > y)
  | .ge => decide (x ≥ y)

def eval (x y : U) : Expr → Option U
  | .first => some x
  | .second => some y
  | .lit n => some n
  | .bin op l r => do arith op (← eval x y l) (← eval x y r)
  | .applyFn _ l r body => do eval (← eval x y l) (← eval x y r) body
  | .branch c l r yes no => do
    let a ← eval x y l
    let b ← eval x y r
    if test c a.val b.val then eval x y yes else eval x y no

-- Unsigned section sizes and signed i64.const immediates. Arithmetic on
-- bytes is only used for the low seven bits of a LEB group.
def leb (n : Nat) : Bytes :=
  if h : n < 128 then [n.toUInt8]
  else (128 + n % 128).toUInt8 :: leb (n / 128)
termination_by n

def signed (n : Int) : Nat → Bytes
  | 0 => []
  | k+1 =>
    let low := (n % 128).toNat
    if -64 ≤ n ∧ n < 64 then [low.toUInt8]
    else (128 + low).toUInt8 :: signed (n / 128) k

def const64 (n : Nat) : Bytes := 66 :: signed (Int.bmod n (2^64)) 10
def sized (xs : Bytes) := leb xs.length ++ xs

def opcode : Op → UInt8
  | .add => 124 | .sub => 125 | .mul => 126 | .div => 128 | .rem => 130

def comparison : Cmp → UInt8
  | .eq => 81 | .ne => 82 | .lt => 84 | .le => 88 | .gt => 86 | .ge => 90

-- The scratch local is live only between tee and get in this block.
-- It never aliases a parameter. Neither arm of the guard writes a local.
def finish (op : Op) (slot : Nat) : Bytes :=
  [opcode op,34] ++ leb slot ++ [66,255,255,255,255,15,86,4,64,0,11,32] ++
  leb slot ++ [66,32,134,66,4,132]

def helper (op : Op) : Bytes :=
  sized ([1,1,126,32,0,66,32,136,32,1,66,32,136] ++ finish op 2 ++ [11])

-- Stack fragments have two interpretations: exact binary encoding and
-- execution. Sequencing preserves the caller's stack beneath the operands.
inductive Code where
  | getFirst | getSecond | const (word : Nat)
  | unpack
  | arithmetic (op : Op) (scratch : Nat)
  | call (index : Nat)
  | enter (index locals : Nat) (body : Code)
  | seq (left right : Code)
  | branch (c : Cmp) (yes no : Code)

def bytes (base : Nat) : Code → Bytes
  | .getFirst => [32,0]
  | .getSecond => [32,1]
  | .const n => const64 n
  | .unpack => [66,32,136]
  | .arithmetic op slot => finish op (2 + slot)
  | .call i => 16 :: leb (i+base)
  | .enter i _ _ => 16 :: leb i
  | .seq l r => bytes base l ++ bytes base r
  | .branch c yes no => [comparison c,4,126] ++ bytes base yes ++ [5] ++ bytes base no ++ [11]

def alu (op : Op) (a b : Nat) : Option Nat :=
  match op with
  | .add => some ((a + b) % 2^64)
  | .sub => some ((a + 2^64 - b) % 2^64)
  | .mul => some ((a * b) % 2^64)
  | .div => if b = 0 then none else some (a / b)
  | .rem => if b = 0 then none else some (a % b)

def box (t : Nat) : Option Nat :=
  if t > 4294967295 then none else some (((t <<< 32) % 2^64) ||| 4)

def checkedWord (op : Op) (a b : Nat) : Option Nat :=
  match alu op a b with
  | none => none
  | some t => box t

inductive Result where
  | ok (stack : List Nat)
  | trap
  | invalid

def push (v : Option Nat) (s : List Nat) : Result :=
  match v with
  | some n => .ok (n::s)
  | none => .trap

def exec (hs : List Op) (x y : Nat) : Code → List Nat → Result
  | .getFirst, s => .ok (x::s)
  | .getSecond, s => .ok (y::s)
  | .const n, s => .ok (n::s)
  | .unpack, a::s => .ok ((a >>> 32)::s)
  | .arithmetic op _, b::a::s => push (checkedWord op a b) s
  | .call i, b::a::s =>
    match hs[i]? with
    | some op => push (checkedWord op (a >>> 32) (b >>> 32)) s
    | none => .invalid
  | .enter _ _ body, b::a::s =>
    match exec hs a b body [] with
    | .ok [v] => .ok (v::s)
    | .trap => .trap
    | _ => .invalid
  | .seq l r, s =>
    match exec hs x y l s with
    | .ok t => exec hs x y r t
    | .trap => .trap
    | .invalid => .invalid
  | .branch c yes no, b::a::s =>
    if test c a b then exec hs x y yes s else exec hs x y no s
  | _, _ => .invalid

-- Select a helper only by looking up its actual function index.
def shared (hs : List Op) (op : Op) : Option Nat :=
  if hs.idxOf op < hs.length then some (hs.idxOf op) else none

def slots (hs : List Op) : Expr → Nat
  | .bin op l r => slots hs l + slots hs r + (if shared hs op = none then 1 else 0)
  | .branch _ l r yes no => slots hs l + slots hs r + slots hs yes + slots hs no
  | .applyFn _ l r _ => slots hs l + slots hs r
  | _ => 0

def lower (hs : List Op) : Expr → Nat → Code
  | .first, _ => .getFirst
  | .second, _ => .getSecond
  | .lit n, _ => .const (pack n.val)
  | .applyFn j l r body, i =>
    .seq (lower hs l i) (.seq (lower hs r (i + slots hs l))
      (.enter j (slots hs body) (lower hs body 0)))
  | .bin op l r, i =>
    let a := lower hs l i
    let b := lower hs r (i + slots hs l)
    match shared hs op with
    | some j => .seq a (.seq b (.call j))
    | none => .seq a (.seq .unpack (.seq b (.seq .unpack
        (.arithmetic op (i + slots hs l + slots hs r)))))
  | .branch c l r yes no, i =>
    let j := i + slots hs l
    let k := j + slots hs r
    .seq (lower hs l i) (.seq (lower hs r j)
      (.branch c (lower hs yes k) (lower hs no (k + slots hs yes))))

private theorem retag (n : Nat) (h : n ≤ 4294967295) :
    ((n <<< 32) % 2^64 ||| 4) = pack n := by
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  change (n * 4294967296 ||| 4) = _
  have hi := Nat.or_div_two_pow (a := n * 4294967296) (b := 4) (n := 32)
  have lo := Nat.or_mod_two_pow (a := n * 4294967296) (b := 4) (n := 32)
  simp [Nat.reducePow] at hi lo
  unfold pack
  omega

def encoded (v : Option U) := v.map (fun n => pack n.val)

private theorem narrowNat (n : Nat) : box n = encoded (narrow n) := by
  unfold box encoded narrow
  split <;> split <;> try omega
  · rfl
  · rw [retag _ (by omega)]; rfl

theorem checked_correct (op : Op) (a b : U) :
    checkedWord op a.val b.val = encoded (arith op a b) := by
  have prod := Nat.mul_le_mul (Nat.le_of_lt_succ (show a.val < 4294967295 + 1 from a.isLt))
    (Nat.le_of_lt_succ (show b.val < 4294967295 + 1 from b.isLt))
  cases op <;> simp only [checkedWord, alu, arith]
  · rw [Nat.mod_eq_of_lt (by omega), ← Int.natCast_add, narrowNat]
  · by_cases h : a.val < b.val
    · rw [Nat.mod_eq_of_lt (by omega), box, ite_eq_left (by omega)]
      unfold encoded narrow
      rw [dite_eq_right (by omega)]
      rfl
    · rw [show a.val + 2^64 - b.val = a.val - b.val + 2^64 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), ← Int.ofNat_sub (by omega), narrowNat]
  · rw [Nat.mod_eq_of_lt (by omega), ← Int.natCast_mul, narrowNat]
  all_goals
    by_cases h : b.val = 0
    · simp [h, encoded]
    · simp only [h, ↓reduceIte, narrowNat]

private theorem unpack (n : Nat) : pack n >>> 32 = n := by
  rw [Nat.shiftRight_eq_div_pow]
  unfold pack
  omega

theorem compare_pack (c : Cmp) (a b : Nat) :
    test c (pack a) (pack b) = test c a b := by
  cases c <;> simp [test, pack] <;> omega

set_option maxHeartbeats 1000000

private theorem inline (hs : List Op) (x y : Nat) (l r : Code) (op : Op) (i : Nat)
    (s : List Nat) (a b : Option U)
    (hl : exec hs x y l s = push (encoded a) s)
    (hr : ∀ t, exec hs x y r t = push (encoded b) t) :
    exec hs x y (.seq l (.seq .unpack (.seq r (.seq .unpack (.arithmetic op i))))) s =
      push (encoded (do arith op (← a) (← b))) s := by
  cases a <;> cases b <;>
    simp only [exec, hl, hr, encoded, push, Option.map_some, Option.map_none,
      Option.bind_eq_bind, Option.bind_none, Option.bind_some]
  rw [unpack, unpack, checked_correct]
  rfl

theorem expression (hs : List Op) (x y : U) (e : Expr) (i : Nat) (s : List Nat) :
    exec hs (pack x.val) (pack y.val) (lower hs e i) s = push (encoded (eval x y e)) s := by
  induction e generalizing x y i s with
  | first | second | lit => rfl
  | bin op l r il ir =>
    simp only [lower, eval]
    cases h : shared hs op with
    | some j =>
      have hj : hs[j]? = some op := by
        unfold shared at h
        split at h
        · cases h
          rw [List.getElem?_eq_getElem (by assumption), List.getElem_idxOf (by assumption)]
        · contradiction
      cases hl : eval x y l <;> cases hr : eval x y r <;>
        simp [exec, il, ir, hl, hr, encoded, push, hj, unpack]
      rw [checked_correct]
      rfl
    | none =>
      exact inline _ _ _ _ _ _ _ _ _ _ (il _ _ _ _) (ir _ _ _)
  | applyFn j l r body il ir ib =>
    cases hl : eval x y l <;> cases hr : eval x y r <;>
      simp [lower, eval, exec, il, ir, hl, hr, push, encoded]
    rw [ib]
    cases eval _ _ body <;> rfl
  | branch c l r yes no il ir iy ino =>
    cases hl : eval x y l <;> cases hr : eval x y r <;>
      simp [eval, lower, exec, il, ir, hl, hr, encoded, push, compare_pack]
    split <;> first | apply iy | apply ino

-- Exact module framing. The host metadata has XDR strings padded to four
-- bytes; WASM names instead use unpadded length-prefixed UTF-8.
def xdrName (n : Bytes) : Bytes :=
  [0,0,0,n.length.toUInt8] ++ n ++ List.replicate ((4 - n.length % 4) % 4) 0

def metadata (name a b : Bytes) : Bytes :=
  let param := fun n => [0,0,0,0] ++ xdrName n ++ [0,0,0,4]
  [0,30,17,99,111,110,116,114,97,99,116,101,110,118,109,101,116,97,118,48,
   0,0,0,0,0,0,0,30,0,0,0,0,0] ++
  sized ([14,99,111,110,116,114,97,99,116,115,112,101,99,118,48,0,0,0,0,0,0,0,0] ++
    xdrName name ++ [0,0,0,2] ++ param a ++ param b ++ [0,0,0,1,0,0,0,4])

def functionBytes (base locals : Nat) (body : Code) (entry : Bool) : Bytes :=
  let decl : Bytes := if locals = 0 then [0] else [1] ++ leb locals ++ [126]
  let guard := fun (i : UInt8) => [32,i,167,65,4,71,4,64,0,11]
  let guards := if entry then guard 0 ++ guard 1 else []
  sized (decl ++ guards ++ bytes base body ++ [11])

structure Module where
  hs : List Op
  before : List Expr
  after : List Expr
  locals : Nat
  code : Code

def Module.base (m : Module) := m.before.length + 1 + m.after.length

def Module.privateBody (m : Module) (e : Expr) : Bytes :=
  functionBytes m.base (slots m.hs e) (lower m.hs e 0) false

def Module.bodies (m : Module) :=
  m.before.map m.privateBody ++ [functionBytes m.base m.locals m.code true] ++
    m.after.map m.privateBody

-- Calls carry a finite execution tree. At every call site check that the
-- body used for execution is exactly the function at the serialized index.
def Module.linked (m : Module) (locals : Nat) : Code → Bool
  | .enter i n body =>
    i != m.before.length &&
    m.bodies[i]? == some (functionBytes m.base n body false) &&
    m.linked n body
  | .seq l r | .branch _ l r => m.linked locals l && m.linked locals r
  | .call i => decide (i < m.hs.length)
  | .arithmetic _ i => decide (i < locals)
  | .const n => decide (n < 2^64)
  | _ => true

def Module.binary (m : Module) (name a b : Bytes) : Bytes :=
  let count := leb (m.base + m.hs.length)
  [0,97,115,109,1,0,0,0,1,7,1,96,2,126,126,1,126,2,1,0,3] ++
    sized (count ++ List.replicate (m.base + m.hs.length) 0) ++ [7] ++
    sized ([1] ++ sized name ++ [0] ++ leb m.before.length) ++ [10] ++
    sized (count ++ m.bodies.flatten ++ m.hs.flatMap helper) ++ metadata name a b

def invoke (hs : List Op) (code : Code) (x y : Nat) : Result :=
  if x % 2^32 = 4 ∧ y % 2^32 = 4 then exec hs x y code [] else .trap

-- A binary witness is a structured decoding of the *whole* module. Its
-- encoding must coincide with the input bytes, including every helper.
def Preserves (wasm name a b : Bytes) (e : Expr) : Prop :=
  ∃ m : Module, wasm = m.binary name a b ∧ m.linked m.locals m.code = true ∧
    (∀ x y : U, invoke m.hs m.code (pack x.val) (pack y.val) =
      push (encoded (eval x y e)) []) ∧
    (∀ x y, x % 2^32 ≠ 4 ∨ y % 2^32 ≠ 4 → invoke m.hs m.code x y = .trap)

def compile (hs : List Op) (before after : List Expr) (e : Expr) : Module :=
  ⟨hs, before, after, slots hs e, lower hs e 0⟩

theorem preservation (wasm name a b : Bytes) (hs : List Op) (before after : List Expr) (e : Expr)
    (cert : wasm = (compile hs before after e).binary name a b)
    (links : (compile hs before after e).linked (slots hs e) (lower hs e 0) = true) :
    Preserves wasm name a b e := by
  refine ⟨compile hs before after e, cert, links, ?_, ?_⟩
  · intro x y
    rw [invoke, ite_eq_left (by unfold pack; omega)]
    exact expression hs x y e 0 []
  · intro x y h
    rw [invoke, ite_eq_right (by omega)]

end WasmExpr
