import Std
import WasmDecode

namespace WasmExpr

abbrev U := Fin (2^32)
abbrev Bytes := List UInt8

def shortSymbol (s : String) : Nat :=
  let digit (c : Char) :=
    let n := c.toNat
    if n = 95 then 1 else if n ≤ 57 then n - 48 + 2
    else if n ≤ 90 then n - 65 + 12 else n - 97 + 38
  s.toList.foldl (fun a c => a * 64 + digit c) 0 * 256 + 14

inductive Op where | add | sub | mul | div | rem
  deriving DecidableEq
inductive Cmp where | eq | ne | lt | le | gt | ge
  deriving DecidableEq
inductive Bits where | band | bor | bxor
  deriving DecidableEq

def bitValue : Bits → U → U → U
  | .band, a, b => ⟨a.val &&& b.val, Nat.and_lt_two_pow _ b.isLt⟩
  | .bor, a, b => ⟨a.val ||| b.val, Nat.or_lt_two_pow a.isLt b.isLt⟩
  | .bxor, a, b => ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩

def bitWord : Bits → Nat → Nat → Nat
  | .band, a, b => a &&& b
  | .bor, a, b => a ||| b
  | .bxor, a, b => (a ^^^ b) ||| 4

inductive Expr where
  | first | second | lit (n : U)
  | bin (op : Op) (l r : Expr)
  | bits (op : Bits) (l r : Expr)
  | branch (c : Cmp) (l r yes no : Expr)
  | applyFn (index : Nat) (l r body : Expr)

def pack (n : Nat) := n * 2^32 + 4

private theorem bit_parts (op : Bits) (a b : U) (x y : Nat)
    (hx : x / 2^32 = a.val) (hy : y / 2^32 = b.val)
    (lx : x % 2^32 = 4) (ly : y % 2^32 = 4) :
    bitWord op x y = pack (bitValue op a b).val := by
  have splitWord (x n : Nat) (h : x / 2^32 = n) (l : x % 2^32 = 4) : x = pack n := by
    unfold pack; omega
  refine splitWord _ _ ?_ ?_
  · cases op <;> simp only [bitWord,bitValue,Nat.and_div_two_pow,Nat.or_div_two_pow,
      Nat.xor_div_two_pow,hx,hy]
    change _ ||| 0 = _
    rw [Nat.or_zero]
  · cases op <;> simp only [bitWord,Nat.and_mod_two_pow,Nat.or_mod_two_pow,
      Nat.xor_mod_two_pow,lx,ly] <;> rfl

theorem bit_pack (op : Bits) (a b : U) :
    bitWord op (pack a.val) (pack b.val) = pack (bitValue op a b).val := by
  apply bit_parts <;> unfold pack <;> omega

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
  | .bits op l r => do return bitValue op (← eval x y l) (← eval x y r)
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
  | bits (op : Bits)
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
  | .bits .band => [131]
  | .bits .bor => [132]
  | .bits .bxor => [133,66,4,132]
  | .call i => 16 :: leb (i+base)
  | .enter i _ _ => 16 :: leb i
  | .seq l r => bytes base l ++ bytes base r
  | .branch c yes no => [comparison c,4,126] ++ bytes base yes ++ [5] ++ bytes base no ++ [11]

def alu (op : Op) (a b : Nat) : Option Nat :=
  match op with
  | .add => some ((a + b) % 2^64)
  | .sub => some (WasmDecode.sub64 a b)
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

abbrev Arithmetic := Op → Nat → Nat → Nat → List Nat → Result

def fast : Arithmetic := fun op _ a b s => push (checkedWord op a b) s

def runCode (applyOp : Arithmetic) (hs : List Op) (x y : Nat) : Code → List Nat → Result
  | .getFirst, s => .ok (x::s)
  | .getSecond, s => .ok (y::s)
  | .const n, s => .ok (n::s)
  | .unpack, a::s => .ok ((a >>> 32)::s)
  | .arithmetic op i, b::a::s => applyOp op (i+2) a b s
  | .bits op, b::a::s => .ok (bitWord op a b::s)
  | .call i, b::a::s =>
    match hs[i]? with
    | some op => applyOp op 2 (a >>> 32) (b >>> 32) s
    | none => .invalid
  | .enter _ _ body, b::a::s =>
    match runCode applyOp hs a b body [] with
    | .ok [v] => .ok (v::s)
    | .trap => .trap
    | _ => .invalid
  | .seq l r, s =>
    match runCode applyOp hs x y l s with
    | .ok t => runCode applyOp hs x y r t
    | .trap => .trap
    | .invalid => .invalid
  | .branch c yes no, b::a::s =>
    if test c a b then runCode applyOp hs x y yes s else runCode applyOp hs x y no s
  | _, _ => .invalid

-- Select a helper only by looking up its actual function index.
def shared (hs : List Op) (op : Op) : Option Nat :=
  if hs.idxOf op < hs.length then some (hs.idxOf op) else none

def slots (hs : List Op) : Expr → Nat
  | .bits _ l r => slots hs l + slots hs r
  | .bin op l r => slots hs l + slots hs r + (if shared hs op = none then 1 else 0)
  | .branch _ l r yes no => slots hs l + slots hs r + slots hs yes + slots hs no
  | .applyFn _ l r _ => slots hs l + slots hs r
  | _ => 0

def lower (hs : List Op) : Expr → Nat → Code
  | .first, _ => .getFirst
  | .second, _ => .getSecond
  | .lit n, _ => .const (pack n.val)
  | .bits op l r, i =>
    .seq (lower hs l i) (.seq (lower hs r (i + slots hs l)) (.bits op))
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
  cases op <;> simp only [checkedWord, alu, arith, WasmDecode.sub64]
  · rw [Nat.mod_eq_of_lt (by omega), ← Int.natCast_add, narrowNat]
  · by_cases h : a.val < b.val
    · rw [Nat.mod_eq_of_lt (by omega), box, ite_eq_left (by omega)]
      unfold encoded narrow
      rw [dite_eq_right (by omega)]
      rfl
    · rw [show 2^64 + a.val - b.val = a.val - b.val + 2^64 by omega, Nat.add_mod_right,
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
    (hl : runCode fast hs x y l s = push (encoded a) s)
    (hr : ∀ t, runCode fast hs x y r t = push (encoded b) t) :
    runCode fast hs x y (.seq l (.seq .unpack (.seq r (.seq .unpack (.arithmetic op i))))) s =
      push (encoded (do arith op (← a) (← b))) s := by
  cases a <;> cases b <;>
    simp only [runCode, hl, hr, encoded, push, Option.map_some, Option.map_none,
      Option.bind_eq_bind, Option.bind_none, Option.bind_some]
  rw [fast, unpack, unpack, checked_correct]
  rfl

theorem expression (hs : List Op) (x y : U) (e : Expr) (i : Nat) (s : List Nat) :
    runCode fast hs (pack x.val) (pack y.val) (lower hs e i) s = push (encoded (eval x y e)) s := by
  induction e generalizing x y i s with
  | first | second | lit => rfl
  | bits op l r il ir =>
    cases hl : eval x y l <;> cases hr : eval x y r <;>
      simp [lower,eval,runCode,il,ir,hl,hr,encoded,push,bit_pack]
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
        simp [runCode, il, ir, hl, hr, encoded, push, hj, unpack]
      rw [fast, checked_correct]
      rfl
    | none =>
      exact inline _ _ _ _ _ _ _ _ _ _ (il _ _ _ _) (ir _ _ _)
  | applyFn j l r body il ir ib =>
    cases hl : eval x y l <;> cases hr : eval x y r <;>
      simp [lower, eval, runCode, il, ir, hl, hr, push, encoded]
    rw [ib]
    cases eval _ _ body <;> rfl
  | branch c l r yes no il ir iy ino =>
    cases hl : eval x y l <;> cases hr : eval x y r <;>
      simp [eval, lower, runCode, il, ir, hl, hr, encoded, push, compare_pack]
    split <;> first | apply iy | apply ino

-- Exact module framing. The host metadata has XDR strings padded to four
-- bytes; WASM names instead use unpadded length-prefixed UTF-8.
def xdrName (n : Bytes) : Bytes :=
  [0,0,0,n.length.toUInt8] ++ n ++ List.replicate ((4 - n.length % 4) % 4) 0

def entryMetadata (name : Bytes) (params : List (Bytes × Bytes)) (result : Bytes) : Bytes :=
  let param := fun (n,t) => [0,0,0,0] ++ xdrName n ++ t
  [0,30,17,99,111,110,116,114,97,99,116,101,110,118,109,101,116,97,118,48,
   0,0,0,0,0,0,0,WasmTarget.protocol,0,0,0,0,0] ++
  sized ([14,99,111,110,116,114,97,99,116,115,112,101,99,118,48,0,0,0,0,0,0,0,0] ++
    xdrName name ++ [0,0,0,params.length.toUInt8] ++ params.flatMap param ++
    [0,0,0,if result.isEmpty then 0 else 1] ++ result)

def metadata (name a b : Bytes) (tag : UInt8 := 4) : Bytes :=
  let t := [0,0,0,tag]
  entryMetadata name [(a,t),(b,t)] t

def encodeOp : WasmDecode.Instruction → Bytes
  | (66,n) => const64 n
  | (65,n) => 65 :: signed (Int.bmod n (2^32)) 5
  | (op,n) => if [2,3,4].contains op then [op,n.toUInt8]
    else if [12,13,16,32,33,34].contains op then op::leb n else [op]

def singleExport (m : WasmDecode.Module) (name custom : Bytes) : Bytes :=
  let types := (m.imports.map (·.2.2) ++ m.arities).eraseDups
  let sigs := types.flatMap fun n => [96] ++ leb n ++ List.replicate n 126 ++ [1,126]
  let imports := m.imports.flatMap fun (modul,fn,n) =>
    sized modul ++ sized fn ++ [0] ++ leb (types.idxOf n)
  let code := m.bodies.flatMap fun (locals,ops) =>
    let decl := if locals = 0 then [0] else [1] ++ leb locals ++ [126]
    sized (decl ++ ops.flatMap encodeOp)
  [0,97,115,109,1,0,0,0,1] ++ sized (leb types.length ++ sigs) ++
    [2] ++ sized (leb m.imports.length ++ imports) ++
    [3] ++ sized (leb m.arities.length ++ m.arities.flatMap fun n => leb (types.idxOf n)) ++
    [7] ++ sized ([1] ++ sized name ++ [0] ++ leb m.imports.length) ++
    [10] ++ sized (leb m.bodies.length ++ code) ++ custom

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

def moduleBytes (name a b : Bytes) (index : Nat) (bodies : List Bytes) : Bytes :=
  let count := leb bodies.length
  [0,97,115,109,1,0,0,0,1,7,1,96,2,126,126,1,126,2,1,0,3] ++
    sized (count ++ List.replicate bodies.length 0) ++ [7] ++
    sized ([1] ++ sized name ++ [0] ++ leb index) ++ [10] ++
    sized (count ++ bodies.flatten) ++ metadata name a b

def Module.binary (m : Module) (name a b : Bytes) : Bytes :=
  moduleBytes name a b m.before.length (m.bodies ++ m.hs.map helper)

-- Predicate on *decoded* instructions. Independent of signed LEB, section
-- framing and instruction boundaries used by the encoder.
abbrev Ops := List WasmDecode.Instruction

def arithmeticOps (op : Op) (i : Nat) : Ops :=
  [(opcode op,0),(34,i),(66,4294967295),(86,0),(4,64),(0,0),(11,0),
   (32,i),(66,32),(134,0),(66,4),(132,0)]

def helperBody (op : Op) : WasmDecode.Body :=
  (1, [(32,0),(66,32),(136,0),(32,1),(66,32),(136,0)] ++ arithmeticOps op 2 ++ [(11,0)])

def u32Guard (i : Nat) : Ops := [(32,i),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0)]

theorem guard_execution (i : Nat) (s : List Nat) (l : WasmDecode.Locals) :
    WasmDecode.block (u32Guard i) s l =
      if l i % 2^32 = 4 then .ok s l else .trap := by
  change (if (if l i % 2^32 = 4 then 0 else 1 : Nat) = 0 then
    WasmDecode.Outcome.ok s l else .trap) = _
  split <;> rfl

private theorem finishBlock (i : Nat) (s : List Nat) (l : WasmDecode.Locals) (v : Nat) :
      WasmDecode.block (arithmeticOps .add i).tail (v::s) l =
        match box v with
        | none => .trap
        | some word => .ok (word::s) (WasmDecode.update l i v) := by
    change (if (if v > 4294967295 then 1 else 0 : Nat) = 0 then
      WasmDecode.Outcome.ok ((((WasmDecode.update l i v i <<< 32) % 2^64) ||| 4)::s) (WasmDecode.update l i v)
      else .trap) = _
    rw [show WasmDecode.update l i v i = v by simp [WasmDecode.update]]
    unfold box
    split <;> rfl

private theorem alu_step (op : Op) (c : Ops) (a b : Nat) (s : List Nat) (l : WasmDecode.Locals) :
    WasmDecode.block ((opcode op,0)::c) (b::a::s) l =
      match alu op a b with
      | none => .trap
      | some v => WasmDecode.block c (v::s) l := by
  cases op
  · rfl
  · rfl
  · rfl
  · change (if b = 0 then WasmDecode.Outcome.trap else WasmDecode.block c (a/b::s) l) = _
    unfold alu
    split <;> rfl
  · change (if b = 0 then WasmDecode.Outcome.trap else WasmDecode.block c (a%b::s) l) = _
    unfold alu
    split <;> rfl

theorem arithmetic_execution (op : Op) (i a b : Nat) (s : List Nat) (l : WasmDecode.Locals) :
    WasmDecode.block (arithmeticOps op i) (b::a::s) l =
      match alu op a b with
      | none => .trap
      | some v => match box v with
        | none => .trap
        | some word => .ok (word::s) (WasmDecode.update l i v) := by
  change WasmDecode.block ((opcode op,0)::(arithmeticOps .add i).tail) (b::a::s) l = _
  rw [alu_step]
  cases alu op a b with
  | none => rfl
  | some v => exact finishBlock i s l v

def bitOps : Bits → Ops
  | .band => [(131,0)]
  | .bor => [(132,0)]
  | .bxor => [(133,0),(66,4),(132,0)]

def instructions (base : Nat) : Code → Ops
  | .getFirst => [(32,0)]
  | .getSecond => [(32,1)]
  | .const n => [(66,n)]
  | .unpack => [(66,32),(136,0)]
  | .arithmetic op i => arithmeticOps op (i+2)
  | .bits op => bitOps op
  | .call j => [(16,base+j)]
  | .enter i _ _ => [(16,i)]
  | .seq l r => instructions base l ++ instructions base r
  | .branch c yes no => [(comparison c,0),(4,126)] ++ instructions base yes ++
      [(5,0)] ++ instructions base no ++ [(11,0)]

def Module.decoded (m : Module) (name : Bytes) : WasmDecode.Module :=
  let privateFn := fun e => (slots m.hs e, instructions m.base (lower m.hs e 0) ++ [(11,0)])
  let entry := (m.locals, u32Guard 0 ++ u32Guard 1 ++ instructions m.base m.code ++ [(11,0)])
  ⟨[], List.replicate (m.base + m.hs.length) 2, [(name,m.before.length)],
    m.before.map privateFn ++ [entry] ++ m.after.map privateFn ++ m.hs.map helperBody⟩

def machineArithmetic : Arithmetic := fun op i a b s =>
  match WasmDecode.block (arithmeticOps op i) (b::a::s) (fun _ => 0) with
  | .ok t _ => .ok t
  | .trap => .trap
  | .invalid => .invalid

theorem machine_eq : machineArithmetic = fast := by
  funext op i a b s
  rw [machineArithmetic, arithmetic_execution, fast, checkedWord]
  cases alu op a b with
  | none => rfl
  | some v => cases h : box v <;> simp [h, push]

def invoke (hs : List Op) (code : Code) (x y : Nat) : Result :=
  let l := fun (i : Nat) => if i = 0 then x else y
  match WasmDecode.block (u32Guard 0) [] l, WasmDecode.block (u32Guard 1) [] l with
  | .ok [] _, .ok [] _ => runCode machineArithmetic hs x y code []
  | .trap, _ | _, .trap => .trap
  | _, _ => .invalid

theorem invoke_eq (hs : List Op) (code : Code) (x y : Nat) :
    invoke hs code x y =
      if x % 2^32 = 4 ∧ y % 2^32 = 4 then runCode fast hs x y code [] else .trap := by
  by_cases hx : x % 2^32 = 4 <;> by_cases hy : y % 2^32 = 4 <;>
    simp [invoke, guard_execution, hx, hy, machine_eq]

-- A binary witness is a structured decoding of the *whole* module. Its
-- encoding must coincide with the input bytes, including every helper.
def Preserves (wasm name a b : Bytes) (e : Expr) : Prop :=
  ∃ m : Module, wasm = m.binary name a b ∧ WasmDecode.parse wasm = some (m.decoded name) ∧
    m.linked m.locals m.code = true ∧
    (∀ x y : U, invoke m.hs m.code (pack x.val) (pack y.val) =
      push (encoded (eval x y e)) []) ∧
    (∀ x y, x % 2^32 ≠ 4 ∨ y % 2^32 ≠ 4 → invoke m.hs m.code x y = .trap)

def compile (hs : List Op) (before after : List Expr) (e : Expr) : Module :=
  ⟨hs, before, after, slots hs e, lower hs e 0⟩

theorem preservation (wasm name a b : Bytes) (hs : List Op) (before after : List Expr) (e : Expr)
    (cert : wasm = (compile hs before after e).binary name a b)
    (parsed : WasmDecode.parse wasm = some ((compile hs before after e).decoded name))
    (links : (compile hs before after e).linked (slots hs e) (lower hs e 0) = true) :
    Preserves wasm name a b e := by
  refine ⟨compile hs before after e, cert, parsed, links, ?_, ?_⟩
  · intro x y
    rw [invoke_eq, ite_eq_left (by unfold pack; omega)]
    exact expression hs x y e 0 []
  · intro x y h
    rw [invoke_eq, ite_eq_right (by omega)]

end WasmExpr
