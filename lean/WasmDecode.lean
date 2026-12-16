import Std
import WasmTarget

/- Binary reader for the certificate subset. All reads are
   bounded by the enclosing section/body. Unknown sections and opcodes
   fail closed. No encoder or compiler layout offsets are used here. -/
namespace WasmDecode

abbrev Bytes := List UInt8
abbrev Parser (α : Type) := Bytes → Option (α × Bytes)

def readLEB (signed : Bool) : Nat → Parser Int
  | fuel+1, b::rest => do
    let n := b.toNat
    if n < 128 then
      return (if signed && n ≥ 64 then (n : Int) - 128 else n, rest)
    let (hi,tail) ← readLEB signed fuel rest
    return (hi * 128 + (n - 128 : Nat), tail)
  | _, _ => none

def u32 : Parser Nat := fun bytes => do
  let (n,rest) ← readLEB false 5 bytes
  guard (n < 2^32)
  return (n.toNat, rest)

def chunk : Parser Bytes := fun bytes => do
  let (n,rest) ← u32 bytes
  let payload := rest.take n
  guard (payload.length == n)
  return (payload, rest.drop n)

def readSection (tag : UInt8) : Parser Bytes
  | b::bs => if b = tag then chunk bs else none
  | [] => none

def many (p : Parser α) : Nat → Parser (List α)
  | 0, bs => some ([], bs)
  | k+1, bs => do
    let (x,bs) ← p bs
    let (xs,bs) ← many p k bs
    return (x::xs,bs)

def vector (p : Parser α) (bytes : Bytes) : Option (List α) := do
  let (n,bs) ← u32 bytes
  let (items,[]) ← many p n bs | none
  return items

def functionType : Parser Nat
  | 96::bs => do
    let (params,1::126::rest) ← chunk bs | none
    guard (params.all (· == 126))
    return (params.length,rest)
  | _ => none

abbrev Import := Bytes × Bytes × Nat
abbrev Export := Bytes × Nat

def imported : Parser Import := fun bs => do
  let (m,bs) ← chunk bs
  let (f,0::bs) ← chunk bs | none
  let (i,rest) ← u32 bs
  return ((m,f,i),rest)

def exported : Parser Export := fun bs => do
  let (name,0::bs) ← chunk bs | none
  let (i,rest) ← u32 bs
  return ((name,i),rest)

-- An immediate is stored as its unsigned bit pattern, including for
-- negative i32.const and i64.const. The opcode determines its width.
abbrev Instruction := UInt8 × Nat

def immediate (op : UInt8) : Parser Nat := fun bs => do
  match op with
  | 55 =>
    let (3,bs) ← u32 bs | none
    let (0,bs) ← u32 bs | none
    return (0,bs)
  | 12 | 13 | 16 | 32 | 33 | 34 => u32 bs
  | 65 | 66 =>
    let width := if op == 65 then 32 else 64
    let (n,rest) ← readLEB true (if op == 65 then 5 else 10) bs
    let limit : Int := 2^(width-1)
    guard (-limit ≤ n ∧ n < limit)
    return ((n % (2*limit)).toNat, rest)
  | 2 | 3 | 4 =>
    let b::rest := bs | none
    guard (b == 64 || b == 126 || b == 127)
    return (b.toNat,rest)
  | 0 | 5 | 11 | 15 | 26 | 69 | 71 | 80 | 81 | 82 | 83 | 84 | 86 | 87 | 88 | 89 | 90 | 113
  | 124 | 125 | 126 | 127 | 128 | 129 | 130 | 131 | 132 | 133 | 134 | 135 | 136
  | 167 | 172 | 173 => return (0,bs)
  | _ => none

def instructions : Nat → Bytes → Option (List Instruction)
  | _, [] => some []
  | 0, _::_ => none
  | fuel+1, op::bs => do
    let (imm,rest) ← immediate op bs
    return (op,imm)::(← instructions fuel rest)

abbrev Body := Nat × List Instruction

def declarations : Parser Nat
  | 0::code => some (0,code)
  | 1::bs => do
    let (n,126::code) ← u32 bs | none
    return (n,code)
  | _ => none

def body : Parser Body := fun bytes => do
  let (bs,rest) ← chunk bytes
  let (locals,code) ← declarations bs
  let ops ← instructions code.length code
  guard (ops.getLast? == some (11,0))
  return ((locals,ops),rest)

structure Module where
  imports : List Import
  arities : List Nat
  exports : List Export
  bodies : List Body
  deriving DecidableEq

-- Retain the complete, section-aligned metadata, including both headers.
-- A nested copy inside the spec payload cannot stand in for these sections.
def parseWithMetadata : Bytes → Option (Module × Bytes)
  | 0::97::115::109::1::0::0::0::bs => do
    let (ts,bs) ← readSection 1 bs
    let types ← vector functionType ts
    let (is,bs) ← readSection 2 bs
    let imports ← (← vector imported is).mapM fun (m,f,i) => do
      return (m,f,← types[i]?)
    let (fs,bs) ← readSection 3 bs
    let arities ← (← vector u32 fs).mapM (fun i => types[i]?)
    let (es,bs) ← readSection 7 bs
    let exports ← vector exported es
    let (cs,bs) ← readSection 10 bs
    let bodies ← vector body cs
    guard (arities.length == bodies.length)
    let metadata := bs
    let (env,bs) ← readSection 0 bs
    let (spec,[]) ← readSection 0 bs | none
    let (name,version) ← chunk env
    guard (name == "contractenvmetav0".toList.map (·.toNat.toUInt8))
    guard (version == [0,0,0,0,0,0,0,WasmTarget.protocol,0,0,0,0])
    let (name,_) ← chunk spec
    guard (name == "contractspecv0".toList.map (·.toNat.toUInt8))
    return (⟨imports,arities,exports,bodies⟩,metadata)
  | _ => none

def parse (bs : Bytes) : Option Module := (parseWithMetadata bs).map Prod.fst

def parseExact (bs expected : Bytes) : Option Module := do
  let (m,actual) ← parseWithMetadata bs
  guard (actual == expected)
  return m

-- Execution inside a straight-line block, stack top first. Local and
-- operand types are checked separately by WASM validation. A trap cannot
-- be discharged with a malformed stack or an unknown instruction.
abbrev Locals := Nat → Nat

inductive Outcome where
  | ok (stack : List Nat) (locals : Locals)
  | trap
  | invalid

def update (l : Locals) (i v : Nat) : Locals := fun j => if j = i then v else l j

abbrev Machine := List Nat → Locals → Outcome

-- Keep the large modulus behind a definition during symbolic execution.
def sub64 (a b : Nat) := (2^64 + a - b) % 2^64
def signed64 (w : Nat) := (Int.ofNat w).bmod (2^64)
def signedLT (a b : Nat) : Nat := if signed64 a < signed64 b then 1 else 0
def shrSigned64 (w b : Nat) :=
  ((signed64 w / (2 : Int)^(b%64)) % 2^64).toNat

def next (k : Machine) : Instruction → Machine
  | (0,_), _, _ => .trap
  | (32,i), s, l => k (l i::s) l
  | (33,i), a::s, l => k s (update l i a)
  | (34,i), a::s, l => k (a::s) (update l i a)
  | (65,n), s, l | (66,n), s, l => k (n::s) l
  -- i32.wrap_i64 and i64.extend_i32_u both retain the low 32 bits
  -- in this natural-number representation of stack words.
  | (167,_), a::s, l | (173,_), a::s, l => k (a % 2^32::s) l
  | (69,_), a::s, l | (80,_), a::s, l => k ((if a = 0 then 1 else 0)::s) l
  | (81,_), b::a::s, l => k ((if a = b then 1 else 0)::s) l
  | (71,_), b::a::s, l | (82,_), b::a::s, l => k ((if a = b then 0 else 1)::s) l
  | (83,_), b::a::s, l => k (signedLT a b::s) l
  | (84,_), b::a::s, l => k ((if a < b then 1 else 0)::s) l
  | (86,_), b::a::s, l => k ((if a > b then 1 else 0)::s) l
  | (87,_), b::a::s, l => k ((if signed64 a ≤ signed64 b then 1 else 0)::s) l
  | (88,_), b::a::s, l => k ((if a ≤ b then 1 else 0)::s) l
  | (89,_), b::a::s, l => k ((if signed64 a ≥ signed64 b then 1 else 0)::s) l
  | (90,_), b::a::s, l => k ((if a ≥ b then 1 else 0)::s) l
  | (113,_), b::a::s, l => k ((a &&& b)::s) l
  | (124,_), b::a::s, l => k ((a+b) % 2^64::s) l
  | (125,_), b::a::s, l => k (sub64 a b::s) l
  | (126,_), b::a::s, l => k ((a*b) % 2^64::s) l
  | (128,_), b::a::s, l => if b = 0 then .trap else k (a/b::s) l
  | (130,_), b::a::s, l => if b = 0 then .trap else k (a%b::s) l
  | (131,_), b::a::s, l => k ((a &&& b)::s) l
  | (132,_), b::a::s, l => k ((a ||| b)::s) l
  | (133,_), b::a::s, l => k ((a ^^^ b)::s) l
  | (134,_), b::a::s, l => k ((a <<< (b%64)) % 2^64::s) l
  | (135,_), b::a::s, l => k (shrSigned64 a b::s) l
  | (136,_), b::a::s, l => k ((a >>> (b%64))::s) l
  | _, _, _ => .invalid

def block : List Instruction → Machine
  | [] => Outcome.ok
  | (4,64)::(0,_)::(11,_)::c => fun s l => match s with
    | a::s => if a = 0 then block c s l else .trap
    | [] => .invalid
  | op::c => next (block c) op

end WasmDecode
