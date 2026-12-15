import WasmExpr

namespace WasmWide
open WasmExpr

structure Format where
  bits : Nat
  signed : Bool
  deriving DecidableEq

def Format.tag (f : Format) : Nat :=
  (if f.bits = 64 then 6 else if f.bits = 128 then 10 else 12) + f.signed.toNat

def tagGuard (f : Format) (i : Nat) : Ops :=
  [(32,i),(66,255),(131,0),(34,i+2),(66,f.tag),(82,0),(32,i+2),
    (66,f.tag+58),(82,0),(113,0),(4,64),(0,0),(11,0)]

-- Host object references are represented by their logical integer.
-- Immediate literals use the low byte for the tag and 56 payload bits.
inductive Tree where
  | first | second | lit (n : Int)
  | bin (op : Op) (a b : Tree)
  deriving DecidableEq

def unbox (f : Format) (i : Nat) : Ops :=
  [(32,i),(66,255),(131,0),(66,f.tag),(81,0),(4,126),(32,i),(66,8),
    (if f.signed then 135 else 136,0),(5,0),(32,i),(16,0),(11,0),(33,i)]

def checked64 (sgn : Bool) (op : Op) : Ops :=
  let fail : Ops := [(4,64),(0,0),(11,0)]
  let raw : UInt8 := match op with
    | .div => if sgn then 127 else 128
    | .rem => if sgn then 129 else 130
    | _ => opcode op
  let check : Ops := match op with
    | .div | .rem => [(34,2)]
    | .mul => [(33,2),(32,0),(66,0),(82,0),(4,64),(32,2),(32,0),
        (if sgn then 127 else 128,0),(32,1),(82,0)] ++ fail ++ [(11,0),(32,2)]
    | .add | .sub =>
      if sgn then
        [(33,2),(32,0),(32,2),(133,0),(32,1),(32,if op = .add then 2 else 0),
         (133,0),(131,0),(66,0),(83,0)] ++ fail ++ [(32,2)]
      else [(34,2),(32,0),(if op = .add then 84 else 86,0)] ++ fail ++ [(32,2)]
  [(32,0),(32,1),(raw,0)] ++ check ++ [(16,1),(11,0)]

def helper64 (f : Format) (op : Op) : WasmDecode.Body :=
  (1,unbox f 0 ++ unbox f 1 ++ checked64 f.signed op)

def resolve (m : WasmDecode.Module) (f : Format) (j : Nat) : Option Op := do
  if f.bits = 64 then
    guard (j ≥ 3)
    let body ← m.bodies[j-2]?
    [.add,.sub,.mul,.div,.rem].find? fun op => helper64 f op == body
  else
    let ([105],[fn],2) ← m.imports[j]? | none
    match f.signed,fn with
    | false,110 | true,118 => some .add
    | false,111 | true,119 => some .sub
    | false,112 | true,120 => some .mul
    | false,113 | true,121 => some .div
    | false,114 => some .rem
    | _,_ => none

-- The i256 host exposes Euclidean remainder. Soro instead branches on
-- divisor -1 and otherwise computes a - (a.tdiv b) * b.
def remBlock (i cmp div mul sub : Nat) : Ops :=
  [(33,i+1),(33,i),(32,i+1),(34,i+2),(66,64),(131,0),(80,0),(4,127),(32,i+2),
   (66,2^64-243),(81,0),(5,0),(32,i+2),(66,2^64-243),(16,cmp),(66,0),(81,0),
   (11,0),(4,126),(66,13),(5,0),(32,i),(32,i),(32,i+1),(16,div),(32,i+1),
   (16,mul),(16,sub),(11,0)]

def recover (m : WasmDecode.Module) (f : Format) :
    Nat → Nat → Ops → List Tree → Option Tree
  | _,i,[(11,0)],[t] => do
    guard (m.bodies[0]?.map Prod.fst == some (i-2))
    return t
  | fuel+1,i,(32,0)::c,s => recover m f fuel i c (.first::s)
  | fuel+1,i,(32,1)::c,s => recover m f fuel i c (.second::s)
  | fuel+1,i,(66,w)::c,s => do
    guard (w % 256 == f.tag)
    let v := if f.signed then (Int.ofNat w).bmod (2^64) / 256 else Int.ofNat (w / 256)
    recover m f fuel i c (.lit v::s)
  | fuel+1,i,(16,j)::c,b::a::s => do
    let op ← resolve m f j
    recover m f fuel i c (.bin op a b::s)
  | fuel+1,i,c,b::a::s => do
    guard (f.bits == 256 && f.signed)
    let cmp := m.imports.idxOf ([120],[48],2)
    guard (cmp < m.imports.length && [121,120,119].all fun id => m.imports.contains ([105],[id],2))
    let seq := remBlock i cmp (m.imports.idxOf ([105],[121],2))
      (m.imports.idxOf ([105],[120],2)) (m.imports.idxOf ([105],[119],2))
    guard (c.take seq.length == seq)
    recover m f fuel (i+3) (c.drop seq.length) (.bin .rem a b::s)
  | _,_,_,_ => none

def conversion (m : WasmDecode.Module) (f : Format) (widen : Bool) : WasmDecode.Body :=
  let host : UInt8 → Nat → WasmDecode.Instruction := fun id arity => (16,m.imports.idxOf ([105],[id],arity))
  let start : Ops := [(32,0),(34,1),(66,255),(131,0),(66,if widen then f.tag else f.tag+2),
    (81,0),(4,126),(32,1)]
  let fail : Ops := [(82,0),(4,64),(0,0),(11,0)]
  let body : Ops := match widen,f.signed with
    | true,false => [(66,2),(124,0),(5,0),(66,0),(66,0),(32,1),host 53 1,(32,1),host 52 1,host 57 4]
    | true,true => [(66,2),(124,0),(5,0),(32,1),host 56 1,(34,2),(66,63),(135,0),
        (32,2),(66,63),(135,0),(32,2),(32,1),host 55 1,host 103 4]
    | false,false => [(66,2^64-2),(124,0),(5,0),(32,1),host 99 1,(66,0)] ++ fail ++
        [(32,1),host 100 1,(66,0)] ++ fail ++ [(32,1),host 101 1,(32,1),host 102 1,host 51 2]
    | false,true => [(66,2),(125,0),(5,0),(32,1),host 108 1,(33,2),(32,1),host 106 1,
        (32,2),(66,63),(135,0)] ++ fail ++ [(32,1),host 107 1,(32,2),(66,63),(135,0)] ++
        fail ++ [(32,2),(32,1),host 109 1,host 54 2]
  (2,start ++ body ++ [(11,0),(11,0)])

-- Each operand must cross the widening boundary exactly once. Every
-- arithmetic result is narrowed before it is visible to another operation.
def recover128 (m : WasmDecode.Module) (f : Format) :
    Nat → Nat → Ops → List (Bool × Tree) → Option Tree
  | _,i,[(11,0)],[(false,t)] => do
    guard (m.bodies[0]?.map Prod.fst == some (i-2))
    return t
  | fuel+1,i,(32,0)::c,s => recover128 m f fuel i c ((false,.first)::s)
  | fuel+1,i,(32,1)::c,s => recover128 m f fuel i c ((false,.second)::s)
  | fuel+1,i,(66,w)::c,s => do
    guard (w % 256 == f.tag)
    let v := if f.signed then (Int.ofNat w).bmod (2^64) / 256 else Int.ofNat (w / 256)
    recover128 m f fuel i c ((false,.lit v)::s)
  | fuel+1,i,(16,j)::c,(false,v)::s => do
    guard (j == m.imports.length+1)
    recover128 m f fuel i c ((true,v)::s)
  | fuel+1,i,(16,j)::(16,k)::c,(true,b)::(true,a)::s => do
    guard (k == m.imports.length+2)
    let op ← resolve m f j
    recover128 m f fuel i c ((false,.bin op a b)::s)
  | fuel+1,i,(33,y)::(34,x)::(32,u)::(32,v)::(16,d)::(32,w)::(16,p)::(16,r)::(16,k)::c,
      (true,b)::(true,a)::s => do
    guard (f.signed && x == i && y == i+1 && u == x && v == y && w == y &&
      resolve m f d == some .div && resolve m f p == some .mul &&
      resolve m f r == some .sub && k == m.imports.length+2)
    recover128 m f fuel (i+2) c ((false,.bin .rem a b)::s)
  | _,_,_,_ => none

def read (wasm name : Bytes) (f : Format) : Option Tree := do
  let m ← WasmDecode.parse wasm
  guard (m.exports == [(name,m.imports.length)])
  let (_,c) ← m.bodies[0]?
  let start := tagGuard f 0 ++ tagGuard f 1
  guard (c.take start.length == start)
  if f.bits == 128 then
    let needed : List (UInt8 × Nat) := if f.signed then
      [(56,1),(55,1),(103,4),(108,1),(106,1),(107,1),(109,1),(54,2)]
      else [(53,1),(52,1),(57,4),(99,1),(100,1),(101,1),(102,1),(51,2)]
    guard (needed.all fun (id,n) => m.imports.contains ([105],[id],n))
    guard (m.arities == [2,1,1] && m.bodies[1]? == some (conversion m f true) &&
      m.bodies[2]? == some (conversion m f false))
    return ← recover128 m f c.length 4 (c.drop start.length) []
  guard (m.arities == List.replicate m.bodies.length 2)
  if f.bits == 64 then
    let fromWord : UInt8 := if f.signed then 49 else 95
    let toObj : UInt8 := if f.signed then 50 else 48
    guard (m.imports == [([105],[toObj],1),([105],[fromWord],1)])
  else guard (f.bits == 256 && m.bodies.length == 1)
  recover m f c.length 4 (c.drop start.length) []

def encodeModule (m : WasmDecode.Module) (name a b : Bytes) (f : Format) : Bytes :=
  singleExport m name (metadata name a b f.tag.toUInt8)

-- The helpers compare the high half with zero or the sign extension of
-- the retained low half. Interpret the pair of high limbs as one integer.
def highOK (sgn : Bool) (x : Int) : Bool :=
  if sgn then decide (x / 2^128 = x.bmod (2^128) / 2^127)
  else decide (x / 2^128 = 0)

theorem high_signed (x : Int) :
    highOK true x = decide (-(2^127) ≤ x ∧ x < 2^127) := by
  apply Bool.eq_iff_iff.mpr
  simp only [highOK, ↓reduceIte, decide_eq_true_eq, Int.bmod_def]
  split <;> omega

theorem high_unsigned (x : Int) :
    highOK false x = decide (0 ≤ x ∧ x < 2^128) := by
  apply Bool.eq_iff_iff.mpr
  simp only [highOK, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  omega

-- The sign bit of (a xor r) and (b xor t) is set exactly when both
-- pairs differ in sign. For subtraction t is a, for addition t is r.
def sumOK (sgn sub : Bool) (a b : Int) : Bool :=
  let z := if sub then a-b else a+b
  if sgn then
    let r := z.bmod (2^64)
    let t := if sub then a else r
    decide (¬ ((a < 0 ↔ 0 ≤ r) ∧ (b < 0 ↔ 0 ≤ t)))
  else if sub then decide (z % 2^64 ≤ a) else decide (a ≤ z % 2^64)

theorem sum_signed (sub : Bool) (a b : Int)
    (ha : -(2^63) ≤ a ∧ a < 2^63) (hb : -(2^63) ≤ b ∧ b < 2^63) :
    sumOK true sub a b =
      decide (-(2^63) ≤ (if sub then a-b else a+b) ∧ (if sub then a-b else a+b) < 2^63) := by
  apply Bool.eq_iff_iff.mpr
  cases sub <;> simp only [sumOK, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Int.bmod_def] <;>
    split <;> omega

theorem sum_unsigned (sub : Bool) (a b : Int)
    (ha : 0 ≤ a ∧ a < 2^64) (hb : 0 ≤ b ∧ b < 2^64) :
    sumOK false sub a b =
      decide (0 ≤ (if sub then a-b else a+b) ∧ (if sub then a-b else a+b) < 2^64) := by
  apply Bool.eq_iff_iff.mpr
  cases sub <;> simp only [sumOK, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] <;> omega

-- For a nonzero first factor, the wrapped product must divide back
-- to the other operand. Include the signed division trap separately.
def productOK (sgn : Bool) (a b : Int) : Bool :=
  let r := if sgn then (a*b).bmod (2^64) else (a*b) % 2^64
  decide (a = 0 ∨ (¬ (sgn = true ∧ r = -(2^63) ∧ a = -1) ∧ r.tdiv a = b))

private theorem magnitude (a b r : Int) (eq : r.tdiv a = b) :
    (a*b).natAbs ≤ r.natAbs := by
  rw [← eq, Int.natAbs_mul, Int.natAbs_tdiv, Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

theorem product_signed (a b : Int) (hb : b < 2^63) :
    productOK true a b = decide (-(2^63) ≤ a*b ∧ a*b < 2^63) := by
  apply Bool.eq_iff_iff.mpr
  simp only [productOK, ↓reduceIte, decide_eq_true_eq, true_and]
  let r := (a*b).bmod (2^64)
  have bounds : -(2^63) ≤ r ∧ r < 2^63 := by
    unfold r; rw [Int.bmod_def]; split <;> omega
  constructor
  · rintro (h | ⟨_,eq⟩)
    · subst a; simp
    · have mag := magnitude a b r eq
      by_cases h : a*b = 2^63
      · have ne : a ≠ 0 := by intro z; subst a; simp at h
        have neg : r = -(a*b) := by omega
        change r.tdiv a = b at eq
        rw [neg, Int.neg_tdiv, Int.mul_tdiv_cancel_left _ ne] at eq
        have z : b = 0 := by omega
        subst b; simp at h
      · omega
  · intro h
    by_cases z : a = 0
    · exact .inl z
    have e : (a*b).bmod (2^64) = a*b := by rw [Int.bmod_def]; split <;> omega
    rw [e]
    refine .inr ⟨?_,Int.mul_tdiv_cancel_left _ z⟩
    rintro ⟨p,rfl⟩
    simp at p
    -- MIN / -1 corresponds to a second factor outside signed i64.
    omega

theorem product_unsigned (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    productOK false a b = decide (0 ≤ a*b ∧ a*b < 2^64) := by
  apply Bool.eq_iff_iff.mpr
  simp only [productOK, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
    false_and, not_false_eq_true, true_and]
  have pos := Int.mul_nonneg ha hb
  constructor
  · rintro (h | eq)
    · subst a; simp
    · have mag := magnitude a b _ eq
      omega
  · intro h
    by_cases z : a = 0
    · exact .inl z
    rw [Int.emod_eq_of_lt h.1 h.2]
    exact .inr (Int.mul_tdiv_cancel_left _ z)

-- Arithmetic bounds for both machine division and host division. These
-- facts use truncation toward zero, not Euclidean division.
theorem signed_quotient (limit a b : Int) (ha : -limit ≤ a ∧ a < limit) (nz : b ≠ 0) :
    (-limit ≤ a.tdiv b ∧ a.tdiv b < limit) ↔ ¬ (a = -limit ∧ b = -1) := by
  by_cases neg : b = -1
  · subst b
    rw [Int.tdiv_neg, Int.tdiv_one]
    omega
  by_cases one : b = 1
  · subst b; rw [Int.tdiv_one]; omega
  by_cases zero : a = 0
  · subst a; rw [Int.zero_tdiv]; omega
  have small : (a.tdiv b).natAbs < a.natAbs := by
    rw [Int.natAbs_tdiv]
    exact Nat.div_lt_self (by omega) (by omega)
  omega

theorem unsigned_quotient (limit a b : Int) (ha : 0 ≤ a ∧ a < limit) (hb : 0 ≤ b) :
    0 ≤ a.tdiv b ∧ a.tdiv b < limit := by
  have bound : (a.tdiv b).natAbs ≤ a.natAbs := by
    rw [Int.natAbs_tdiv]
    exact Nat.div_le_self _ _
  exact ⟨Int.tdiv_nonneg ha.1 hb, by omega⟩

-- The product used to reconstruct a signed remainder cannot overflow
-- once the quotient exists. Both it and the remainder lie between a and 0.
theorem remainder_bounds (lo hi a b : Int)
    (range : lo ≤ a ∧ a < hi) (zero : lo ≤ 0 ∧ 0 < hi) :
    (lo ≤ a.tdiv b * b ∧ a.tdiv b * b < hi) ∧
    (lo ≤ a.tmod b ∧ a.tmod b < hi) := by
  have bound : (a.tmod b).natAbs ≤ a.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_le _ _
  have reconstruct := Int.tdiv_mul_add_tmod a b
  by_cases sign : 0 ≤ a
  · have := Int.tmod_nonneg b sign
    omega
  · have h := Int.tmod_nonneg b (show 0 ≤ -a by omega)
    rw [Int.neg_tmod] at h
    omega

end WasmWide
