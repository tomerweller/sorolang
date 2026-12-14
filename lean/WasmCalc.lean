import Std

/- A closed fragment of protocol 30. Unsigned words are represented by
   naturals. The certificate fixes the module framing and all immediates.
   Only the two certified bodies are in the domain of the interpreter. -/
namespace WasmCalc

inductive Op where | add | sub

def eval (op : Op) (a b : Int) : Int :=
  match op with
  | .add => a + b
  | .sub => a - b

def encode (n : Nat) := n * 2^32 + 4

inductive Outcome where
  | returned (word : Nat)
  | trap
  | unsupported

def spec (op : Op) (x y : Nat) : Outcome :=
  let n := eval op ↑(x / 2^32 : Nat) ↑(y / 2^32 : Nat)
  if x % 2^32 = 4 ∧ y % 2^32 = 4 ∧ 0 ≤ n ∧ n < 2^32 then
    .returned (encode n.toNat)
  else .trap

-- Header, type (i64,i64) → i64, empty imports, function, export calc,
-- code section (58 bytes), body (56 bytes), one i64 scratch local.
def header : List UInt8 :=
  [0,97,115,109,1,0,0,0, 1,7,1,96,2,126,126,1,126, 2,1,0, 3,2,1,0,
   7,8,1,4,99,97,108,99,0,0, 10,58,1,56,1,1,126]

-- contractenvmetav0 (30.0) and contractspecv0 (calc(a:u32,b:u32):u32).
def metadata : List UInt8 :=
  [0,30,17,99,111,110,116,114,97,99,116,101,110,118,109,101,116,97,118,48,
   0,0,0,0,0,0,0,30,0,0,0,0, 0,75,14,99,111,110,116,114,97,99,116,115,112,101,99,118,48,
   0,0,0,0,0,0,0,0,0,0,0,4,99,97,108,99,0,0,0,2,
   0,0,0,0,0,0,0,1,97,0,0,0,0,0,0,4, 0,0,0,0,0,0,0,1,98,0,0,0,0,0,0,4,
   0,0,0,1,0,0,0,4]

def body (op : Op) : List UInt8 :=
  [32,0,167,65,4,71,4,64,0,11, 32,1,167,65,4,71,4,64,0,11,
   32,0,66,32,136,32,1,66,32,136, (match op with | .add => 124 | .sub => 125),
   34,2,66,255,255,255,255,15,86,4,64,0,11,32,2,66,32,134,66,4,132,11]

def artifact (op : Op) : List UInt8 := header ++ body op ++ metadata

-- Stack top first. Decode only the constant encodings and the single
-- structured branch (if unreachable end) used in this fragment.
abbrev Machine := List UInt8 → List Nat → Nat → Outcome

def step (run : Nat → Nat → Machine) (x y : Nat) : Machine
  | [11], [r], _ => .returned r
  | 32::0::c, s, t => run x y c (x::s) t
  | 32::1::c, s, t => run x y c (y::s) t
  | 32::2::c, s, t => run x y c (t::s) t
  | 34::2::c, a::s, _ => run x y c (a::s) a
  | 167::c, a::s, t => run x y c (a % 2^32::s) t
  | 65::4::c, s, t => run x y c (4::s) t
  | 66::4::c, s, t => run x y c (4::s) t
  | 66::32::c, s, t => run x y c (32::s) t
  | 66::255::255::255::255::15::c, s, t => run x y c (4294967295::s) t
  | 71::c, b::a::s, t => run x y c ((if a = b then 0 else 1)::s) t
  | 86::c, b::a::s, t => run x y c ((if a > b then 1 else 0)::s) t
  | 4::64::0::11::c, a::s, t => if a = 0 then run x y c s t else .trap
  | 136::c, b::a::s, t => run x y c ((a >>> (b % 64))::s) t
  | 134::c, b::a::s, t => run x y c ((a <<< (b % 64)) % 2^64::s) t
  | 132::c, b::a::s, t => run x y c ((a ||| b)::s) t
  | 124::c, b::a::s, t => run x y c ((a + b) % 2^64::s) t
  | 125::c, b::a::s, t => run x y c ((a + 2^64 - b) % 2^64::s) t
  | _, _, _ => .unsupported

def run : Nat → Nat → Nat → Machine
  | 0 => fun _ _ _ _ _ => .unsupported
  | n+1 => step (run n)

def invoke (bytes : List UInt8) (x y : Nat) : Outcome :=
  if bytes.take 41 = header ∧ bytes.drop 94 = metadata then
    run 53 x y ((bytes.drop 41).take 53) [] 0
  else .unsupported

private theorem pack (n : Nat) (h : n ≤ 4294967295) :
    ((n <<< (32 % 64)) % 2^64 ||| 4) = encode n := by
  rw [Nat.shiftLeft_eq]
  change ((n * 4294967296) % 18446744073709551616 ||| 4) = _
  rw [Nat.mod_eq_of_lt (by omega)]
  have hi := Nat.or_div_two_pow (a := n * 4294967296) (b := 4) (n := 32)
  have lo := Nat.or_mod_two_pow (a := n * 4294967296) (b := 4) (n := 32)
  simp [Nat.reducePow] at hi lo
  unfold encode
  omega

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private def word (op : Op) (a b : Nat) :=
  match op with
  | .add => (a + b) % 2^64
  | .sub => (a + 2^64 - b) % 2^64

private theorem execute (op : Op) (x y : Nat) :
    invoke (artifact op) x y =
      if (if x % 2^32 = 4 then 0 else 1 : Nat) = 0 then
        if (if y % 2^32 = 4 then 0 else 1 : Nat) = 0 then
          let r := word op (x >>> (32 % 64)) (y >>> (32 % 64))
          if (if r > 4294967295 then 1 else 0 : Nat) = 0 then
            .returned ((r <<< (32 % 64)) % 2^64 ||| 4)
          else .trap
        else .trap
      else .trap := by
  have frame : (artifact op).take 41 = header ∧ (artifact op).drop 94 = metadata := by
    cases op <;> decide
  have code : ((artifact op).drop 41).take 53 = body op := by cases op <;> decide
  rw [invoke, ite_eq_left frame, code]
  cases op <;> simp only [body, run, step, word] <;> rfl

theorem preservation (op : Op) (bytes : List UInt8) (certificate : bytes = artifact op)
    (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    invoke bytes x y = spec op x y := by
  subst bytes
  rw [execute]
  have numeric (a b : Nat) (ha : a < 2^32) (hb : b < 2^32) :
      (word op a b ≤ 4294967295 ↔ 0 ≤ eval op a b ∧ eval op a b < 2^32) ∧
      (word op a b ≤ 4294967295 → word op a b = (eval op a b).toNat) := by
    cases op
    · simp only [word, eval, Nat.mod_eq_of_lt (show a + b < 2^64 by omega)]
      omega
    · simp only [word, eval]
      by_cases h : a < b
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [show a + 2^64 - b = a - b + 2^64 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
  have hn := numeric (x / 2^32) (y / 2^32) (by omega) (by omega)
  simp only [Nat.shiftRight_eq_div_pow, show 32 % 64 = 32 by rfl, spec]
  by_cases tx : x % 2^32 = 4
  · by_cases ty : y % 2^32 = 4
    · by_cases ok : word op (x / 2^32) (y / 2^32) ≤ 4294967295
      · rw [ite_eq_left (by simp [tx]), ite_eq_left (by simp [ty])]
        rw [ite_eq_left (by simp [Nat.not_lt.mpr ok]), pack _ ok, hn.2 ok,
            ite_eq_left ⟨tx, ty, hn.1.mp ok⟩]
      · rw [ite_eq_left (by simp [tx]), ite_eq_left (by simp [ty])]
        rw [ite_eq_right (by simp [Nat.lt_of_not_ge ok]), ite_eq_right (by omega)]
    · simp [ty]
  · simp [tx]

end WasmCalc
