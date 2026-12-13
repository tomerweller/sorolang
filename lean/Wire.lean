-- Protocol 30 logical values. Address strings are canonical G/C/M StrKeys
-- at serialization boundaries. Short names remain usable for abstract proofs.
namespace Wire

def be (width n : Nat) : Bytes :=
  (List.range width).reverse.map fun i => UInt8.ofNat (n >>> (8*i))

def nat (xs : Bytes) := xs.foldl (fun n x => n * 256 + x.toNat) 0
def word := be 4
def alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567".toList.toArray

def crc (xs : Bytes) : Bytes :=
  let c := xs.foldl (fun a x =>
    Nat.fold 8 (fun _ _ b => ((b <<< 1) ^^^ (if b.testBit 15 then 0x1021 else 0)) % 65536)
      (a ^^^ (x.toNat <<< 8))) 0
  (be 2 c).reverse

def strkey (version : UInt8) (payload : Bytes) : String :=
  let data := version :: payload
  let bs := data ++ crc data
  let count := (bs.length * 8 + 4) / 5
  let bits := nat bs <<< (count*5 - bs.length*8)
  String.ofList ((List.range count).reverse.map fun i => alphabet[(bits >>> (i*5)) % 32]!)

def address (s : Address) : Option Bytes := do
  guard (s.length == 56 || s.length == 69)
  let mut bits := 0
  for c in s.toList do
    let some digit := alphabet.toList.findIdx? (· == c) | none
    bits := bits * 32 + digit
  let bs := be (s.length * 5 / 8) (bits >>> (s.length * 5 % 8))
  let version :: rest := bs | none
  let payload := rest.take (rest.length - 2)
  guard (strkey version payload == s)
  match version, payload.length with
  | 48, 32 => return word 0 ++ word 0 ++ payload
  | 16, 32 => return word 1 ++ payload
  | 96, 40 => return word 2 ++ payload.drop 32 ++ payload.take 32
  | _, _ => none

def addressLT (x y : Address) : Bool :=
  match address x, address y with
  | some a, some b => decide (a < b)
  | some _, none => true
  | none, some _ => false
  | _, _ => decide (x < y)

def muxed (x : Muxed) : Val :=
  match x.2, address x.1 with
  | none, _ => .text "Address" x.1
  | some id, some raw =>
    if raw.take 8 == word 0 ++ word 0 && raw.length == 40 then
      .text "Address" (strkey 96 (raw.drop 8 ++ be 8 id))
    else .composite "MuxedAddress" (reprStr x)
  | _, _ => .composite "MuxedAddress" (reprStr x)

def asMuxed : Val → Option Muxed
  | .text "Address" s => match address s with
    | some raw => if raw.take 4 == word 2 then
        some (strkey 48 (raw.drop 12),some (nat ((raw.drop 4).take 8)))
      else some (s,none)
    | none => some (s,none)
  | _ => none

def numbers := ["u32","i32","u64","i64","timepoint","duration","u128","i128","u256","i256"]
def widths := [4,4,8,8,8,8,16,16,32,32]

def tag : Val → Nat
  | .boolean _ => 0
  | .unit => 1
  | .number t _ => numbers.idxOf t + 3
  | .bytes "Bytes" _ => 13
  | .bytes .. => 14
  | .text "Symbol" _ => 15
  | .empty | .cons .. => 16
  | .dictionary _ => 17
  | .text .. => 18
  | .composite .. => 255

-- XDR length prefixes do not define Soroban ordering. In particular signed
-- numbers compare by value, and collections compare lexicographically.
def cmp (fuel : Nat) (x y : Val) : Ordering :=
  if tag x != tag y then compare (tag x) (tag y) else
  match fuel with
  | 0 => .eq
  | n+1 => match x,y with
    | .number _ a, .number _ b => compare a b
    | .boolean a, .boolean b => compare a b
    | .bytes _ a, .bytes _ b => List.compareLex compare a b
    | .text "Address" a, .text _ b =>
      if a == b then .eq else if addressLT a b then .lt else .gt
    | .text _ a, .text _ b => compare a b
    | .dictionary _, .dictionary _ =>
      let entries := fun (v : Val) => (v.pairs.getD []).flatMap fun p => [p.1,p.2]
      List.compareLex (cmp n) (entries x) (entries y)
    | .composite ta a, .composite tb b => (compare ta tb).then (compare a b)
    | _, _ => List.compareLex (cmp n) (x.elements.getD []) (y.elements.getD [])

def lt (a b : Val) := cmp 256 a b == .lt

def padded (bs : Bytes) :=
  word bs.length ++ bs ++ List.replicate ((4 - bs.length % 4) % 4) 0

def symbolOK (s : String) : Bool :=
  s.length ≤ 32 && s.toList.all (fun c => c.isAlphanum || c == '_')

def encodeAt : Nat → Val → Option Bytes
  | 0, _ => none
  | fuel+1, v => do
    let body ← match v with
      | .boolean b => pure (word (if b then 1 else 0))
      | .unit => pure []
      | .number t x => do
        let width ← widths[numbers.idxOf t]?
        let m : Int := 2^(8*width)
        let lo := if t.startsWith "i" then -(m/2) else 0
        guard (lo ≤ x && x < lo+m)
        pure (be width (x % m).toNat)
      | .bytes t bs => do
        guard (t == "String" || t == "Bytes")
        pure (padded bs)
      | .text "Symbol" s => do
        guard (symbolOK s)
        pure (padded s.toUTF8.toList)
      | .text "Address" s => address s
      | .empty | .cons .. => do
        let xs ← v.elements
        pure (word 1 ++ word xs.length ++ (← xs.mapM (encodeAt fuel)).flatten)
      | .dictionary _ => do
        let ps ← v.pairs
        guard ((ps.zip ps.tail).all (fun (a,b) => lt a.1 b.1))
        let xs := ps.flatMap fun p => [p.1,p.2]
        pure (word 1 ++ word ps.length ++ (← xs.mapM (encodeAt fuel)).flatten)
      | _ => none
    return word (tag v) ++ body

def encode := encodeAt 100

abbrev Reader := StateT Bytes Option

def takeN (n : Nat) : Reader Bytes := do
  let xs ← get
  let bs := xs.take n
  guard (bs.length == n)
  set (xs.drop n)
  return bs

def wordIn : Reader Nat := do return nat (← takeN 4)

def readAddress : Reader Address := do
  match ← wordIn with
  | 0 => do
    guard ((← wordIn) == 0)
    return strkey 48 (← takeN 32)
  | 1 => return strkey 16 (← takeN 32)
  | 2 => do
    let id ← takeN 8
    return strkey 96 ((← takeN 32) ++ id)
  | _ => failure

def readValue : Nat → Reader Val
  | 0 => failure
  | fuel+1 => do
    let t ← wordIn
    match t with
    | 0 => return .boolean ((← wordIn) == 1)
    | 1 => return .unit
    | 13 | 14 | 15 => do
      let n ← wordIn
      let bs ← takeN n
      let _ ← takeN ((4-n%4)%4)
      if t == 15 then
        let some s := String.fromUTF8? ⟨bs.toArray⟩ | failure
        return .text "Symbol" s
      return .bytes (if t == 13 then "Bytes" else "String") bs
    | 16 | 17 => do
      guard ((← wordIn) == 1)
      let n ← wordIn
      if t == 16 then
        return Val.vector (← n.foldM (fun _ _ acc => do return (← readValue fuel) :: acc) [] |>.map List.reverse)
      let rev ← n.foldM (fun _ _ acc => do
        let k ← readValue fuel
        let v ← readValue fuel
        return (k,v) :: acc) []
      return Val.dict rev.reverse
    | 18 => return .text "Address" (← readAddress)
    | _ => do
      guard (3 ≤ t && t ≤ 12)
      let width := widths[t-3]!
      let ty := numbers[t-3]!
      let x : Int := nat (← takeN width)
      let m : Int := 2^(8*width)
      return .number ty (if ty.startsWith "i" && x ≥ m/2 then x-m else x)

-- Re-encoding also rejects noncanonical padding, invalid Booleans and maps.
def decode (xs : Bytes) : Option Val := do
  let (v, []) ← (readValue 100).run xs | none
  guard (encode v == some xs)
  return v
end Wire
