namespace Field
def bn : Int := 21888242871839275222246405745257275088548364400416034343698204186575808495617
def bls : Int := 52435875175126190479447740508185965837690552500527637822603658699938581184513

def inverse (x : Int) : Option Int := do
  guard (x % bn != 0)
  let power := (bn-2).toNat
  return Nat.fold 256 (fun i _ y =>
    let square := y*y % bn
    if power.testBit (255-i) then square*x % bn else square) 1

def table (hex : String) : Option (List Val) := do
  let digits := hex.toList.toArray
  let nibble := fun (c : Char) => if c.isDigit then c.toNat-48 else c.toNat-87
  let bytes := (List.range (digits.size / 2)).map fun i =>
    UInt8.ofNat (16*nibble digits[i*2]! + nibble digits[i*2+1]!)
  (← Wire.decode bytes).elements

private def scalar : Val → Option Int
  | .number "u256" x => some x
  | _ => none

private def matrix (xs : List Val) := xs.mapM fun row => do (← row.elements).mapM scalar

private def mul (p : Int) (m : List (List Int)) (x : List Int) :=
  m.map fun row => (List.zipWith (· * ·) row x).sum % p

private def mix (p : Int) (x : List Int) : List Int := Id.run do
  if x.length ≤ 3 then return x.map (fun a => (x.sum+a)%p)
  let m := [[5,7,1,3],[4,6,1,1],[1,3,5,7],[1,1,4,6]]
  let y := (List.range (x.length/4)).flatMap fun i => mul p m ((x.drop (4*i)).take 4)
  if x.length == 4 then return y
  return y.zipIdx.map fun (v,i) =>
    (v + ((y.zipIdx.filter fun z => z.2%4 == i%4).map Prod.fst).sum) % p

def permute (v2 : Bool) (xs : List Int) (field : String) (width degree fullRounds partialRounds : Int)
    (params constants : List Val) : Option (List Int) := do
  let p ← match field with
    | "BN254" => some bn
    | "BLS12_381" => some bls
    | _ => none
  guard (width == xs.length && width > 0 && degree == 5 && fullRounds ≥ 0 && partialRounds ≥ 0 && fullRounds % 2 == 0)
  guard (fullRounds + partialRounds == constants.length && params.length == xs.length)
  let rounds ← matrix constants
  let m ← if v2 then some [] else matrix params
  let diag ← if v2 then params.mapM scalar else some []
  guard (m.all (fun row => row.length == xs.length))
  guard (!v2 || [2,3,4,8,12,16,20,24].contains xs.length)
  let xs := xs.map (· % p)
  let mut state := if v2 then mix p xs else xs
  for (rc,i) in rounds.zipIdx do
    let middle := fullRounds/2 ≤ (i : Int) && (i : Int) < fullRounds/2 + partialRounds
    guard (rc.length == xs.length || (v2 && middle && !rc.isEmpty))
    let y := state.zipIdx.map fun (a,j) =>
      let b := (a + (if v2 && middle && j != 0 then 0 else rc[j]!)) % p
      if !middle || j == 0 then b^5 % p else b
    if !v2 then state := mul p m y
    else if !middle then state := mix p y
    else
      let d := match xs.length with
        | 2 => [1,2]
        | 3 => [1,1,2]
        | _ => diag
      state := List.zipWith (fun a b => (a*b+y.sum)%p) y d
  return state
end Field
