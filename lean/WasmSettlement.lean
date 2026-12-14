import WasmHost
import WasmWide

namespace WasmSettlement
open WasmExpr WasmHost

structure Schema where
  name : Bytes
  params : List Bytes
  errors : List (Bytes × Nat)
  method : String

def spec (s : Schema) : Bytes :=
  WasmHost.metadata (errors s.errors ++ be32 0 ++ be32 0 ++ xdrName s.name ++ be32 8 ++
    s.params.zipIdx.flatMap (fun (p,i) => be32 0 ++ xdrName p ++ be32 (if i < 4 then 19 else 11)) ++
    be32 0)

def argGuard (i : Nat) : Ops :=
  if i < 4 then [(32,i),(66,255),(131,0),(66,77),(82,0),(4,64),(0,0),(11,0)]
  else [(32,i),(66,255),(131,0),(34,i+4),(66,11),(82,0),(32,i+4),
    (66,69),(82,0),(113,0),(4,64),(0,0),(11,0)]

def readMinimum (i a b : Nat) (ops : Ops) : Option (Nat × Ops) := do
  let (66,e)::(16,1)::(0,0)::(11,0)::tail ← consume
    [(32,a),(32,b),(33,i+1),(34,i),(32,i+1),(132,0),(66,64),(131,0),(80,0),
     (4,127),(32,i),(32,i+1),(89,0),(5,0),(32,i),(32,i+1),(16,0),(66,0),(89,0),
     (11,0),(69,0),(4,64)] ops | none
  guard (e % 2^32 == 3)
  return (e / 2^32,tail)

def scope (who : Nat) (args : List Nat) : Ops :=
  [(32,who),(16,2)] ++ args.flatMap (fun j => [(32,j),(16,3)]) ++ [(16,4),(26,0)]

structure Leg where
  token : Nat
  seller : Nat
  buyer : Nat
  offered : Nat
  due : Nat
  deriving DecidableEq

def leg : Ops → Option (Leg × Ops)
  | (32,t)::(32,a)::(32,b)::(32,x)::(32,y)::(16,17)::(26,0)::rest => do
    guard (t < 4 && a < 4 && b < 4 && 4 ≤ x && x < 8 && 4 ≤ y && y < 8)
    return (⟨t,a,b,x,y⟩,rest)
  | _ => none

def transfer (method : String) (j : Nat) (sender receiver : WasmDecode.Instruction)
    (amount : Ops) : Ops :=
  [(32,0),(66,shortSymbol method),(16,2),sender,(16,3),receiver,(16,3)] ++ amount ++
    [(16,3),(16,6),(34,j),(66,2),(82,0),(4,64),(0,0),(11,0),(32,j),(26,0)]

structure Plan where
  lowB : Nat
  lowA : Nat
  first : Leg
  second : Leg
  deriving DecidableEq

def read (s : Schema) (bs : Bytes) : Option Plan := do
  let m ← WasmDecode.parse bs
  guard (bs.drop (bs.length - (spec s).length) == spec s &&
    m.arities == [8,5,1,1] && m.exports == [(s.name,16)])
  guard (m.imports == [([120],[48],2),([120],[53],1),([118],[95],0),([118],[54],2),
    ([97],[95],2),([120],[55],0),([100],[95],3),([105],[119],2),([105],[56],1),
    ([105],[55],1),([105],[103],4),([105],[108],1),([105],[106],1),([105],[107],1),
    ([105],[109],1),([105],[54],2)])
  let [(8,entry),(3,body),wide,narrow] := m.bodies | none
  guard (wide == WasmWide.conversion m ⟨128,true⟩ true &&
    narrow == WasmWide.conversion m ⟨128,true⟩ false)
  let code ← consume ((List.range 8).flatMap argGuard) entry
  let (lowB,code) ← readMinimum 12 6 5 code
  let (lowA,code) ← readMinimum 14 4 7 code
  let code ← consume (scope 0 [2,3,4,5] ++ scope 1 [3,2,6,7]) code
  let (first,code) ← leg code
  let (second,[(66,2),(11,0)]) ← leg code | none
  let call := transfer s.method
  guard (body == call 5 (32,1) (16,5) [(32,3)] ++ call 6 (16,5) (32,2) [(32,4)] ++
    call 7 (16,5) (32,1) [(32,3),(16,18),(32,4),(16,18),(16,7),(16,19)] ++ [(66,2),(11,0)])
  return ⟨lowB,lowA,first,second⟩

-- Both immediate values carry the same low tag. Signed comparison of
-- the packed words therefore preserves the order of their payloads.
theorem immediate (x y : Int) :
    (256*x + 11 ≥ 256*y + 11) ↔ x ≥ y := by omega

theorem difference (x y : Int) (hx : -(2^127) ≤ x ∧ x < 2^127)
    (hy : -(2^127) ≤ y ∧ y < 2^127) :
    (-(2^255) ≤ x-y ∧ x-y < 2^255) ∧
    WasmWide.highOK true (x-y) = decide (-(2^127) ≤ x-y ∧ x-y < 2^127) :=
  ⟨by omega,WasmWide.high_signed _⟩

end WasmSettlement
