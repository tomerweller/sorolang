import WasmKeyFold

namespace WasmDelegates
open WasmHost WasmExpr

def names (s : String) := s.toUTF8.toList

structure Schema where
  key : String
  params : Bytes × Bytes × Bytes × Bytes
  errors : List (Bytes × Nat)

def spec (sch : Schema) : Bytes :=
  let (a,b,c,d) := sch.params
  let fn := fun name (args : List (Bytes × Bytes)) =>
    be32 0 ++ be32 0 ++ xdrName (names name) ++ be32 args.length ++
      args.flatMap (fun (p,t) => be32 0 ++ xdrName p ++ t) ++ be32 0
  WasmHost.metadata (errors sch.errors ++
    fn "__constructor" [(a,be32 1002 ++ be32 19)] ++
    fn "__check_auth" [(b,be32 1006 ++ be32 32),(c,be32 2),(d,be32 1002 ++ be32 0)])

-- The outer expression supplies the vector and initial accumulator.
-- The five consecutive scratch locals are fresh at each call site.
def addressCheck : Ops := [(66,255),(131,0),(66,77),(82,0),(4,64),(0,0),(11,0)]

def walkOps (i callback : Nat) (init : WasmDecode.Instruction) (check : Ops := addressCheck) : Ops :=
  [(33,i),init,(33,i+1),(32,i),(16,0),(33,i+3),(66,4),(33,i+2),
   (2,64),(3,64),(32,i+2),(32,i+3),(90,0),(13,1),(32,i+1),(32,i),(32,i+2),
   (16,1),(34,i+4)] ++ check ++
  [(32,i+4),(32,i+2),(16,callback),(33,i+1),(32,i+2),(66,2^32),(124,0),
   (33,i+2),(12,0),(11,0),(11,0),(32,i+1)]

structure Plan where
  durability : Nat
  absent : Nat
  empty : Nat
  deriving DecidableEq

def read (sch : Schema) (bs : Bytes) : Option Plan := do
  let m ← WasmDecode.parse bs
  guard (bs.drop (bs.length - (spec sch).length) == spec sch)
  guard (m.imports == [([118],[51],1),([118],[49],2),([118],[95],0),([118],[54],2),
    ([108],[95],3),([108],[48],2),([120],[53],1),([97],[97],1),([98],[56],1),([97],[57],0)])
  guard (m.arities == [1,3,3,3,3] &&
    m.exports == [(names "__constructor",10),(names "__check_auth",14)])
  let [(5,ctor),(0,register),(1,verify),(0,delegate),(12,auth)] := m.bodies | none
  let done : Ops := [(26,0),(66,2),(11,0)]
  guard (ctor == WasmKeyFold.tag 0 75 ++ [(32,0)] ++ walkOps 1 11 (66,2) ++ done)
  let key : Ops := [(16,2),(66,shortSymbol sch.key),(16,3),(32,1),(16,3)]
  let (66,2)::(66,d)::(16,4)::tail ← consume key register | none
  guard (tail == done)
  let [(34,3),(66,d'),(16,5),(80,0),(4,64),(66,a),(16,6),(0,0),(11,0),(66,2),(11,0)] ←
    consume key verify | none
  guard (d == d' && a % 2^32 == 3 && delegate == [(32,1),(16,7)] ++ done)
  let check : Ops := [(82,0),(4,64),(0,0),(11,0)]
  let (66,e)::(16,6)::(0,0)::(11,0)::tail ← consume
    ([(32,0),(16,8),(66,pack 32)] ++ check ++ [(32,1),(66,2)] ++ check ++
     WasmKeyFold.tag 2 75 ++ [(16,9),(34,3),(16,0),(66,4),(86,0),(69,0),(4,64)]) auth | none
  guard (e % 2^32 == 3 && tail == [(32,3)] ++ walkOps 4 12 (66,2) ++
    [(33,9),(32,3)] ++ walkOps 10 13 (32,9) ++ done)
  return ⟨d,a / 2^32,e / 2^32⟩

theorem cursor (i n : Nat) (h : i < n) (bound : n < 2^32) :
    pack i < pack n ∧ (pack i + 2^32) % 2^64 = pack (i+1) := by
  unfold pack
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end WasmDelegates
