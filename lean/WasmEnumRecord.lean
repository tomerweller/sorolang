import WasmHost

namespace WasmEnumRecord
open WasmHost WasmExpr

structure Schema where
  key : String
  field : String
  status : String
  active : String
  inactive : String
  topic : String
  functions : Bytes × Bytes × Bytes
  params : Bytes × Bytes × Bytes × Bytes
  errors : List (Bytes × Nat)

def spec (s : Schema) : Bytes :=
  let (save,get,del) := s.functions
  let (id,amount,key,remove) := s.params
  let fn := fun (name : Bytes) (args : List Bytes) (ret : Exit) =>
    Entry.spec ⟨name,[],true,args.map (fun a => (a,.u32)),.done,ret⟩
  WasmHost.metadata (errors s.errors ++ fn save [id,amount] .unit ++
    fn get [key] (.result (.num (.slot 0))) ++ fn del [remove] .unit)

structure Plan where
  durability : Nat
  minimum : Nat
  threshold : Nat
  renewal : Nat
  rejected : Nat
  missing : Nat
  fallback : Nat
  deriving DecidableEq

def indexed (key : String) : Ops :=
  [(16,1),(66,shortSymbol key),(16,2),(32,0),(16,2)]

-- The tag may be an immediate symbol or a host object. Both arms must
-- compare against the same case, with a trap after the last mismatch.
def matchTag (i : Nat) (name : String) : Ops :=
  let w := shortSymbol name
  [(34,i),(66,64),(131,0),(80,0),(4,127),(32,i),(66,w),(81,0),(5,0),
    (32,i),(66,w),(16,13),(66,0),(81,0),(11,0),(4,126)]

def read (s : Schema) (bs : Bytes) : Option Plan := do
  let m ← WasmDecode.parse bs
  let (put,get,del) := s.functions
  guard (bs.drop (bs.length - (spec s).length) == spec s &&
    m.exports == [(put,15),(get,16),(del,17)] && m.arities == [2,1,1])
  guard (m.imports == [([120],[53],1),([118],[95],0),([118],[54],2),([109],[95],0),
    ([109],[48],3),([108],[95],3),([108],[55],4),([120],[49],2),([108],[48],2),
    ([108],[49],2),([109],[49],2),([118],[51],1),([118],[49],2),([120],[48],2),([108],[50],2)])
  let [(0,save),(9,amount),(0,remove)] := m.bodies | none
  let key := indexed s.key
  let done : Ops := [(26,0),(66,2),(11,0)]
  let (32,1)::(66,lo)::(86,0)::(69,0)::(4,64)::(66,err)::(16,0)::(0,0)::(11,0)::rest ←
    consume (u32Guard 0 ++ u32Guard 1) save | none
  let (66,d)::(16,5)::(26,0)::rest ← consume (key ++
    [(16,3),(66,shortSymbol s.field),(32,1),(16,4),(66,shortSymbol s.status),
      (16,1),(66,shortSymbol s.active),(16,2),(16,4)]) rest | none
  let (66,d')::(66,t)::(66,r)::(16,6)::(26,0)::rest ← consume key rest | none
  guard (d == d' && rest == indexed s.topic ++ [(32,1),(16,7)] ++ done)
  guard (remove == u32Guard 0 ++ key ++ [(66,d),(16,14)] ++ done)
  let (66,missing)::(16,0)::(0,0)::(11,0)::rest ← consume (u32Guard 0 ++ key ++
    [(34,1),(66,d),(16,8),(167,0),(4,126),(32,1),(66,d),(16,9),(34,2),
     (66,255),(131,0),(66,76),(82,0),(4,64),(0,0),(11,0),(32,2),(5,0)]) amount | none
  let [(66,v),(5,0),(0,0),(11,0),(11,0),(11,0)] ← consume
    ([(34,3),(66,shortSymbol s.status),(16,10),(34,4),(66,255),(131,0),(66,75),
      (82,0),(4,64),(0,0),(11,0),(32,4),(34,6),(16,11),(66,pack 1),(82,0),(4,64),
      (0,0),(11,0),(32,6),(66,pack 0),(16,12),(34,5)] ++ matchTag 7 s.active ++
     [(32,3),(66,shortSymbol s.field),(16,10),(34,8),(167,0),(65,4),(71,0),(4,64),
      (0,0),(11,0),(32,8),(5,0),(32,5)] ++ matchTag 9 s.inactive) rest | none
  guard ([lo,t,r,v].all (fun w => w % 2^32 == 4) && err % 2^32 == 3 && missing % 2^32 == 3)
  return ⟨d,lo / 2^32,t / 2^32,r / 2^32,err / 2^32,missing / 2^32,v / 2^32⟩

end WasmEnumRecord
