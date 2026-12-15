import WasmDelegates
import WasmMemory

namespace WasmSigners
open WasmHost WasmExpr WasmDelegates

structure Schema where
  key : String
  params : Bytes × Bytes × Bytes × Bytes
  record : Bytes
  publicKey : String
  signature : String
  error : Bytes × Nat

def spec (sch : Schema) : Bytes :=
  let (a,b,c,d) := sch.params
  let fixed := fun n => be32 1006 ++ be32 n
  let field := fun s n => be32 0 ++ xdrName (names s) ++ fixed n
  let fn := fun name (args : List (Bytes × Bytes)) =>
    be32 0 ++ be32 0 ++ xdrName (names name) ++ be32 args.length ++
      args.flatMap (fun (p,t) => be32 0 ++ xdrName p ++ t) ++ be32 0
  WasmHost.metadata (be32 1 ++ be32 0 ++ be32 0 ++ xdrName sch.record ++ be32 2 ++
    field sch.publicKey 32 ++ field sch.signature 64 ++ errors [sch.error] ++
    fn "__constructor" [(a,be32 1002 ++ fixed 32)] ++
    fn "__check_auth" [(b,fixed 32),(c,be32 2000 ++ xdrName sch.record),(d,be32 1002 ++ be32 0)])

def width (size : Nat) : Ops :=
  [(16,2),(66,pack size),(82,0),(4,64),(0,0),(11,0)]

def read (sch : Schema) (bs : Bytes) : Option (Nat × Nat) := do
  let (hs,[(5,ctor),(0,register),(3,auth)],data) ← WasmMemory.readModule [1,3,3]
    [(names "__constructor",0),(names "__check_auth",2)] (spec sch) bs | none
  guard (hs == [([118],[51],1),([118],[49],2),([98],[56],1),([118],[95],0),
    ([118],[54],2),([108],[95],3),([98],[106],2),([109],[49],2),([108],[48],2),
    ([120],[53],1),([99],[48],3)])
  let done : Ops := [(26,0),(66,2),(11,0)]
  guard (ctor == WasmKeyFold.tag 0 75 ++ [(32,0)] ++ walkOps 1 12 (66,2) (width 32) ++ done)
  let key : Ops := [(16,3),(66,shortSymbol sch.key),(16,4),(32,1)]
  let (16,4)::(66,2)::(66,d)::(16,5)::rest ← consume key register | none
  guard (rest == done)
  let (66,pos)::(66,size)::(16,6)::(16,7)::(34,3)::rest ← consume
    ([(32,0)] ++ width 32 ++ WasmKeyFold.tag 1 76 ++ WasmKeyFold.tag 2 75 ++ key) auth | none
  guard (WasmMemory.slice data pos size == some (names sch.publicKey))
  let (32,3)::(16,4)::(34,4)::(66,d')::(16,8)::(80,0)::(4,64)::(66,e)::(16,9)::
      (0,0)::(11,0)::rest ← consume (width 32) rest | none
  guard (d == d' && e % 2^32 == 3 && rest ==
    [(32,3),(32,0),(32,1),(66,shortSymbol sch.signature),(16,7),(34,5)] ++
    width 64 ++ [(32,5),(16,10)] ++ done)
  return (d,e / 2^32)

end WasmSigners
