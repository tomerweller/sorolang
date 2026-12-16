import WasmExpr

namespace WasmData
open WasmExpr

inductive Ty where
  | num | bytes | digest | vec | dict | boolean | optional

def spec : Ty → Bytes
  | .num => [0,0,0,4]
  | .bytes => [0,0,0,14]
  | .digest => [0,0,3,238,0,0,0,32]
  | .vec => [0,0,3,234,0,0,0,4]
  | .dict => [0,0,3,236,0,0,0,4,0,0,0,4]
  | .boolean => [0,0,0,1]
  | .optional => [0,0,3,232,0,0,0,4]

inductive Action where
  | load (i : Nat) | lit (n : Nat)
  | emptyVec | push | prepend | get | remove | set | size | slice | indexOf | present
  | emptyBytes | append | setByte | byteAt | length | cut | sha | keccak
  | emptyMap | put | erase | keys | count | hasKey | mapGet
  | save (slot : Nat) | lookup (m k d : Nat) | checkedGet (slot : Nat)
  deriving DecidableEq

def resolve : WasmDecode.Import → Option Action
  | ([118],[95],0) => some .emptyVec
  | ([118],[54],2) => some .push
  | ([118],[52],2) => some .prepend
  | ([118],[49],2) => some .get
  | ([118],[50],2) => some .remove
  | ([118],[48],3) => some .set
  | ([118],[51],1) => some .size
  | ([118],[99],3) => some .slice
  | ([118],[100],2) => some .indexOf
  | ([98],[52],0) => some .emptyBytes
  | ([98],[101],2) => some .append
  | ([98],[53],3) => some .setByte
  | ([98],[54],2) => some .byteAt
  | ([98],[56],1) => some .length
  | ([98],[102],3) => some .cut
  | ([99],[95],1) => some .sha
  | ([99],[49],1) => some .keccak
  | ([109],[95],0) => some .emptyMap
  | ([109],[48],3) => some .put
  | ([109],[50],2) => some .erase
  | ([109],[55],1) => some .keys
  | ([109],[51],1) => some .count
  | ([109],[52],2) => some .hasKey
  | ([109],[49],2) => some .mapGet
  | _ => none

def guardOps (imports : List Action) (i : Nat) : Ty → Ops
  | .num => u32Guard i
  | .digest => [(32,i),(16,imports.idxOf .length),(66,pack 32),(82,0),(4,64),(0,0),(11,0)]
  | t =>
    let tag := match t with | .vec => 75 | .dict => 76 | .bytes => 72 | _ => 256
    [(32,i),(66,255),(131,0),(66,tag),(82,0),(4,64),(0,0),(11,0)]

def scan (imports : List Action) (params locals : Nat) : Nat → Nat → Ops → Option (List Action)
  | _,0,[(11,0)] => some []
  | n+1,k,(33,i)::rest => do
    guard (params ≤ i && i < params + locals && k > 0)
    return .save i :: (← scan imports params locals n (k-1) rest)
  | n+1,k,(32,m)::(32,key)::(16,h)::(167,0)::(4,126)::(32,x)::(32,y)::(16,g)::
      (5,0)::(32,d)::(11,0)::(34,t)::(167,0)::(65,4)::(71,0)::(4,64)::(0,0)::
      (11,0)::(32,r)::rest => do
    guard (imports[h]? == some .hasKey && imports[g]? == some .mapGet &&
      x == m && y == key && t == d && r == d)
    return .lookup m key d :: (← scan imports params locals n k rest)
  | n+1,k,(32,i)::rest => do
    guard (i < params)
    return .load i :: (← scan imports params locals n k rest)
  | n+1,k,(66,2)::(82,0)::(173,0)::rest => do
    return .present :: (← scan imports params locals n k rest)
  | n+1,k,(66,v)::rest => do
    guard (v % 2^32 == 4)
    return .lit (v / 2^32) :: (← scan imports params locals n k rest)
  | n+1,k,(16,j)::rest => do
    let action ← imports[j]?
    guard (action != .hasKey && action != .mapGet)
    if action == .get then
      let (34,i)::(167,0)::(65,4)::(71,0)::(4,64)::(0,0)::(11,0)::(32,d)::c := rest | none
      guard (i == d && params ≤ i && i < params + locals && k > 0)
      return .checkedGet i :: (← scan imports params locals n (k-1) c)
    return action :: (← scan imports params locals n k rest)
  | _,_,_ => none

def read (wasm name : Bytes) (params : List (Bytes × Ty)) : Option (List Action) := do
  let m ← WasmDecode.parse wasm
  let imports ← m.imports.mapM resolve
  let [(locals,c)] := m.bodies | none
  guard (m.arities == [params.length] && m.exports == [(name,imports.length)])
  let guards := params.zipIdx.flatMap fun ((_,t),i) => guardOps imports i t
  guard (c.take guards.length == guards)
  scan imports params.length locals c.length locals (c.drop guards.length)

end WasmData
