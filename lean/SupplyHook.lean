import SupplyLimbs
namespace SupplyHook
open WasmDecode WasmExecution
open Nonnegative (denied)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 512
structure Entry where
  main : CheckedRemoval.Function
  fields : List (String × String)
  invalid : Nat
  overflow : Nat
  underflow : Nat
  limit : Nat
  deriving DecidableEq
def reviewed (create : Bool) : Entry :=
  let token := ("value","token","Address",0)
  let amt := ("value","amount","i128",0)
  let prior := ("value","before","i128",0)
  let next := ("value","next","i128",0)
  let update := [("stmt","do","",1),("call","@update","void",2),token]
  let test := ("compare","<=","bool",2)
  let final := if create then
    [("stmt","check","MathOverflow",1),test,amt,("checked","-","i128",2),
     ("value","170141183460469231731687303715884105727i128","i128",0),prior,
     ("stmt","let","next",1),("checked","+","i128",2),prior,amt,
     ("stmt","check","SupplyLimitExceeded",1),test,next,("call","@get_supply_limit","i128",1),token]
      ++ update ++ [next]
    else [("stmt","check","MathUnderflow",1),test,amt,prior] ++ update ++ [("checked","-","i128",2),prior,amt]
  ⟨(if create then "on_created" else "on_destroyed",
    [(if create then "to" else "from","AccountSnapshot"),("amount","i128"),("token","Address")],
    [("stmt","auth","",1),("call","@get_compliance_address","Address",1),token,
     ("stmt","check","InvalidAmount",1),("compare",">=","bool",2),amt,("value","0i128","i128",0),
     ("stmt","let","before",1),("call","@get_supply_count","i128",1),token] ++ final),
    (EmptyHook.reviewed "").fields,390,391,392,394⟩
def controller : Import := ([],[62],1)
def limit : Import := ([],[63],1)
def count : Import := ([],[64],1)
def wide : Import := ([],[65],1)
def thin : Import := ([],[66],1)
def slots : List Import := imports ++
  [([],[],0),([],[],0),controller,limit,count,([],[],0),([],[],0),SupplyPreset.save] ++
  List.replicate 35 ([],[],0) ++ [wide,thin]
def leOps (j code : Nat) (tail : Ops) : Ops :=
  [(33,j+1),(34,j),(32,j+1),(132,0),(66,64),(131,0),(80,0),(4,127),
   (32,j),(32,j+1),(87,0),(5,0),(32,j),(32,j+1),(16,8),(66,0),(87,0),(11,0)] ++
    (Nonnegative.guardOps 1 code ++ tail)
def store : Ops := [(16,40),(26,0),(66,2)]
def destroyOps : Ops := (32,1)::(32,5)::leOps 6 392
  ([(32,2),(32,5),(16,76),(32,1),(16,76),(16,15),(16,77)] ++ store)
def checkOps : Ops := (34,8)::(32,2)::(16,36)::leOps 9 394 ((32,2)::(32,8)::store)
def plusOps : Ops := [(32,5),(16,76),(32,1),(16,76),(16,16),(16,77)] ++ checkOps
def createOps : Ops :=
  [(32,1),(66,2^63-1),(66,2^64-1),(16,14),(16,76),(32,5),(16,76),(16,15),(16,77)] ++
    leOps 6 391 plusOps
def ops (create : Bool) :=
  EmptyHook.record ++ (EmptyHook.number ++ (RemovalCallers.addr 2 ++
    (32,2)::(16,35)::(16,2)::(26,0)::(32,1)::(Nonnegative.compareOps 4 8 ++
      (Nonnegative.guardOps 1 390 ++ (32,2)::(16,37)::(33,5)::(if create then createOps else destroyOps)))))
structure Image where
  main : Body
  widenBody : Body
  narrowBody : Body
def decode (create : Bool) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  guard (d.imports == imports &&
    d.exports.lookup "get_compliance_address".toUTF8.toList == some 35 &&
    d.exports.lookup "get_supply_limit".toUTF8.toList == some 36 &&
    d.exports.lookup "get_supply_count".toUTF8.toList == some 37)
  let main ← d.lookup (← d.exports.lookup (reviewed create).main.1.toUTF8.toList)
  let up ← d.lookup 76
  let down ← d.lookup 77
  guard (main.arity == 3 && up.arity == 1 && down.arity == 1)
  return ⟨main.code,up.code,down.code⟩
def accepts (create : Bool) (i : Image) :=
  i.main == (if create then 8 else 5,ops create ++ [(11,0)]) &&
  i.widenBody == (2,wideOps ++ [(11,0)]) && i.narrowBody == (2,narrowOps ++ [(11,0)])
def trace (i : Image) (a w t : Nat) : Trace := Id.run do
  let (11,0)::rev := i.main.2.reverse | return .invalid
  return run slots 120 rev.reverse [] (CheckedRole.localArgs [a,w,t])
def le (x y code : Nat) (next : Trace) : Trace :=
  if (x ||| y) &&& 64 = 0 then if signed64 x ≤ signed64 y then next else denied code
  else .request WideCompare.cmp [x,y] fun r => if signed64 r ≤ 0 then next else denied code
def arithmetic (fn : Import) (x y : Nat) (k : Nat → Trace) :=
  Trace.request wide [x] fun a => .request wide [y] fun b =>
    .request fn [a,b] fun z => .request thin [z] k
def write (t w : Nat) := Trace.request SupplyPreset.save [t,w] fun _ => .result 2
def destroy (t w b : Nat) := le w b 392 (arithmetic sub b w (write t))
def increase (t w b : Nat) := arithmetic add b w fun z =>
  .request limit [t] fun l => le z l 394 (write t z)
def createTrace (t w b : Nat) := Trace.request join2 [2^63-1,2^64-1] fun max =>
  arithmetic sub max b fun room => le w room 391 (increase t w b)
def requests (create : Bool) (w t : Nat) := Trace.request controller [t] fun c =>
  .request CheckedAdmin.auth [c] fun _ => Nonnegative.test w 390
    (.request count [t] fun b => if create then createTrace t w b else destroy t w b)
end SupplyHook
