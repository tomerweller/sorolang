import TransferKind
import UnionTag
import EmptySeeds
namespace TransferKind
open WasmExecution WasmDecode
open WasmExpr (shortSymbol pack)
open EmptySeeds (itemFn lengthFn)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def checkOps (i : Image) : Ops :=
  [(80,0),(4,64),(66,MemberFrames.errorWord 388),(16,i.fail),(0,0),(11,0),(66,2)]
def project (i : Image) (arg tmp : Nat) : Ops :=
  [(32,arg),(66,shortSymbol "address"),(16,i.field),(34,tmp),(66,255),(131,0),(66,77),
   (82,0),(4,64),(0,0),(11,0),(32,tmp)]
def ordinary (i : Image) : Ops :=
  (32,4)::(project i 0 13 ++ (project i 1 14 ++ [(16,i.j)]))
def finish (i : Image) : Ops :=
  [(34,12),(167,0),(4,126),(66,1),(5,0)] ++ ordinary i ++ (11,0)::checkOps i
def payload (i : Image) : Ops :=
  [(32,7),(66,pack 1),(16,i.get),(66,255),(131,0),(66,77),(82,0),(4,64),(0,0),(11,0)]
def hit (i : Image) (delegated : Bool) (result : Nat) : Ops :=
  [(32,7),(16,i.len),(66,pack (if delegated then 2 else 1)),(82,0),(4,64),(0,0),(11,0)] ++
    (if delegated then payload i else []) ++ [(66,result)]
def rest (i : Image) (delegated : Bool) (result : Nat) (miss : Ops) :=
  hit i delegated result ++ (5,0)::(miss ++ [(11,0)])
def arm (i : Image) (tmp : Nat) (label : String) (delegated : Bool) (result : Nat) (miss : Ops) :=
  UnionTag.ops tmp (shortSymbol label) i.cmp ++ (4,126)::rest i delegated result miss
def recovery (i : Image) := (32,6)::arm i 11 "Recovery" false 1 [(0,0)]
def forced (i : Image) := (32,6)::arm i 10 "Forced" false 1 (recovery i)
def delegated (i : Image) := (32,6)::arm i 9 "Delegated" true 0 (forced i)
def standard (i : Image) := arm i 8 "Standard" false 0 (delegated i)
def dispatch (i : Image) := [(32,3),(34,7),(66,pack 0),(16,i.get),(34,6)] ++ standard i ++ finish i
def number : Ops :=
  [(32,2),(66,255),(131,0),(34,5),(66,11),(82,0),(32,5),(66,69),(82,0),(113,0),(4,64),(0,0),(11,0)]
def tag (j t : Nat) : Ops := [(32,j),(66,255),(131,0),(66,t),(82,0),(4,64),(0,0),(11,0)]
def ops (i : Image) :=
  tag 0 76 ++ (tag 1 76 ++ (number ++ (tag 3 75 ++ (tag 4 77 ++ dispatch i))))
def accepts (i : Image) :=
  let is := i.shared.slots
  privateOK i && is[i.j]? == some permit && is[i.len]? == some lengthFn &&
    is[i.get]? == some itemFn && is[i.cmp]? == some WideCompare.cmp &&
    is[i.field]? == some fieldFn && is[i.fail]? == some MemberFrames.fail &&
    i.main == (10,ops i ++ [(11,0)])

def checked (w : Nat) : Trace :=
  if w = 0 then .request MemberFrames.fail [MemberFrames.errorWord 388] fun _ => .trap
  else .result 2
def fields (a b t : Nat) :=
  Trace.request fieldFn [a,shortSymbol "address"] fun x =>
    if x &&& 255 = 77 then .request fieldFn [b,shortSymbol "address"] fun y =>
      if y &&& 255 = 77 then .request permit [t,x,y] checked else .trap
    else .trap
def sized (v : Nat) (del : Bool) (next : Trace) :=
  Trace.request lengthFn [v] fun n =>
    if n = pack (if del then 2 else 1) then
      if del then .request itemFn [v,pack 1] fun w => if w &&& 255 = 77 then next else .trap
      else next
    else .trap
def choose (v w : Nat) (next : Trace) :=
  UnionTag.test w (shortSymbol "Standard") (sized v false next)
    (UnionTag.test w (shortSymbol "Delegated") (sized v true next)
      (UnionTag.test w (shortSymbol "Forced") (sized v false (.result 2))
        (UnionTag.test w (shortSymbol "Recovery") (sized v false (.result 2)) .trap)))
def requests (a b v t : Nat) := Trace.request itemFn [v,pack 0] fun w => choose v w (fields a b t)
end TransferKind
