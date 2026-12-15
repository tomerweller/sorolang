import CountryRead
import CountryFold
import SupplyEffect
namespace CountryChange
open WasmDecode WasmExecution
open RemovalCallers (addr)
open CheckedView (vector push)
open ListedWrite (gate)
open EmptySeeds (lengthFn itemFn)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 512
abbrev Local := Nat × CheckedRemoval.Function
structure Entry where
  main : CheckedRemoval.Function
  auth : Local
  fold : Local
  step : Local
  effect : Local
  fields : List (String × String)
  error : Nat
  deriving DecidableEq
structure Mode where
  restricted : Bool
  add : Bool
  batch : Bool
def verb (m : Mode) :=
  if m.restricted then if m.add then "restrict" else "unrestrict"
  else if m.add then "allow" else "disallow"
def name (m : Mode) :=
  if m.batch then "batch_" ++ verb m ++ "_countries"
  else (if m.add then "add_" else "remove_") ++
    (if m.restricted then "country_restriction" else "allowed_country")
def effectName (m : Mode) := "$countries_" ++
  (if m.restricted then if m.add then "block" else "unblock"
   else if m.add then "add" else "drop_allowed")
def topic (m : Mode) := "country_" ++ (if m.add then "" else "un") ++
  (if m.restricted then "restricted" else "allowed")
def discard (m : Mode) := m.restricted && !m.add
def reviewed (m : Mode) (g f j e : Nat) : Entry :=
  let t := ("value","token","Address",0)
  let n := ("value","country","u32",0)
  let v := ("value","countries","Vec<u32>",0)
  let arg := ("country","u32")
  let vec := ("countries","Vec<u32>")
  let token := ("token","Address")
  let op := "$countries_" ++ verb m
  let field := if m.restricted then "$countries_restricted" else "$countries_allowed"
  let store := if m.add then [("stmt","write",field,3),t,n,("builtin","unit","Unit",0)]
    else [("stmt","delete",field,2),t,n]
  ⟨(name m,[token,if m.batch then vec else arg,("operator","Address")],
    [("stmt","do","",1),("call","@authorize","void",1),("value","operator","Address",0),
     ("stmt","do","",1),("call","@" ++ op,"void",2),t] ++
      if m.batch then [v] else [("builtin","@vec","Vec<u32>",1),n]),
    (ListedWrite.reviewed true g 0).gate,
    (f,op,[token,vec],
      [if discard m then ("stmt","discard","",1) else ("stmt","let","done",1),
       ("builtin","@fold","Address",3),v,t,("call",op ++ "_one","Address",0)]),
    (j,op ++ "_one",[token,arg,("i","u32")],
      [("stmt","$if","",1)] ++ (if m.add then [("logic","!","bool",1)] else []) ++
      [("call","@" ++ CountryRead.name m.restricted,"bool",2),t,n,("stmt","do","",1),
       ("call","@" ++ effectName m,"void",2),t,n,("stmt","$end","",0),("stmt","return","",1),t]),
    (e,effectName m,[token,arg],store ++
      [("stmt","emit","",3),("value","'" ++ topic m ++ "'","Symbol",0),t,
       ("construct","@CountryChange","CountryChange",1),n]),[arg],2000⟩
def batch : Import := ([],[70],2)
def step : Import := ([],[71],3)
def effect : Import := ([],[72],2)
def query : Import := ([],[73],2)
structure Image where
  shared : RemovalImage.Image
  main : Body
  auth : Body
  fold : Body
  callback : Body
  change : Body
  g : Nat
  f : Nat
  j : Nat
  e : Nat
  q : Nat
  len : Nat
  get : Nat
  triple : Nat
  data : SupplyEffect.Data
def keyLen (m : Mode) := (CountryRead.label m.restricted).toUTF8.toList.length
def decode (m : Mode) (g f j e : Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let s ← RemovalImage.decode bs md
  let n := d.imports.length
  let q ← d.exports.lookup (CountryRead.name m.restricted).toUTF8.toList
  let main ← d.lookup (← d.exports.lookup (name m).toUTF8.toList)
  let auth ← d.lookup (n+g)
  let fold ← d.lookup (n+f)
  let cb ← d.lookup (n+j)
  let change ← d.lookup (n+e)
  guard (main.arity == 3 && auth.arity == 1 && fold.arity == 2 && cb.arity == 3 && change.arity == 2)
  let .localKey k := s.p.build | none
  let some aux := s.triple | none
  let key := RemovalImage.offset change.code 0
  let event := RemovalImage.offset change.code (if m.add then 11 else 10)
  let size := (topic m).toUTF8.toList.length
  let endPtr := max (key+keyLen m) (event+size)
  guard (RenounceImage.literal d.data key (keyLen m) (CountryRead.label m.restricted) &&
    RenounceImage.literal d.data event size (topic m) && endPtr ≤ aux.ptr && endPtr ≤ s.pair.ptr)
  let slots := ((((s.slots.set (n+g) gate).set (n+f) batch).set (n+j) step).set (n+e) effect).set q query
  return ⟨{s with slots := slots},main.code,auth.code,fold.code,cb.code,change.code,
    n+g,n+f,n+j,n+e,q,d.imports.idxOf lengthFn,d.imports.idxOf itemFn,k,
    ⟨key,keyLen m,event,size,WasmExpr.shortSymbol "country"⟩⟩
def mainOps (m : Mode) (i : Image) :=
  let p := i.shared.p
  let arg := if m.batch then [(32,1)] else [(16,p.newVec),(32,1),(16,p.append)]
  addr 0 ++ ((if m.batch then ScopedBatch.tag 1 75 else CountryRead.number) ++
    (addr 2 ++ ((32,2)::(16,i.g)::(26,0)::(32,0)::(arg ++ [(16,i.f),(26,0),(66,2)]))))
def stepOps (m : Mode) (i : Image) : Ops :=
  [(32,0),(32,1),(16,i.q),(if m.add then 80 else 167,0),(4,64),
   (32,0),(32,1),(16,i.e),(26,0),(11,0),(32,0)]
def changeOps (m : Mode) (i : Image) :=
  let p := i.shared.p
  let store := if m.add then [(66,2),(66,1),(16,p.put)] else [(66,1),(16,p.del)]
  CountFrames.literal i.data.key (keyLen m) p.sym ++
    (32,0)::(32,1)::(16,i.triple)::(store ++ (26,0)::SupplyEffect.eventOps p i.data)
def accepts (m : Mode) (i : Image) :=
  let s := i.shared
  let is := s.slots
  RemovalImage.linked is s.p s.q && is[i.g]? == some gate && is[i.q]? == some query &&
    is[i.f]? == some batch && is[i.j]? == some step && is[i.e]? == some effect &&
    is[i.len]? == some lengthFn && is[i.get]? == some itemFn &&
    is[i.triple]? == some RankFrames.triple && RankImage.helperOK (.localKey i.triple) s.triple &&
    i.main == (0,mainOps m i ++ [(11,0)]) &&
    i.auth == (0,ListedWrite.guardOps s ++ [(11,0)]) &&
    i.fold == (if discard m then 5 else 6,CountryFold.ops (discard m) i.len i.get i.j ++ [(11,0)]) &&
    i.callback == (0,stepOps m i ++ [(11,0)]) &&
    i.change == (0,changeOps m i ++ [(11,0)])
end CountryChange
