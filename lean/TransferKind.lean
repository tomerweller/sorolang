import ScopedChange
import EmptyHook
import WideCompare
namespace TransferKind
open WasmDecode WasmExecution
open ScopedRead (token)
open ScopedChange (query)
open RemovalRuntime (Host layer privateCall)
open RemovalImage (frame)
open CheckedView (call)
open RankFrames (load)
open WasmExpr (shortSymbol pack)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

structure Entry where
  main : CheckedRemoval.Function
  index : Nat
  helper : CheckedRemoval.Function
  fields : List (String × String)
  cases : List (String × List String)
  error : Nat
  deriving DecidableEq
def reviewed (j : Nat) : Entry :=
  let disj := ("logic","||","bool",2)
  let field := ("field",".address","Address",1)
  let probe := ("call","@is_user_allowed","bool",2)
  let yes := ("value","true","bool",0)
  let no := ("value","false","bool",0)
  ⟨("on_transfer",[("from","AccountSnapshot"),("to","AccountSnapshot"),("_amount","i128"),
      ("kind","TransferKind"),("token","Address")],
    [("stmt","let","exempt",1),("match","match:","bool",5),("value","kind","TransferKind",0),
     ("branch","Standard","bool",1),no,("branch","Delegated","bool",1),no,
     ("branch","Forced","bool",1),yes,("branch","Recovery","bool",1),yes,
     ("stmt","check","UserNotAllowed",1),disj,("value","exempt","bool",0),
     ("call","@permitted","bool",3),token,field,("value","from","AccountSnapshot",0),
     field,("value","to","AccountSnapshot",0)]),j,
   ("permitted",[("token","Address"),("from","Address"),("to","Address")],
    [("stmt","let","sender",1),probe,token,("value","from","Address",0),
     ("stmt","let","recipient",1),probe,token,("value","to","Address",0),
     ("stmt","return","",1),disj,("value","sender","bool",0),("value","recipient","bool",0)]),
    (EmptyHook.reviewed "").fields,
    [("Standard",[]),("Delegated",["Address"]),("Forced",[]),("Recovery",[])],388⟩

def permit : Import := ([],[27],3)
def fieldFn : Import := ([109],[49],2)
structure Image where
  read : ScopedRead.Image
  shared : RemovalImage.Image
  main : Body
  aux : Body
  r : Nat
  j : Nat
  len : Nat
  get : Nat
  cmp : Nat
  field : Nat
  fail : Nat
def decode (renew index : Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let read ← ScopedRead.decode renew bs md
  let r ← d.exports.lookup "is_user_allowed".toUTF8.toList
  let j := d.imports.length + index
  let main ← d.lookup (← d.exports.lookup "on_transfer".toUTF8.toList)
  let aux ← d.lookup j
  guard (main.arity == 5 && aux.arity == 3)
  let slots := (read.shared.slots.set r query).set j permit
  let idx := d.imports.idxOf
  return ⟨read,{read.shared with slots := slots},main.code,aux.code,r,j,
    idx ([118],[51],1),idx ([118],[49],2),idx WideCompare.cmp,idx fieldFn,idx MemberFrames.fail⟩
def privateOps (r : Nat) : Ops :=
  [(32,0),(32,1),(16,r),(33,3),(32,0),(32,2),(16,r),(33,4),(32,3),
   (167,0),(4,126),(66,1),(5,0),(32,4),(11,0)]
def both (a b c : Nat) := Trace.request query [a,b] fun x =>
  .request query [a,c] fun y => .result (if x%2^32 = 0 then y else 1)
def privateOK (i : Image) :=
  ScopedRead.accepts i.read && i.shared.slots[i.r]? == some query &&
  i.aux == (2,privateOps i.r ++ [(11,0)])
variable {i : Image}
theorem save (is : List Import) (f x : Nat) (tail : Ops) (l : Locals) :
    run is (f+3) ((33,3)::(32,0)::(32,2)::tail) [x] l =
      run is f tail [l 2,l 0] (update l 3 x) := rfl
theorem either (is : List Import) (f y : Nat) (l : Locals) :
    run is (f+6) [(33,4),(32,3),(167,0),(4,126),(66,1),(5,0),(32,4),(11,0)] [y] l =
      .result (if l 3%2^32 = 0 then y else 1) := by
  refine Eq.trans (b := if l 3%2^32 = 0 then Trace.result y else .result 1) ?_ ?_
  · rfl
  split <;> rfl
theorem private_run (ok : privateOK i = true) (a b c : Nat) :
    frame i.shared i.aux 14 [a,b,c] = both a b c := by
  simp only [privateOK,Bool.and_eq_true,beq_iff_eq] at ok
  rw [RemovalImage.frame_run _ _ _ _ _ _ ok.2,privateOps,load _ 13,load _ 12,
    call ok.1.2 11 _ _ _ rfl,both]
  apply congrArg (Trace.request _ _)
  funext x
  rw [save _ 8,call ok.1.2 7 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext y
  exact either _ 1 y (update (CheckedRole.localArgs [a,b,c]) 3 x)

variable {m : Type → Type} [Monad m] [LawfulMonad m]
def inner (i : Image) (h : Host m) : RemovalRuntime.Local m
  | ([],[26],2),[a,b] => ScopedRead.reader i.read h a b
  | _,_ => h.invalid
def outer (i : Image) (h : Host m) : RemovalRuntime.Local m
  | ([],[27],3),args => play (layer h (inner i h)) (frame i.shared i.aux 14 args) .ready
  | _,_ => h.invalid
def permitted (s t : ListedRead.Source m) : m Bool := do
  let sender ← ListedRead.eval s
  let recipient ← ListedRead.eval t
  return sender || recipient
theorem private_eq (ok : privateOK i = true) {h : Host m} {a b c : Nat}
    {s t : ListedRead.Source m} {o p : ScopedRead.Objects}
    (left : ScopedRead.Laws s h o i.read.ptr a b) (right : ScopedRead.Laws t h p i.read.ptr a c) :
    outer i h permit [a,b,c] = (do return (← permitted s t).toNat) := by
  have read : ScopedRead.accepts i.read = true := by
    simp only [privateOK,Bool.and_eq_true] at ok
    exact ok.1.1
  have first : inner i h query [a,b] = (do return (← ListedRead.eval s).toNat) :=
    ScopedRead.agreement left (ScopedRead.sound read left.tokenTag left.userTag)
  have second : inner i h query [a,c] = (do return (← ListedRead.eval t).toNat) :=
    ScopedRead.agreement right (ScopedRead.sound read right.tokenTag right.userTag)
  change play (layer h (inner i h)) (frame i.shared i.aux 14 [a,b,c]) .ready = _
  rw [private_run ok,both,privateCall _ _ _ rfl,first]
  simp only [privateCall h (inner i h) query rfl,second,permitted,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext x
  apply congrArg (Bind.bind _)
  funext y
  cases x <;> rfl
end TransferKind
