import ScopedRead
import ListedRuntime
namespace ScopedChange
open WasmDecode WasmExecution RemovalEffects
open WasmExpr (shortSymbol)
open CheckedView (call const_run)
open RankFrames (load)
open RemovalImage (frame)
open RemovalCallers (addr addr_run)
open ScopedRead (token user params make withKey)
open ListedWrite (gate guarded guardOps topic)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 512

structure Entry where
  main : CheckedRemoval.Function
  auth : Nat × CheckedRemoval.Function
  step : Nat × CheckedRemoval.Function
  effect : Nat × CheckedRemoval.Function
  cls : Nat
  key : String
  fields : List (String × String)
  error : Nat
  deriving DecidableEq
def verb (add : Bool) := if add then "allow" else "disallow"
def reviewed (add : Bool) (g j e : Nat) : Entry :=
  let op := ("value","operator","Address",0)
  let change := if add then "add" else "delist"
  let test := if add then [("logic","!","bool",1)] else []
  let action := if add then [("stmt","write","allowed",3),token,user,("builtin","unit","Unit",0)]
    else [("stmt","delete","allowed",2),token,user]
  ⟨(verb add ++ "_user",params ++ [("operator","Address")],
     [("stmt","do","",1),("call","@authorize","void",1),op,("stmt","let","result",1),
      ("call","@" ++ verb add,"Address",3),token,user,("value","0","u32",0)]),
    (ListedWrite.reviewed add g e).gate,
    (j,verb add,params ++ [("i","u32")],[("stmt","$if","",1)] ++ test ++
      [("call","@is_user_allowed","bool",2),token,user,("stmt","do","",1),
       ("call","@" ++ change,"void",2),token,user,("stmt","$end","",0),
       ("stmt","return","",1),token]),
    (e,change,params,action ++ [("stmt","emit","",3),("value","'" ++ topic add ++ "'","Symbol",0),
       token,("construct","@Membership","Membership",1),user]),
    1,"AllowedUser",[("user","Address")],2000⟩

def step : Import := ([],[24],3)
def effect : Import := ([],[25],2)
def query : Import := ([],[26],2)
structure Image where
  read : ScopedRead.Image
  shared : RemovalImage.Image
  main : Body
  auth : Body
  callback : Body
  change : Body
  g : Nat
  j : Nat
  e : Nat
  r : Nat
  ptr : Nat
def decode (add : Bool) (renew g j e : Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let read ← ScopedRead.decode renew bs md
  let s := read.shared
  let n := d.imports.length
  let r ← d.exports.lookup "is_user_allowed".toUTF8.toList
  let main ← d.lookup (← d.exports.lookup (verb add ++ "_user").toUTF8.toList)
  let auth ← d.lookup (n+g)
  let cb ← d.lookup (n+j)
  let change ← d.lookup (n+e)
  guard (main.arity == 3 && auth.arity == 1 && cb.arity == 3 && change.arity == 2)
  let ptr := RemovalImage.offset change.code (if add then 14 else 13)
  let len := (topic add).length
  guard (RenounceImage.literal d.data ptr len (topic add) && ptr+len ≤ s.pair.ptr &&
    s.triple.all fun t => decide (ptr+len ≤ t.ptr))
  let slots := (((s.slots.set (n+g) gate).set (n+j) step).set (n+e) effect).set r query
  return ⟨read,{s with slots := slots},main.code,auth.code,cb.code,change.code,n+g,n+j,n+e,r,ptr⟩
def mainOps (i : Image) := addr 0 ++ (addr 1 ++ (addr 2 ++
  [(32,2),(16,i.g),(26,0),(32,0),(32,1),(66,4),(16,i.j),(33,3),(66,2)]))
def branch (add : Bool) (e : Nat) : Ops :=
  [(if add then 80 else 167,0),(4,64),(32,0),(32,1),(16,e),(26,0),(11,0),(32,0)]
def callbackOps (i : Image) (add : Bool) : Ops := (32,0)::(32,1)::(16,i.r)::branch add i.e
def eventOps (p : Links) (ptr len : Nat) := RenounceFrames.make p.base ptr len ++
  [(32,0),(16,p.append),(16,p.map),(66,shortSymbol "user"),(32,1),(16,p.add),(16,p.log),(26,0),(66,2)]
def changeOps (i : Image) (add : Bool) :=
  let p := i.shared.p
  make p i.read.ptr ((if add then [(66,2),(66,1),(16,p.put)] else [(66,1),(16,p.del)]) ++
    (26,0)::eventOps p i.ptr (topic add).length)
def accepts (add : Bool) (i : Image) :=
  let s := i.shared
  ScopedRead.accepts i.read && RemovalImage.linked s.slots s.p s.q &&
  s.slots[i.g]? == some gate && s.slots[i.j]? == some step &&
  s.slots[i.e]? == some effect && s.slots[i.r]? == some query &&
  i.main == (1,mainOps i ++ [(11,0)]) && i.auth == (0,guardOps s ++ [(11,0)]) &&
  i.callback == (0,callbackOps i add ++ [(11,0)]) && i.change == (0,changeOps i add ++ [(11,0)])

def emitted (ptr len a b : Nat) := RenounceFrames.vec ptr len fun v =>
  .request CheckedView.push [v,a] fun t => .request MemberFrames.newMap [] fun m =>
  .request MemberFrames.insert [m,shortSymbol "user",b] fun data =>
  .request SetterFrames.event [t,data] fun _ => .result 2
def changed (i : Image) (add : Bool) (a b : Nat) := withKey i.read.ptr a b fun k =>
  let next := fun (_ : Nat) => emitted i.ptr (topic add).length a b
  if add then .request SetterFrames.write [k,2,1] next else .request RenounceFrames.remove [k,1] next
def callback (add : Bool) (a b : Nat) := Trace.request query [a,b] fun w =>
  if ListedWrite.cond add w = 0 then .result a else .request effect [a,b] fun _ => .result a
def requests (a b x : Nat) := Trace.request gate [x] fun _ =>
  .request step [a,b,4] fun _ => .result 2
variable {is : List Import} {p : Links} {i : Image} {add : Bool}
theorem event_run (h : Linked is p) (f ptr len : Nat) (l : Locals) :
    run is (f+15) (eventOps p ptr len) [] l = emitted ptr len (l 0) (l 1) := by
  rw [eventOps,RenounceFrames.make_run h.base (f+10),emitted]
  apply congrArg (RenounceFrames.vec _ _)
  funext v
  rw [load _ (f+9),call h.base.base.2.1 (f+8) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext t
  refine Eq.trans (SetterFrames.keep h.base.map (f+7) _ [] [t] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext m
  rw [const_run _ (f+6),load _ (f+5)]
  refine Eq.trans (SetterFrames.keep h.add (f+4) _ [l 1,shortSymbol "user",m] [t] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext data
  exact call h.base.log (f+3) [(26,0),(66,2)] [data,t] l rfl
theorem change_run (h : Linked i.shared.slots i.shared.p) (l : Locals) :
    run i.shared.slots 28 (changeOps i add) [] l = changed i add (l 0) (l 1) := by
  rw [changeOps,ScopedRead.make_run h 19,changed]
  apply congrArg (withKey _ _ _)
  funext k
  cases add <;> simp only [Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append]
  · rw [const_run _ 18,call h.base.del 17 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext _
    rw [SetterFrames.drop_run _ 16,event_run h 1]
  · rw [const_run _ 18,const_run _ 17,call h.put 16 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext _
    rw [SetterFrames.drop_run _ 15,event_run h 0]
theorem choose {e : Nat} (link : is[e]? = some effect) (w : Nat) (l : Locals) :
    run is 9 (branch add e) [w] l =
      if ListedWrite.cond add w = 0 then Trace.result (l 0) else
        .request effect [l 0,l 1] fun _ => .result (l 0) := by
  refine Eq.trans (b := if ListedWrite.cond add w = 0 then Trace.result (l 0) else
    run is 5 [(16,e),(26,0),(32,0)] [l 1,l 0] l) ?_ ?_
  · cases add <;> rfl
  rw [call link 4 _ _ _ rfl]
  rfl
structure Runs (i : Image) (add : Bool) (a b x : Nat) : Prop where
  read : ScopedRead.Runs i.read a b
  main : frame i.shared i.main 28 [a,b,x] = requests a b x
  auth : frame i.shared i.auth 22 [x] = guarded x
  cb : ∀ n, frame i.shared i.callback 12 [a,b,n] = callback add a b
  change : frame i.shared i.change 28 [a,b] = changed i add a b
theorem sound (ok : accepts add i = true) {a b x : Nat}
    (ha : a &&& 255 = 77) (hb : b &&& 255 = 77) (hx : x &&& 255 = 77) :
    Runs i add a b x := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨read,links⟩,g⟩,j⟩,e⟩,r⟩,main⟩,auth⟩,cb⟩,change⟩ := ok
  obtain ⟨p,q⟩ := RemovalImage.links links
  refine ⟨ScopedRead.sound read ha hb,?_,?_,?_,?_⟩
  · let l := CheckedRole.localArgs [a,b,x]
    rw [RemovalImage.frame_run _ _ _ _ _ _ main,mainOps,addr_run _ 21 0 l _ ha,
      addr_run _ 15 1 l _ hb,addr_run _ 9 2 l _ hx,load _ 9,call g 8 _ _ _ rfl,requests]
    apply congrArg (Trace.request _ _)
    funext _
    rw [SetterFrames.drop_run _ 7,load _ 6,load _ 5,const_run _ 4,call j 3 _ _ _ rfl]
    rfl
  · rw [RemovalImage.frame_run _ _ _ _ _ _ auth]
    exact ListedWrite.guard_run _ p q.auth (CheckedRole.localArgs [x])
  · intro n
    rw [RemovalImage.frame_run _ _ _ _ _ _ cb,callbackOps,load _ 11,load _ 10,call r 9 _ _ _ rfl,callback]
    apply congrArg (Trace.request _ _)
    funext w
    exact choose e w (CheckedRole.localArgs [a,b,n])
  · rw [RemovalImage.frame_run _ _ _ _ _ _ change]
    exact change_run p (CheckedRole.localArgs [a,b])
end ScopedChange
