import ListedRead
import ManagerUpgrade
namespace ListedWrite
open WasmDecode WasmExecution WasmStorage RemovalEffects
open CheckedView (call const_run)
open RankFrames (load)
open SetterFrames (drop_run keep)
open RemovalImage (frame)
open RemovalCallers (addr addr_run)
open ListedRead (account key)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 512
structure Entry where
  main : CheckedRemoval.Function
  gate : Nat × CheckedRemoval.Function
  effect : Nat × CheckedRemoval.Function
  cls : Nat
  key : String
  error : Nat
  deriving DecidableEq
def topic (add : Bool) := if add then "user_allowed" else "user_disallowed"
def name (add : Bool) := if add then "allow" else "disallow"
def reviewed (add : Bool) (g e : Nat) : Entry :=
  let op := ("value","operator","Address",0)
  let helper := if add then "add" else "erase_listing"
  let test := if add then [("logic","!","bool",1)] else []
  let effect := if add then [("stmt","write","listed",2),account,("builtin","unit","Unit",0)]
    else [("stmt","delete","listed",1),account]
  ⟨(name add,[("account","Address"),("operator","Address")],
     [("stmt","do","",1),("call","@authorize","void",1),op,("stmt","$if","",1)] ++ test ++
     [("builtin","@present","bool",1),("read","#listed","Option<Unit>",1),account,
      ("stmt","do","",1),("call","@" ++ helper,"void",1),account,("stmt","$end","",0)]),
   (g,"authorize",[("operator","Address")],[("stmt","check","UnauthorizedRole",1),
     ("builtin","@is_some","bool",1),("call","@has_role","Option<u32>",2),op,
     ("value","'manager'","Symbol",0),("stmt","auth","",1),op]),
   (e,helper,[("account","Address")],effect ++ [("stmt","emit","",3),
     ("value","'" ++ topic add ++ "'","Symbol",0),account,("builtin","@empty_map","Map<Symbol,Val>",0)]),
   1,"Allowed",2000⟩

def gate : Import := ([],[20],1)
def effect : Import := ([],[21],1)
structure Image where
  shared : RemovalImage.Image
  main : Body
  guardBody : Body
  change : Body
  g : Nat
  e : Nat
  ptr : Nat
def decode (add : Bool) (g e : Nat) (bs md : Bytes) : Option Image := do
  let dir ← ExportSlice.directory md bs
  let s ← RemovalImage.decode bs md
  let n := dir.imports.length
  let main ← dir.lookup (← dir.exports.lookup (name add).toUTF8.toList)
  let auth ← dir.lookup (n+g)
  let change ← dir.lookup (n+e)
  guard (main.arity == 2 && auth.arity == 1 && change.arity == 1)
  let ptr := RemovalImage.offset change.code (if add then 8 else 7)
  let len := (topic add).length
  guard (RenounceImage.literal dir.data ptr len (topic add) && ptr+len ≤ s.pair.ptr &&
    s.triple.all fun t => decide (ptr+len ≤ t.ptr))
  let slots := (s.slots.set (n+g) gate).set (n+e) effect
  return ⟨{s with slots := slots},main.code,auth.code,change.code,n+g,n+e,ptr⟩

def guardOps (s : RemovalImage.Image) : Ops :=
  [(32,0),(66,ManagerUpgrade.role),(16,s.p.rank),(66,2),(82,0)] ++
  RemovalFrames.guardOps s.p 2000 [(32,0),(16,s.q.auth),(26,0),(66,2)]
def eventOps (p : Links) (ptr len : Nat) :=
  RenounceFrames.make p.base ptr len ++ [(32,0),(16,p.append),(16,p.map),(16,p.log),(26,0),(66,2)]
def changeOps (p : Links) (add : Bool) (ptr : Nat) : Ops :=
  (66,key)::(32,0)::(16,p.pair)::
    ((if add then [(66,2),(66,1),(16,p.put)] else [(66,1),(16,p.del)]) ++
      ((26,0)::eventOps p ptr (topic add).length))
def branch (add : Bool) (e : Nat) : Ops :=
  [(if add then 80 else 167,0),(4,64),(32,0),(16,e),(26,0),(11,0),(66,2)]
def ops (i : Image) (add : Bool) := addr 0 ++ (addr 1 ++
  ([(32,1),(16,i.g),(26,0),(66,key),(32,0),(16,i.shared.p.pair),(34,2),(66,1),(16,i.shared.p.has)]
    ++ branch add i.e))
def accepts (add : Bool) (i : Image) :=
  let s := i.shared
  RemovalImage.linked s.slots s.p s.q &&
  WasmKeyMemory.check s.pair.imports 2 s.pair.body == some s.pair.ptr &&
  s.slots[i.g]? == some gate && s.slots[i.e]? == some effect &&
  i.main == (1,ops i add ++ [(11,0)]) && i.guardBody == (0,guardOps s ++ [(11,0)]) &&
  i.change == (0,changeOps s.p add i.ptr ++ [(11,0)])
def guarded (x : Nat) := Trace.request rank [x,ManagerUpgrade.role] fun w =>
  if w = 2 then TransferBranches.abort 2000 else .request CheckedAdmin.auth [x] fun _ => .result 2
def emitted (ptr len a : Nat) := RenounceFrames.vec ptr len fun v =>
  .request CheckedView.push [v,a] fun t => .request MemberFrames.newMap [] fun m =>
    .request SetterFrames.event [t,m] fun _ => .result 2
def changed (add : Bool) (ptr a : Nat) := IndexedFrames.withKey key a fun k =>
  let next := fun (_ : Nat) => emitted ptr (topic add).length a
  if add then .request SetterFrames.write [k,2,1] next else .request RenounceFrames.remove [k,1] next
def cond (add : Bool) (w : Nat) := if add then (if w = 0 then 1 else 0) else w%2^32
def requests (add : Bool) (a x : Nat) := Trace.request gate [x] fun _ =>
  IndexedFrames.withKey key a fun k => .request hasKey [k,1] fun w =>
    if cond add w = 0 then .result 2 else .request effect [a] fun _ => .result 2

variable {is : List Import} {p : Links} {i : Image} {add : Bool}
theorem guard_run (s : RemovalImage.Image) (h : Linked s.slots s.p)
    (auth : s.slots[s.q.auth]? = some CheckedAdmin.auth) (l : Locals) :
    run s.slots 22 (guardOps s) [] l = guarded (l 0) := by
  simp only [guardOps,List.cons_append,List.nil_append]
  rw [load _ 21,const_run _ 20,call h.rank 19 _ _ _ rfl,guarded]
  apply congrArg (Trace.request _ _)
  funext w
  rw [ManagerUpgrade.present _ 17,RemovalFrames.guard_run h 12,load _ 14,call auth 13 _ _ _ rfl]
  by_cases eq : w = 2 <;> simp [eq] <;> rfl

theorem event_run (h : Linked is p) (f ptr len : Nat) (l : Locals) :
    run is (f+12) (eventOps p ptr len) [] l = emitted ptr len (l 0) := by
  rw [eventOps,RenounceFrames.make_run h.base (f+7),emitted]
  apply congrArg (RenounceFrames.vec _ _)
  funext v
  rw [load _ (f+6),call h.base.base.2.1 (f+5) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext t
  refine Eq.trans (keep h.base.map (f+4) [(16,p.log),(26,0),(66,2)] [] [t] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext m
  rw [call h.base.log (f+3) _ _ _ rfl]
  rfl

theorem change_run (h : Linked is p) (ptr : Nat) (l : Locals) :
    run is 22 (changeOps p add ptr) [] l = changed add ptr (l 0) := by
  rw [changeOps,const_run _ 21,load _ 20,call h.pair 19 _ _ _ rfl,changed,IndexedFrames.withKey]
  apply congrArg (Trace.request _ _)
  funext k
  cases add <;> simp only [Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append]
  · rw [const_run _ 18,call h.base.del 17 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext _
    rw [drop_run _ 16,event_run h 4]
  · rw [const_run _ 18,const_run _ 17,call h.put 16 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext _
    rw [drop_run _ 15,event_run h 3]

theorem choose {j : Nat} (h : is[j]? = some effect) (w : Nat) (l : Locals) :
    run is 9 (branch add j) [w] l =
      if cond add w = 0 then Trace.result 2 else .request effect [l 0] fun _ => .result 2 := by
  refine Eq.trans (b := if cond add w = 0 then Trace.result 2 else
    run is 6 [(16,j),(26,0),(66,2)] [l 0] l) ?_ ?_
  · cases add <;> rfl
  rw [call h 5 _ _ _ rfl]
  rfl

theorem prepare (is : List Import) (f k : Nat) (tail : Ops) (l : Locals) :
    run is (f+2) ((34,2)::(66,1)::tail) [k] l =
      run is f tail [1,k] (update l 2 k) := rfl

theorem main_run (h : Linked i.shared.slots i.shared.p) (g : i.shared.slots[i.g]? = some gate)
    (e : i.shared.slots[i.e]? = some effect) (l : Locals)
    (a : l 0 &&& 255 = 77) (x : l 1 &&& 255 = 77) :
    run i.shared.slots 30 (ops i add) [] l = requests add (l 0) (l 1) := by
  rw [ops,addr_run _ 23 0 l _ a,addr_run _ 17 1 l _ x]
  simp only [List.cons_append,List.nil_append]
  rw [load _ 17,call g 16 _ _ _ rfl,requests]
  apply congrArg (Trace.request _ _)
  funext _
  rw [drop_run _ 15,const_run _ 14,load _ 13,call h.pair 12 _ _ _ rfl,IndexedFrames.withKey]
  apply congrArg (Trace.request _ _)
  funext k
  rw [prepare _ 10,call h.base.base.2.2.1 9 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  rw [choose e]
  rfl

structure Runs (i : Image) (add : Bool) (a x : Nat) : Prop where
  valid : CheckedRole.Valid i.shared.pair
  main : frame i.shared i.main 30 [a,x] = requests add a x
  guard : frame i.shared i.guardBody 22 [x] = guarded x
  effect : frame i.shared i.change 22 [a] = changed add i.ptr a
theorem sound (ok : accepts add i = true) {a x : Nat} (ha : a &&& 255 = 77) (hx : x &&& 255 = 77) :
    Runs i add a x := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨linked,valid⟩,g⟩,e⟩,main⟩,auth⟩,effect⟩ := ok
  obtain ⟨p,q⟩ := RemovalImage.links linked
  refine ⟨valid,?_,?_,?_⟩
  · rw [RemovalImage.frame_run _ _ _ _ _ _ main]
    exact main_run p g e (CheckedRole.localArgs [a,x]) ha hx
  · rw [RemovalImage.frame_run _ _ _ _ _ _ auth]
    exact guard_run _ p q.auth (CheckedRole.localArgs [x])
  · rw [RemovalImage.frame_run _ _ _ _ _ _ effect]
    exact change_run p i.ptr (CheckedRole.localArgs [a])
end ListedWrite
