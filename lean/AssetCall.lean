import ListedRuntime
import EmptyHook
namespace AssetCall
open WasmDecode WasmExecution
open WasmExpr (pack shortSymbol)
open CheckedView (call const_run vector push)
open RankFrames (load)
open RemovalCallers (addr addr_run)
open ListedWrite (gate guarded)
open RemovalImage (frame)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 512
structure Entry where
  main : CheckedRemoval.Function
  index : Nat
  helper : CheckedRemoval.Function
  params : List (String × String)
  cls : Nat
  key : String
  missing : Nat
  role : Nat
  admin : Nat
  deriving DecidableEq
inductive Method where
  | mint | clawback | authorize
  deriving DecidableEq
def name : Method → String
  | .mint => "mint"
  | .clawback => "clawback"
  | .authorize => "set_authorized"
def target : Method → String
  | .mint => "to"
  | .clawback => "from"
  | .authorize => "id"
def reviewed (m : Method) (idx : Nat) : Entry :=
  let value := if m = .authorize then ("authorize","bool") else ("amount","i128")
  let args := [(target m,"Address"),value]
  let helper := (ListedWrite.reviewed true idx 0).gate.2
  ⟨(name m,args ++ [("operator","Address")],
    [("stmt","do","",1),("call","@manager_auth","void",1),("value","operator","Address",0),
     ("stmt","do","",1),("external","Asset." ++ name m,"void",3),
     ("require","SACNotSet","Address",1),("read","asset","Option<Address>",0),
     ("value",target m,"Address",0),("value",value.1,value.2,0)]),
    idx,("manager_auth",helper.2),args,2,"#Sac",109,2000,2001⟩

def invokeFn : Import := ([100],[95],3)
def key := shortSymbol "Sac"
structure Image where
  shared : RemovalImage.Image
  main : Body
  aux : Body
  manager : Nat
  invoke : Nat
def decode (m : Method) (index : Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let s ← RemovalImage.decode bs md
  let main ← d.lookup (← d.exports.lookup (name m).toUTF8.toList)
  let j := d.imports.length+index
  let aux ← d.lookup j
  guard (main.arity == 3 && aux.arity == 1)
  if m = .authorize then
    guard (RenounceImage.literal d.data 0 14 "set_authorized" && 14 ≤ s.pair.ptr &&
      s.triple.all fun t => decide (14 ≤ t.ptr))
  return ⟨{s with slots := s.slots.set j gate},main.code,aux.code,j,d.imports.idxOf invokeFn⟩
def returned (j : Nat) : Ops :=
  [(34,j),(66,2),(82,0),(4,64),(0,0),(11,0),(32,j),(26,0),(66,2)]
def args (i : Image) (j : Nat) : Ops :=
  let p := i.shared.p
  [(16,p.newVec),(32,0),(16,p.append),(32,1),(16,p.append),(16,i.invoke)] ++ returned j
def label (i : Image) (m : Method) : Ops :=
  if m = .authorize then [(66,pack 0),(66,pack 14),(16,i.shared.p.sym)] else [(66,shortSymbol (name m))]
def slot (m : Method) := if m = .authorize then 3 else 4
def asset (p : RenounceFrames.Links) (j : Nat) (tail : Ops) :=
  (16,p.newVec)::(66,key)::(16,p.append)::RequiredRead.stacked p ⟨j,j+1,0,2,77,109⟩ tail
def suffix (i : Image) (m : Method) :=
  asset i.shared.p.base (slot m) (label i m ++ args i (slot m+2))
def boolean : Ops := [(32,1),(66,1),(86,0),(4,64),(0,0),(11,0)]
def ops (i : Image) (m : Method) :=
  addr 0 ++ ((if m = .authorize then boolean else EmptyHook.number) ++
    (addr 2 ++ (32,2)::(16,i.manager)::(26,0)::suffix i m))
def accepts (m : Method) (i : Image) :=
  let s := i.shared
  RemovalImage.linked s.slots s.p s.q && s.slots[i.manager]? == some gate &&
  s.slots[i.invoke]? == some invokeFn && i.aux == (0,ListedWrite.guardOps s ++ [(11,0)]) &&
  i.main == (slot m,ops i m ++ [(11,0)])
def sent (t fn a b : Nat) := Trace.request vector [] fun v =>
  .request push [v,a] fun u => .request push [u,b] fun xs =>
    .request invokeFn [t,fn,xs] fun r => if r = 2 then .result 2 else .trap
def send (m : Method) (a b t : Nat) :=
  if m = .authorize then Trace.request CountFrames.fromBytes [pack 0,pack 14] fun fn => sent t fn a b
  else sent t (shortSymbol (name m)) a b
def required (j : Nat) (next : Nat → Trace) :=
  Trace.request vector [] fun v => .request push [v,key] fun k =>
    RequiredRead.requests ⟨j,j+1,0,2,77,109⟩ k next
def requests (m : Method) (a b x : Nat) := Trace.request gate [x] fun _ =>
  required (slot m) (send m a b)
variable {i : Image} {is : List Import} {p : RenounceFrames.Links}
theorem returned_run (is : List Import) (f j w : Nat) (l : Locals) :
    run is (f+8) (returned j) [w] l = if w = 2 then .result 2 else .trap := by
  refine Eq.trans (b := if (if w = 2 then 0 else 1 : Nat) = 0 then Trace.result 2 else .trap) ?_ ?_
  · rfl
  by_cases ok : w = 2 <;> simp [ok]
theorem args_run (h : RenounceFrames.Linked i.shared.slots i.shared.p.base)
    (link : i.shared.slots[i.invoke]? = some invokeFn) (f j t fn : Nat) (l : Locals) :
    run i.shared.slots (f+14) (args i j) [fn,t] l = sent t fn (l 0) (l 1) := by
  simp only [args,List.cons_append,List.nil_append,sent]
  refine Eq.trans (SetterFrames.keep h.base.1 (f+13) _ [] [fn,t] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext v
  rw [load _ (f+12)]
  refine Eq.trans (SetterFrames.keep h.base.2.1 (f+11) _ [l 0,v] [fn,t] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext u
  rw [load _ (f+10)]
  refine Eq.trans (SetterFrames.keep h.base.2.1 (f+9) _ [l 1,u] [fn,t] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext xs
  rw [call link (f+8) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  exact returned_run _ f j w _
theorem send_run (h : RenounceFrames.Linked i.shared.slots i.shared.p.base)
    (link : i.shared.slots[i.invoke]? = some invokeFn) (m : Method) (f j t : Nat) (l : Locals) :
    run i.shared.slots (f+17) (label i m ++ args i j) [t] l = send m (l 0) (l 1) t := by
  rw [label,send]
  split
  · simp only [List.cons_append,List.nil_append]
    rw [const_run _ (f+16),const_run _ (f+15)]
    refine Eq.trans (SetterFrames.keep h.sym (f+14) _ [pack 14,pack 0] [t] l rfl) ?_
    apply congrArg (Trace.request _ _)
    funext fn
    exact args_run h link f j t fn l
  · exact (const_run _ (f+16) _ _ _ _).trans (args_run h link (f+2) j t _ l)
theorem asset_run (h : RenounceFrames.Linked is p) (j f : Nat) (tail : Ops) (l : Locals)
    (next : Nat → Trace)
    (cont : ∀ k w, run is f tail [w] (update (update l j k) (j+1) w) = next w) :
    run is (f+18) (asset p j tail) [] l = required j next := by
  rw [asset,required,call h.base.1 (f+17) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext v
  rw [const_run _ (f+16),call h.base.2.1 (f+15) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext k
  rw [RequiredRead.stacked_run h _ _ _ _ f]
  exact congrArg (RequiredRead.requests _ k) (funext (cont k))
def valid (m : Method) (b : Nat) := if m = .authorize then b ≤ 1 else EmptyHook.tagged b
theorem value_run (is : List Import) (m : Method) (tail : Ops) (l : Locals)
    (ok : valid m (l 1)) :
    ∃ f u, run is 60 ((if m = .authorize then boolean else EmptyHook.number) ++ tail) [] l =
      run is (f+49) tail [] u ∧ u 0 = l 0 ∧ u 1 = l 1 ∧ u 2 = l 2 := by
  unfold valid at ok
  split at ok <;> rename_i eq
  · rw [ite_eq_left eq]
    have step (f : Nat) : run is (f+5) (boolean ++ tail) [] l =
        if (if l 1 > 1 then 1 else 0 : Nat) = 0 then run is (f+1) tail [] l else .trap := rfl
    refine ⟨7,l,?_,rfl,rfl,rfl⟩
    rw [step 55,ite_eq_right (Nat.not_lt.mpr ok),ite_eq_left rfl]
  · rw [ite_eq_right eq]
    let u := update l 3 (l 1 &&& 255)
    have step (f : Nat) : run is (f+12) (EmptyHook.number ++ tail) [] l =
        if ((if l 1 &&& 255 = 11 then 0 else 1 : Nat) &&& (if u 3 = 69 then 0 else 1 : Nat)) = 0
        then run is (f+1) tail [] u else .trap := rfl
    refine ⟨0,u,?_,rfl,rfl,rfl⟩
    rw [step 48,show u 3 = l 1 &&& 255 by simp [u,update]]
    rcases ok with h|h <;> rw [h] <;> rfl
structure Runs (i : Image) (m : Method) (a b x : Nat) : Prop where
  main : frame i.shared i.main 66 [a,b,x] = requests m a b x
  auth : frame i.shared i.aux 22 [x] = guarded x
theorem sound {m : Method} {a b x : Nat} (ok : accepts m i = true)
    (ha : a &&& 255 = 77) (hb : valid m b) (hx : x &&& 255 = 77) : Runs i m a b x := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨links,gateEq⟩,invoke⟩,aux⟩,main⟩ := ok
  obtain ⟨p,q⟩ := RemovalImage.links links
  constructor
  · let l := CheckedRole.localArgs [a,b,x]
    obtain ⟨f,u,step,u0,u1,u2⟩ := value_run i.shared.slots m
      (addr 2 ++ (32,2)::(16,i.manager)::(26,0)::suffix i m) l hb
    rw [RemovalImage.frame_run _ _ _ _ _ _ main,ops,addr_run _ 59 0 l _ ha,step,
      addr_run _ (f+42) 2 u _ (u2.symm ▸ hx),load _ (f+42),call gateEq (f+41) _ _ _ rfl,
      u2,requests]
    apply congrArg (Trace.request _ _)
    funext _
    rw [SetterFrames.drop_run _ (f+40),suffix]
    apply asset_run p.base _ (f+22)
    intro k w
    rw [send_run p.base invoke m (f+5)]
    change u 0 = a at u0
    change u 1 = b at u1
    cases m <;> simp [slot,update,u0,u1]
  · rw [RemovalImage.frame_run _ _ _ _ _ _ aux]
    exact ListedWrite.guard_run _ p q.auth (CheckedRole.localArgs [x])
end AssetCall
