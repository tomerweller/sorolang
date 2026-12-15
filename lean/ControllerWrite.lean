import RenewRequired
import RemovalRuntime
namespace ControllerWrite
open WasmExecution WasmDecode
open WasmExpr (pack)
open CheckedView (call const_run)
open IndexedFrames (pair)
open CountFrames (literal literal_run fromBytes longKey)
open SetterFrames (write drop_run)
open RankFrames (load)
open CheckedRole (localArgs)
open MemberFrames (fail errorWord)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

structure Entry where
  main : CheckedRemoval.Function
  helper : Option (Nat × CheckedRemoval.Function)
  cls : Nat
  key : String
  error : Nat
  deriving DecidableEq
def reviewed (index : Option Nat) : Entry :=
  let token := ("value","token","Address",0)
  let controller := ("value","compliance","Address",0)
  let admin := ("value","admin","Option<Address>",0)
  let args := [("token","Address"),("compliance","Address")]
  let save := fun slot => [("stmt","write",slot,2),token,controller]
  let rest := if index.isSome then
    [("stmt","do","",1),("call","@$countries_set_controller","void",2),token,controller]
    else save "controllers"
  ⟨("set_compliance_address",args ++ [("_operator","Address")],
    [("stmt","let","admin",1),("call","@get_admin","Option<Address>",0),
     ("stmt","check","AdminNotSet",1),("builtin","@is_some","bool",1),admin,
     ("stmt","auth","",1),("builtin","@unwrap","Address",1),admin] ++ rest),
   index.map (fun j => (j,"$countries_set_controller",args,save "$countries_controllers")),
   1,"Compliance",2001⟩
def admin : Import := ([],[1],0)
def nested : Import := ([],[2],2)
structure Image where
  base : CountImage.Image
  main : Body
  extra : Option (Nat × Body)
  slots : List Import
  getter : Nat
  abort : Nat
  authorize : Nat
  put : Nat
def decode (index : Option Nat) (bs md : Bytes) : Option Image := do
  let base ← RenewRequired.decode bs md
  let dir ← ExportSlice.directory md bs
  let fn ← dir.lookup (← dir.exports.lookup "set_compliance_address".toUTF8.toList)
  let getter ← dir.exports.lookup "get_admin".toUTF8.toList
  let is := dir.imports
  guard (fn.arity == 3 && !(is.any fun x => x.1.isEmpty))
  let extra ← index.mapM fun j => do
    let aux ← dir.lookup (is.length+j)
    guard (aux.arity == 2)
    return (is.length+j,aux.code)
  let slots := is ++ dir.arities.zipIdx.map fun (n,k) =>
    let j := is.length+k
    if j == getter then admin else if j == base.links.helper then pair else
      if index == some k then nested else ([],[255],n)
  return ⟨base,fn.code,extra,slots,getter,is.idxOf fail,is.idxOf CheckedAdmin.auth,is.idxOf write⟩

def save (i : Image) := literal i.base.ptr 10 i.base.idx ++
  [(32,0),(16,i.base.links.helper),(32,1),(66,1),(16,i.put),(26,0),(66,2)]
def rest (i : Image) : Ops := match i.extra with
  | none => save i
  | some (j,_) => [(32,0),(32,1),(16,j),(26,0),(66,2)]
def gate (i : Image) : Ops :=
  [(34,3),(66,2),(82,0),(69,0),(4,64),(66,errorWord 2001),(16,i.abort),(0,0),(11,0),
   (32,3),(34,4),(66,2),(81,0),(4,64),(0,0),(11,0),(32,4),(16,i.authorize),(26,0)] ++ rest i
def ops (i : Image) := RemovalCallers.addr 0 ++ (RemovalCallers.addr 1 ++
  (RemovalCallers.addr 2 ++ ((16,i.getter)::gate i)))
def accepts (i : Image) := CountImage.checks i.base 10 RenewRequired.text &&
  i.slots[i.getter]? == some admin && i.slots[i.abort]? == some fail &&
  i.slots[i.authorize]? == some CheckedAdmin.auth && i.slots[i.put]? == some write &&
  i.slots[i.base.idx]? == some fromBytes && i.slots[i.base.links.helper]? == some pair &&
  i.main == (2,ops i ++ [(11,0)]) &&
  match i.extra with
  | none => true
  | some (j,code) => i.slots[j]? == some nested && code == (0,save i ++ [(11,0)])
def frame (i : Image) (body : Body) (f : Nat) (args : List Nat) : Trace := Id.run do
  let (11,0)::rev := body.2.reverse | return .invalid
  return run i.slots f rev.reverse [] (localArgs args)
def store (ptr a b : Nat) := longKey ptr 10 a fun k =>
  .request write [k,b,1] fun _ => .result 2
def suffix (i : Image) (a b : Nat) := match i.extra with
  | none => store i.base.ptr a b
  | some _ => Trace.request nested [a,b] fun _ => .result 2
def requests (i : Image) (a b : Nat) := Trace.request admin [] fun w =>
  if w = 2 then TransferBranches.abort 2001 else
    .request CheckedAdmin.auth [w] fun _ => suffix i a b

variable {i : Image}
theorem saved (sym : i.slots[i.base.idx]? = some fromBytes)
    (aux : i.slots[i.base.links.helper]? = some pair) (put : i.slots[i.put]? = some write)
    (l : Locals) : run i.slots 12 (save i) [] l = store i.base.ptr (l 0) (l 1) := by
  rw [save,literal_run sym 9,store,longKey]
  apply congrArg (Trace.request _ _)
  funext name
  rw [load i.slots 8,call aux 7 _ _ _ rfl,IndexedFrames.withKey]
  apply congrArg (Trace.request _ _)
  funext k
  rw [load i.slots 6,const_run i.slots 5,call put 4 _ _ _ rfl]
  rfl

def unwrap (j auth : Nat) (tail : Ops) : Ops :=
  [(32,j),(34,j+1),(66,2),(81,0),(4,64),(0,0),(11,0),(32,j+1),(16,auth),(26,0)] ++ tail
theorem split_gate (is : List Import) (j abort auth f w : Nat) (tail : Ops) (l : Locals) :
    run is (f+6) ([(34,j),(66,2),(82,0),(69,0),(4,64),(66,errorWord 2001),(16,abort),
      (0,0),(11,0)] ++ unwrap j auth tail) [w] l =
    if w = 2 then run is f ((16,abort)::(0,0)::unwrap j auth tail) [errorWord 2001] (update l j w)
    else run is (f+1) (unwrap j auth tail) [] (update l j w) := by
  refine Eq.trans (b := if (if (if w = 2 then 0 else 1 : Nat) = 0 then 1 else 0 : Nat) = 0
    then run is (f+1) (unwrap j auth tail) [] (update l j w)
    else run is f ((16,abort)::(0,0)::unwrap j auth tail) [errorWord 2001] (update l j w)) ?_ ?_
  · rfl
  by_cases eq : w = 2 <;> simp [eq]

theorem unwrap_run (is : List Import) (j auth f w : Nat) (tail : Ops) (l : Locals) (ne : w ≠ 2) :
    run is (f+6) (unwrap j auth tail) [] (update l j w) =
    run is f ((16,auth)::(26,0)::tail) [w] (update (update l j w) (j+1) w) := by
  refine Eq.trans (b := if (if w = 2 then 1 else 0 : Nat) = 0 then
    run is f ((16,auth)::(26,0)::tail) [w] (update (update l j w) (j+1) w)
    else .trap) ?_ ?_
  · let v := update l j w j
    let u := update (update l j w) (j+1) v
    refine Eq.trans (b := if (if v = 2 then 1 else 0 : Nat) = 0 then
      run is f ((16,auth)::(26,0)::tail) [u (j+1)] u else .trap) rfl ?_
    rw [show u (j+1) = v by simp [u,update]]
    unfold u
    rw [show v = w by simp [v,update]]
  simp [ne]

theorem gate_run (missing : i.slots[i.abort]? = some fail)
    (auth : i.slots[i.authorize]? = some CheckedAdmin.auth) (l : Locals) (w : Nat)
    (tail : ∀ t, run i.slots 12 (rest i) [] t = suffix i (t 0) (t 1)) :
    run i.slots 25 (gate i) [w] l =
      if w = 2 then TransferBranches.abort 2001 else
        .request CheckedAdmin.auth [w] fun _ => suffix i (l 0) (l 1) := by
  refine Eq.trans (split_gate i.slots 3 i.abort i.authorize 19 w (rest i) l) ?_
  split
  · rw [call missing 18 _ _ _ rfl]
    rfl
  rename_i ne
  rw [unwrap_run _ 3 _ 14 _ _ _ ne,call auth 13 _ _ _ rfl]
  simp only [drop_run i.slots 12,tail]
  rfl
theorem sound (ok : accepts i = true) (a b c : Nat)
    (ha : a &&& 255 = 77) (hb : b &&& 255 = 77) (hc : c &&& 255 = 77) :
    CheckedCount.KeyReady 10 RenewRequired.text i.base.helper i.base.ptr (CountImage.initial i.base) ∧
    frame i i.main 44 [a,b,c] = requests i a b ∧
    ∀ j body, i.extra = some (j,body) → frame i body 12 [a,b] = store i.base.ptr a b := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨base,get⟩,missing⟩,auth⟩,put⟩,sym⟩,aux⟩,main⟩,extra⟩ := ok
  refine ⟨(CountImage.checked _ _ _ base).1,?_,?_⟩
  · have tail (t : Locals) : run i.slots 12 (rest i) [] t = suffix i (t 0) (t 1) := by
      cases e : i.extra with
      | none =>
        simp only [rest,suffix,e]
        exact saved sym aux put t
      | some v =>
        obtain ⟨j,body⟩ := v
        simp only [e,Bool.and_eq_true,beq_iff_eq] at extra
        simp only [rest,suffix,e]
        rw [load i.slots 11,load i.slots 10,call extra.1 9 _ _ _ rfl]
        rfl
    let l := localArgs [a,b,c]
    have start : frame i i.main 44 [a,b,c] = run i.slots 44 (ops i) [] l := by simp [frame,main,l]
    rw [start,ops,RemovalCallers.addr_run _ 37 0 l _ ha,RemovalCallers.addr_run _ 31 1 l _ hb,
      RemovalCallers.addr_run _ 25 2 l _ hc,call get 25 _ _ _ rfl,requests]
    exact congrArg (Trace.request _ _) (funext fun w => gate_run missing auth l w tail)
  · intro j body e
    simp only [e,Bool.and_eq_true,beq_iff_eq] at extra
    simp [frame,extra.2]
    exact saved sym aux put (localArgs [a,b])

theorem done (ptr a b : Nat) : RankFrames.Ends (store ptr a b) :=
  .request fun _ _ => .request fun _ _ => .request fun _ _ => .result
theorem ends (i : Image) (a b : Nat) : RankFrames.Ends (requests i a b) := by
  apply Terminates.request
  intro w _
  split
  · exact .request fun _ _ => .trap
  apply Terminates.request
  intro _ _
  unfold suffix
  cases i.extra with
  | none => exact done _ _ _
  | some _ => exact .request fun _ _ => .result

open CheckedRole (Host dispatch)
open WasmKeyMemory (Memory)
variable {m : Type → Type} [Monad m] [LawfulMonad m]
def calls (i : Image) (h : Host m) (getter : m Nat) : Host m :=
  let base := dispatch pair h i.base.helper
  {base with call := fun fn args st => do
    if fn = admin then return (← getter,st)
    if fn = nested then
      let some (_,body) := i.extra | return (← h.invalid,st)
      return (← play base (frame i body 12 args) st,st)
    base.call fn args st}

structure Laws (h : Host m) (a b name vec ptr : Nat) (save : m Unit) : Prop where
  keyBound : name < 2^64
  argBound : a < 2^64
  symbol : ∀ mem, ptr+10 ≤ 65536 → CheckedCount.bytes mem ptr 10 = RenewRequired.text →
    h.call fromBytes [pack ptr,pack 10] (.probe,mem) = pure (name,.probe,mem)
  vector : ∀ mem p, p+16 ≤ 65536 → WasmKeyMemory.slice mem p 2 = [name,a] →
    h.call WasmKeyMemory.fromMemory [pack p,pack 2] (.probe,mem) = pure (vec,.probe,mem)
  write : ∀ mem, h.call SetterFrames.write [vec,b,1] (.probe,mem) =
    (do save; pure (2,.probe,mem))

theorem store_eq {h : Host m} {a b name vec ptr : Nat} {s : m Unit}
    {d : CheckedRole.Helper} {mem : Memory} (c : Laws h a b name vec ptr s)
    (ready : CheckedCount.KeyReady 10 RenewRequired.text d ptr mem) :
    play (dispatch pair h d) (store ptr a b) (.probe,mem) = (do s; pure 2) := by
  obtain ⟨_,_,eq⟩ := CheckedCount.buildPair (h := h) ready .probe
    (fun k => .request write [k,b,1] fun _ => .result 2) c.keyBound c.argBound
    (c.symbol _) c.vector
  rw [store,eq]
  simp only [play,CheckedCount.hostCall h d write (by decide),c.write,bind_assoc,pure_bind]

theorem suffix_eq {h : Host m} {a b name vec : Nat} {s : m Unit} (getter : m Nat)
    (c : Laws h a b name vec i.base.ptr s)
    (ready : CheckedCount.KeyReady 10 RenewRequired.text i.base.helper i.base.ptr
      (CountImage.initial i.base))
    (aux : ∀ j body, i.extra = some (j,body) → frame i body 12 [a,b] = store i.base.ptr a b) :
    play (calls i h getter) (suffix i a b) (.probe,CountImage.initial i.base) = (do s; pure 2) := by
  cases e : i.extra with
  | none =>
    simp only [suffix,e]
    exact store_eq c ready
  | some v =>
    obtain ⟨j,body⟩ := v
    simp only [suffix,e,play,calls,show nested ≠ admin by decide,↓reduceIte,aux j body e,
      store_eq c ready,bind_assoc,pure_bind]
end ControllerWrite
