import SingletonSeeds
import GrantAgreement
namespace ManagerSeeds
open WasmDecode WasmExecution WasmStorage SingletonSeeds
open WasmExpr (pack)
open CheckedView (vector push)
open CheckedRole (localArgs)
open MemberFrames (fail errorWord)
open CheckedAdmin (key)
open EmptySeeds (lengthFn itemFn store)
open ManagerUpgrade (role)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512

structure Entry where
  init : RoleSeeds.Entry
  index : Nat
  account : Nat × CheckedRemoval.Function
  seed : Nat × CheckedRemoval.Function
  error : Nat
  companion : Option (Nat × CheckedRemoval.Function)
  deriving DecidableEq
abbrev Extra := Option (Bool × Nat)
def order (e : Entry) : Extra :=
  e.companion.map fun (n,name,_,_) => (name == "$binder___constructor",n)
def reviewed (idx j k : Nat) (extra : Extra := none) : Entry :=
  let a := ("value","account","Address",0)
  let rs := ("value","roles","Vec<Symbol>",0)
  let main : CheckedRemoval.Function :=
    ("__constructor",[("admin","Address"),("manager","Address")],
     [("stmt","do","",1),("call","@$roles___constructor","void",4),("value","admin","Address",0),
      ("builtin","@vec","Vec<Address>",1),("value","manager","Address",0),
      ("builtin","@vec","Vec<Symbol>",1),("value","'manager'","Symbol",0),
      ("builtin","@empty_vec","Vec<Address>",0)])
  let aux : Option (Nat × CheckedRemoval.Function) := extra.map fun (pre,n) =>
    (n,if pre then "$binder___constructor" else "$countries___constructor",[],[])
  let body := match extra with
    | none => main.2.2
    | some (true,_) => [("stmt","do","",1),("call","@$binder___constructor","void",0)] ++ main.2.2
    | some (false,_) => main.2.2 ++ [("stmt","do","",1),("call","@$countries___constructor","void",0)]
  ⟨{RoleSeeds.reviewed with main := (main.1,main.2.1,body)},idx,
    (j,"$roles_seed_account",[("roles","Vec<Symbol>"),("account","Address"),("i","u32")],
      [("stmt","discard","",1),("builtin","@fold","Address",3),rs,a,
       ("call","$roles_seed_role","Address",0),("stmt","return","",1),rs]),
    (k,"$roles_seed_role",[("account","Address"),("role","Symbol"),("i","u32")],
      [("stmt","do","",1),("call","@$roles_grant","void",3),a,("value","role","Symbol",0),
       ("require","AdminNotSet","Address",1),("read","$roles_chief","Option<Address>",0),
       ("stmt","return","",1),a]),2001,aux⟩

def marker : Import := ([],[27],0)

structure Image where
  shared : GrantImage.Image
  slots : List Import
  main : Body
  init : Body
  inner : Body
  seed : Body
  index : Nat
  first : Nat
  second : Nat
  skip : Nat
  get : Nat
  extra : Extra
  companion : Body
def decode (idx j k : Nat) (bs md : Bytes) (extra : Extra := none) (arity : Nat := 2) : Option Image := do
  let dir ← ExportSlice.directory md bs
  let shared ← GrantImage.decode bs md
  let n := dir.imports.length
  let lookup := fun (t arity : Nat) => do
    let leaf ← dir.lookup t
    guard (leaf.arity == arity)
    pure leaf.code
  let main ← lookup (← dir.exports.lookup "__constructor".toUTF8.toList) arity
  let init ← lookup (n+idx) 4
  let inner ← lookup (n+j) 3
  let seed ← lookup (n+k) 3
  let skip ← RemovalImage.atCall init 89
  let slots := ((shared.shared.slots.set (n+idx) RoleSeeds.marker).set (n+j) accountStep).set (n+k) roleStep
  let extra := extra.map fun (pre,t) => (pre,n+t)
  let (slots,aux) ← match extra with
    | none => pure (slots,(0,[]))
    | some (_,t) => do pure (slots.set t marker,← lookup t 0)
  return ⟨shared,slots,main,init,inner,seed,n+idx,n+j,n+k,skip,dir.imports.idxOf itemFn,extra,aux⟩

def coreOps (p : RemovalEffects.Links) (j : Nat) (tail : Ops) : Ops :=
  [(32,0),(16,p.newVec),(32,1),(16,p.append),(16,p.newVec),(66,role),
   (16,p.append),(16,p.newVec),(16,j),(26,0)] ++ tail
def mainOps (p : RemovalEffects.Links) (j : Nat) (extra : Extra) :=
  RemovalCallers.addr 0 ++ (RemovalCallers.addr 1 ++ match extra with
    | none => coreOps p j [(66,2)]
    | some (true,t) => (16,t)::(26,0)::coreOps p j [(66,2)]
    | some (false,t) => coreOps p j [(16,t),(26,0),(66,2)])
def linked (i : Image) := match i.extra with
  | none => true
  | some (_,t) => i.slots[t]? == some marker && i.companion == (0,[(66,2),(11,0)])
def saveOps (p : RemovalEffects.Links) : Ops :=
  [(16,p.newVec),(66,key),(16,p.append),(32,0),(66,2),(16,p.put),(26,0)]
def initOps (p : RemovalEffects.Links) (tail : Ops) : Ops :=
  [(16,p.newVec),(66,key),(16,p.append),(34,4),(66,2),(16,p.has),(80,0),(69,0),
   (4,64),(66,errorWord 2006),(16,p.abort),(0,0),(11,0)] ++ (saveOps p ++ tail)
def seedOps (p : RemovalEffects.Links) (j : Nat) : Ops :=
  [(32,0),(32,1),(16,p.newVec),(66,key),(16,p.append),(34,3),(66,2),(16,p.has),
   (167,0),(4,126),(32,3),(66,2),(16,p.get),(34,4),(66,255),(131,0),(66,77),
   (82,0),(4,64),(0,0),(11,0),(32,4),(5,0),(66,errorWord 2001),(16,p.abort),(0,0),
   (11,0),(16,j),(26,0),(32,0)]
def helpers (i : Image) :=
  let p := i.shared.shared.p
  let q := i.shared.q
  GrantImage.accepts i.shared && RemovalImage.linked i.slots p i.shared.shared.q &&
  i.slots[i.index]? == some RoleSeeds.marker && i.slots[i.first]? == some accountStep &&
  i.slots[i.second]? == some roleStep && i.slots[q.entry]? == some GrantFrames.grant &&
  i.slots[q.len]? == some lengthFn && i.slots[i.get]? == some itemFn &&
  i.init == (11,initOps p (accounts q.len i.get i.first i.skip) ++ [(11,0)]) &&
  i.inner == (6,roles q.len i.get i.second ++ [(11,0)]) &&
  i.seed == (2,seedOps p q.entry ++ [(11,0)])
def accepts (i : Image) := helpers i && linked i &&
  i.main == (0,mainOps i.shared.shared.p i.index i.extra ++ [(11,0)])

def straight (i : Image) (b : Body) (args : List Nat) (fuel : Nat := 33) : Trace := Id.run do
  let (11,0)::rev := b.2.reverse | return .invalid
  return run i.slots fuel rev.reverse [] (localArgs args)
def loops (i : Image) (b : Body) (fuel : Nat) (args : List Nat) : Trace := Id.run do
  let (11,0)::rev := b.2.reverse | return .invalid
  return frames (module i.slots) fuel [] rev.reverse [] (localArgs args)
def resolve (aux : Trace) : Trace → Trace
  | .request fn args k =>
    if fn = marker then aux.continueWith k
    else .request fn args fun w => resolve aux (k w)
  | t => t
def invokeMain (i : Image) (a m : Nat) :=
  resolve (straight i i.companion []) (straight i i.main [a,m]
    (if i.extra.any Prod.fst then 35 else 33))
def caller (a m : Nat) (endTrace : Trace := .result 2) := Trace.request vector [] fun e => .request push [e,m] fun xs =>
  .request vector [] fun v => .request push [v,role] fun rs => .request vector [] fun z =>
    .request RoleSeeds.marker [a,xs,rs,z] fun _ => endTrace
def seedTrace (m r : Nat) := AcceptFrames.chief fun k => .request hasKey [k,2] fun b =>
  if b%2^32 = 0 then TransferBranches.abort 2001 else .request fetch [k,2] fun w =>
    if w &&& 255 = 77 then .request GrantFrames.grant [m,r,w] fun _ => .result m else .trap

variable {is : List Import} {p : RemovalEffects.Links} {j : Nat}
theorem core_run (h : RemovalEffects.Linked is p) (link : is[j]? = some RoleSeeds.marker)
    (l : Locals) (tail : Ops) :
    run is 21 (coreOps p j tail) [] l = caller (l 0) (l 1) (run is 11 tail [] l) := by
  simp only [coreOps,List.cons_append,List.nil_append]
  rw [RankFrames.load is 20,caller]
  refine Eq.trans (SetterFrames.keep h.base.base.1 19 _ [] [l 0] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext e
  rw [RankFrames.load is 18]
  refine Eq.trans (SetterFrames.keep h.base.base.2.1 17 _ [l 1,e] [l 0] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext xs
  refine Eq.trans (SetterFrames.keep h.base.base.1 16 _ [] [xs,l 0] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext v
  rw [CheckedView.const_run is 15]
  refine Eq.trans (SetterFrames.keep h.base.base.2.1 14 _ [role,v] [xs,l 0] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext rs
  refine Eq.trans (SetterFrames.keep h.base.base.1 13 _ [] [rs,xs,l 0] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext z
  rw [CheckedView.call link 12 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  exact (show ∀ f, run is (f+1) ((26,0)::tail) [w] l = run is f tail [] l from fun _ => rfl) 11
theorem probeArgs (is : List Import) (f k : Nat) (tail : Ops) (l : Locals) :
    run is (f+2) ((34,3)::(66,2)::tail) [k,l 1,l 0] l =
      run is f tail [2,k,l 1,l 0] (update l 3 k) := rfl
def testOps : Ops := [(34,4),(66,255),(131,0),(66,77),(82,0),(4,64),(0,0),(11,0),(32,4)]
def choice (p : RemovalEffects.Links) (rest : Ops) : Ops :=
  [(167,0),(4,126),(32,3),(66,2),(16,p.get)] ++ testOps ++
    [(5,0),(66,errorWord 2001),(16,p.abort),(0,0),(11,0)] ++ rest
theorem choose_run (is : List Import) (p : RemovalEffects.Links) (f b : Nat) (rest : Ops)
    (s : List Nat) (t : Locals) :
    run is (f+4) (choice p rest) (b::s) t =
    if b%2^32 = 0 then run is (f+1) ((16,p.abort)::(0,0)::rest) (errorWord 2001::s) t
    else run is f ((16,p.get)::(testOps ++ rest)) (2::t 3::s) t := rfl
theorem test_run (is : List Import) (f w : Nat) (rest : Ops) (s : List Nat) (t : Locals) :
    run is (f+7) (testOps ++ rest) (w::s) t =
    if w &&& 255 = 77 then run is f rest (w::s) (update t 4 w) else .trap := by
  refine Eq.trans (b := if (if w &&& 255 = 77 then 0 else 1 : Nat) = 0 then
    run is f rest (w::s) (update t 4 w) else .trap) ?_ ?_
  · rfl
  by_cases tag : w &&& 255 = 77 <;> simp [tag]
theorem seed_run (h : RemovalEffects.Linked is p) (link : is[j]? = some GrantFrames.grant)
    (l : Locals) : run is 33 (seedOps p j) [] l = seedTrace (l 0) (l 1) := by
  let rest : Ops := [(16,j),(26,0),(32,0)]
  let choose := choice p rest
  change run is 33 ((32,0)::(32,1)::(16,p.newVec)::(66,key)::(16,p.append)::(34,3)::
    (66,2)::(16,p.has)::choose) [] l = _
  rw [RankFrames.load is 32,RankFrames.load is 31,seedTrace,AcceptFrames.chief]
  refine Eq.trans (SetterFrames.keep h.base.base.1 30 _ [] [l 1,l 0] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext e
  rw [CheckedView.const_run is 29]
  refine Eq.trans (SetterFrames.keep h.base.base.2.1 28 _ [key,e] [l 1,l 0] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext k
  let t := update l 3 k
  rw [probeArgs is 26]
  refine Eq.trans (SetterFrames.keep h.base.base.2.2.1 25 choose [2,k] [l 1,l 0] t rfl) ?_
  apply congrArg (Trace.request _ _)
  funext b
  rw [choose_run is p 21,show t 3 = k from rfl]
  split
  · refine Eq.trans (SetterFrames.keep h.base.abort 21 ((0,0)::rest)
      [errorWord 2001] [l 1,l 0] t rfl) ?_
    rfl
  refine Eq.trans (SetterFrames.keep h.base.base.2.2.2 20 (testOps ++ rest) [2,k] [l 1,l 0] t rfl) ?_
  apply congrArg (Trace.request _ _)
  funext w
  rw [test_run is 13]
  rw [show rest = [(16,j),(26,0),(32,0)] from rfl,CheckedView.call link 12 _ _ _ rfl]
  rfl

theorem constant (m : Module) (f w : Nat) (xs : Ops) (s : List Nat) (l : Locals) :
    frames m (f+1) [] ((66,w)::xs) s l = frames m f [] xs (w::s) l := rfl
theorem storeArgs (m : Module) (f k : Nat) (xs : Ops) (l : Locals) :
    frames m (f+2) [] ((32,0)::(66,2)::xs) [k] l = frames m f [] xs [2,l 0,k] l := rfl
theorem testArgs (m : Module) (f k : Nat) (xs : Ops) (l : Locals) :
    frames m (f+2) [] ((34,4)::(66,2)::xs) [k] l = frames m f [] xs [2,k] (update l 4 k) := rfl
theorem drop (m : Module) (f w : Nat) (xs : Ops) (l : Locals) :
    frames m (f+1) [] ((26,0)::xs) [w] l = frames m f [] xs [] l := rfl
theorem present (m : Module) (f b j : Nat) (xs : Ops) (l : Locals) :
    frames m (f+4) [] ([(80,0),(69,0),(4,64),(66,errorWord 2006),(16,j),(0,0),(11,0)] ++ xs) [b] l =
    if b = 0 then frames m (f+1) [] xs [] l else frames m f [] ((16,j)::(0,0)::xs) [errorWord 2006] l := by
  refine Eq.trans (b := if (if (if b = 0 then 1 else 0 : Nat) = 0 then 1 else 0 : Nat) = 0 then
    frames m (f+1) [] xs [] l else frames m f [] ((16,j)::(0,0)::xs) [errorWord 2006] l) ?_ ?_
  · rfl
  by_cases eq : b = 0 <;> simp [eq]
theorem save_run (h : RemovalEffects.Linked is p) (l : Locals) (tail : Ops) :
    frames (module is) 68 [] (saveOps p ++ tail) [] l =
      store (l 0) (frames (module is) 61 [] tail [] l) := by
  simp only [saveOps,List.cons_append,List.nil_append,store,AcceptFrames.chief]
  refine Eq.trans (call h.base.base.1 67 [] _ [] [] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext e
  rw [constant _ 66]
  refine Eq.trans (call h.base.base.2.1 65 [] _ [key,e] [] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext k
  rw [storeArgs _ 63]
  refine Eq.trans (call h.put 62 [] ((26,0)::tail) [2,l 0,k] [] l rfl) ?_
  exact congrArg (Trace.request _ _) (funext fun w => drop _ 61 w tail l)

theorem init_run (h : RemovalEffects.Linked is p) (l : Locals) (tail : Ops) :
    frames (module is) 77 [] (initOps p tail) [] l =
      AcceptFrames.chief fun k => .request hasKey [k,2] fun b =>
        if b = 0 then store (l 0) (frames (module is) 61 [] tail [] (update l 4 k))
        else TransferBranches.abort 2006 := by
  let save := saveOps p ++ tail
  let test := [(80,0),(69,0),(4,64),(66,errorWord 2006),(16,p.abort),(0,0),(11,0)] ++ save
  change frames (module is) 77 [] ((16,p.newVec)::(66,key)::(16,p.append)::(34,4)::(66,2)::
    (16,p.has)::test) [] l = _
  rw [AcceptFrames.chief]
  refine Eq.trans (call h.base.base.1 76 [] _ [] [] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext e
  rw [constant _ 75]
  refine Eq.trans (call h.base.base.2.1 74 [] _ [key,e] [] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext k
  let t := update l 4 k
  rw [testArgs _ 72]
  refine Eq.trans (call h.base.base.2.2.1 71 [] test [2,k] [] t rfl) ?_
  apply congrArg (Trace.request _ _)
  funext b
  refine Eq.trans (present (module is) 67 b p.abort save t) ?_
  split
  · exact save_run h t tail
  · refine Eq.trans (call h.base.abort 66 [] ((0,0)::save) [errorWord 2006] [] t rfl) ?_
    rfl
theorem main_run (i : Image) (h : RemovalEffects.Linked i.slots p)
    (link : i.slots[i.index]? = some RoleSeeds.marker) (aux : linked i = true)
    (main : i.main = (0,mainOps p i.index i.extra ++ [(11,0)]))
    (a m : Nat) (ha : a &&& 255 = 77) (hm : m &&& 255 = 77) :
    invokeMain i a m = caller a m := by
  let l := localArgs [a,m]
  have ta : l 0 &&& 255 = 77 := ha
  have tm : l 1 &&& 255 = 77 := hm
  unfold invokeMain
  cases ex : i.extra with
  | none =>
    simp only [ex,mainOps,Option.any_none,Bool.false_eq_true,↓reduceIte] at main ⊢
    simp [straight,main]
    rw [RemovalCallers.addr_run _ 26 0 l _ ta,RemovalCallers.addr_run _ 20 1 l _ tm,
      core_run h link]
    rfl
  | some pair =>
    obtain ⟨pre,t⟩ := pair
    simp only [linked,ex,Bool.and_eq_true,beq_iff_eq] at aux
    cases pre with
    | false =>
      simp [straight,main,ex,aux.2]
      rw [mainOps,RemovalCallers.addr_run _ 26 0 l _ ta,RemovalCallers.addr_run _ 20 1 l _ tm,
        core_run h link,CheckedView.call aux.1 10 _ _ _ rfl]
      rfl
    | true =>
      simp [straight,main,ex,aux.2]
      rw [mainOps,RemovalCallers.addr_run _ 28 0 l _ ta,RemovalCallers.addr_run _ 22 1 l _ tm]
      refine Eq.trans (congrArg (resolve _) (CheckedView.call aux.1 22
        ((26,0)::coreOps p i.index [(66,2)]) [] l rfl)) ?_
      change run i.slots 21 (coreOps p i.index [(66,2)]) [] l = _
      rw [core_run h link]
      rfl

structure Inner (i : Image) : Prop where
  links : RemovalEffects.Linked i.slots i.shared.shared.p
  index : i.slots[i.index]? = some RoleSeeds.marker
  init : ∀ a xs rs z, loops i i.init 77 [a,xs,rs,z] =
    AcceptFrames.chief fun k => .request hasKey [k,2] fun b =>
      if b = 0 then store a (frames (module i.slots) 61 []
        (accounts i.shared.q.len i.get i.first i.skip) [] (update (localArgs [a,xs,rs,z]) 4 k))
      else TransferBranches.abort 2006
  account : ∀ a xs rs z k, One (frames (module i.slots) 61 []
      (accounts i.shared.q.len i.get i.first i.skip) [] (update (localArgs [a,xs,rs,z]) 4 k))
    xs rs accountStep (fun w => w &&& 255 = 77)
      (fun _ tr => ∃ next, tr = .request lengthFn [z] next ∧ next (pack 0) = .result 2)
  inner : ∀ rs m, One (loops i i.inner 48 [rs,m,pack 0]) rs m roleStep IndexedFrames.symbol
    (fun _ tr => tr = .result rs)
  seed : ∀ m r, straight i i.seed [m,r,pack 0] = seedTrace m r
  grant : GrantImage.accepts i.shared = true
theorem helpers_sound {i : Image} (ok : helpers i = true) : Inner i := by
  simp only [helpers,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨grant,links⟩,index⟩,first⟩,second⟩,entry⟩,len⟩,get⟩,init⟩,inner⟩,seed⟩ := ok
  have h := (RemovalImage.links links).1
  refine ⟨h,index,?_,?_,?_,?_,grant⟩
  · intro a xs rs z
    simp [loops,init]
    exact init_run h (localArgs [a,xs,rs,z]) _
  · intro a xs rs z k
    exact account_loop len get first i.skip (update (localArgs [a,xs,rs,z]) 4 k)
  · intro rs m
    simp [loops,inner]
    exact role_loop len get second (localArgs [rs,m,pack 0])
  · intro m r
    simp [straight,seed]
    exact seed_run h entry (localArgs [m,r,pack 0])
structure Runs (i : Image) : Prop extends Inner i where
  main : ∀ a m, a &&& 255 = 77 → m &&& 255 = 77 →
    invokeMain i a m = caller a m
theorem sound {i : Image} (ok : accepts i = true) : Runs i := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨checked,aux⟩,main⟩ := ok
  have h := helpers_sound checked
  exact ⟨h,main_run i h.links h.index aux main⟩
end ManagerSeeds
