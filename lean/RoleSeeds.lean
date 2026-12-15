import EmptySeeds
namespace RoleSeeds
open WasmDecode WasmExecution WasmStorage EmptySeeds
open CheckedView (vector push)
open CheckedRole (localArgs)
open WasmExpr (pack)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Entry where
  main : CheckedRemoval.Function
  helper : CheckedRemoval.Function
  cls : Nat
  key : String
  ty : String
  error : Nat
  deriving DecidableEq

def reviewed : Entry :=
  let a := ("value","admin","Address",0)
  let empty := ("builtin","@empty_vec","Vec<Address>",0)
  let discard := ("stmt","discard","",1)
  ⟨("__constructor",[("admin","Address")],
    [("stmt","do","",1),("call","@$roles___constructor","void",4),a,
     empty,("builtin","@empty_vec","Vec<Symbol>",0),empty]),
   ("$roles___constructor",[("admin","Address"),("initial","Vec<Address>"),
     ("roles","Vec<Symbol>"),("executors","Vec<Address>")],
    [("stmt","check","AdminAlreadySet",1),("logic","!","bool",1),
     ("builtin","@present","bool",1),("read","$roles_chief","Option<Address>",0),
     ("stmt","write","$roles_chief",1),a,discard,("builtin","@fold","Vec<Symbol>",3),
     ("value","initial","Vec<Address>",0),("value","roles","Vec<Symbol>",0),
     ("call","$roles_seed_account","Vec<Symbol>",0),discard,("builtin","@fold","Symbol",3),
     ("value","executors","Vec<Address>",0),("value","'executor'","Symbol",0),
     ("call","$roles_seed","Symbol",0)]),2,"#Admin","Address",2006⟩

structure Image where
  rest : List Import
  main : Body
  helper : Body
  index : Nat
  first : Nat
  second : Nat

def decode (bs md : Bytes) : Option Image := do
  let dir ← ExportSlice.directory md bs
  let main ← dir.lookup (← dir.exports.lookup "__constructor".toUTF8.toList)
  let index ← RemovalImage.atCall main.code 12
  let aux ← dir.lookup index
  let j ← RemovalImage.atCall aux.code 49
  let k ← RemovalImage.atCall aux.code 89
  let rest := dir.imports.drop imports.length
  guard (dir.imports == imports ++ rest && main.arity == 1 && aux.arity == 4)
  return ⟨rest,main.code,aux.code,index,j,k⟩

def caller (idx : Nat) := RemovalCallers.addr 0 ++
  [(32,0),(16,0),(16,0),(16,0),(16,idx),(26,0),(66,2)]
def accepts (i : Image) :=
  i.main == (0,caller i.index ++ [(11,0)]) &&
  i.helper == (11,init i.first i.second ++ [(11,0)]) &&
  i.index == (imports ++ i.rest).length + 4

def marker : Import := ([],[1],4)
def slots (i : Image) := imports ++ i.rest ++ List.replicate 4 (([],[],0) : Import) ++ [marker]
def trace (i : Image) (a : Nat) : Trace := Id.run do
  let (11,0)::rev := i.main.2.reverse | return .invalid
  return run (slots i) 14 rev.reverse [] (localArgs [a])
def helper (i : Image) (args : List Nat) : Trace := Id.run do
  let (11,0)::rev := i.helper.2.reverse | return .invalid
  return frames (module i.rest) 53 [] rev.reverse [] (localArgs args)
def requests (a : Nat) := Trace.request vector [] fun x => .request vector [] fun y =>
  .request vector [] fun z => .request marker [a,x,y,z] fun _ => .result 2

theorem sound {i : Image} (ok : accepts i = true) (a : Nat) (ha : a &&& 255 = 77) :
    trace i a = requests a ∧ ∀ args, helper i args =
      frames (module i.rest) 53 [] (init i.first i.second) [] (localArgs args) := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨main,aux⟩,idx⟩ := ok
  have vec : (slots i)[0]? = some CheckedView.vector := rfl
  have link : (slots i)[i.index]? = some marker := by
    rw [idx,slots,List.getElem?_append_right (by simp [Nat.add_assoc])]
    simp [Nat.add_assoc]
  constructor
  · have start : trace i a = run (slots i) 14 (caller i.index) [] (localArgs [a]) := by
      simp [trace,main]
    let l := localArgs [a]
    rw [start,caller,RemovalCallers.addr_run (slots i) 7 0 l _ ha,RankFrames.load (slots i) 7,
      requests]
    refine Eq.trans (SetterFrames.keep vec 6 _ [] [a] l rfl) ?_
    apply congrArg (Trace.request _ _)
    funext x
    refine Eq.trans (SetterFrames.keep vec 5 _ [] [x,a] l rfl) ?_
    apply congrArg (Trace.request _ _)
    funext y
    refine Eq.trans (SetterFrames.keep vec 4 _ [] [y,x,a] l rfl) ?_
    apply congrArg (Trace.request _ _)
    funext z
    exact CheckedView.call link 3 [(26,0),(66,2)] [z,y,x,a] l rfl
  · intro args
    simp [helper,aux]

theorem ends {i : Image} (ok : accepts i = true) (a : Nat) (ha : a &&& 255 = 77) :
    RankFrames.Ends (trace i a) ∧ ∀ x y z, Valid (helper i [a,x,y,z]) := by
  obtain ⟨main,aux⟩ := sound ok a ha
  rw [main]
  constructor
  · exact .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ => .result
  intro x y z
  rw [aux,prefix_run,AcceptFrames.chief]
  apply Terminates.request
  intro v _
  apply Terminates.request
  intro k _
  apply Terminates.request
  intro b _
  split
  · unfold store AcceptFrames.chief
    apply Terminates.request
    intro _ _
    apply Terminates.request
    intro _ _
    apply Terminates.request
    intro _ _
    obtain ⟨r,rEq,d,dEq,lastEq⟩ := empty i.rest i.first i.second
      (update (localArgs [a,x,y,z]) 4 k)
    rw [rEq]
    apply Terminates.request
    intro n hn
    rw [hn rfl,dEq]
    apply Terminates.request
    intro j hj
    rw [hj rfl,lastEq]
    exact .result
  · exact .request fun _ _ => .trap

open RemovalRuntime (Host layer host)
variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure Source (m : Type → Type) where
  present : m Bool
  reject : m Unit
  save : m Unit
def eval (s : Source m) : m Unit := do
  if ← s.present then s.reject else s.save

structure Laws (h : Host m) (s : Source m) (a empty key : Nat) : Prop where
  blank : h.call CheckedView.vector [] .ready = pure (empty,.ready)
  length : h.call lengthFn [empty] .ready = pure (pack 0,.ready)
  push : h.call CheckedView.push [empty,CheckedAdmin.key] .ready = pure (key,.ready)
  probe : h.call hasKey [key,2] .ready = (do return ((← s.present).toNat,.ready))
  write : h.call SetterFrames.write [key,a,2] .ready = (do s.save; pure (2,.ready))
  fail : h.call MemberFrames.fail [MemberFrames.errorWord 2006] .ready =
    (do s.reject; pure (2,.ready))

def dispatch (i : Image) (h : Host m) : RemovalRuntime.Local m :=
  fun fn xs => if fn = marker then play h (helper i xs) .ready else h.invalid
def execute (i : Image) (h : Host m) (a : Nat) := play (layer h (dispatch i h)) (trace i a) .ready

variable {h : Host m} {s : Source m} {i : Image} {a e k : Nat}
theorem agreement (ok : accepts i = true) (ha : a &&& 255 = 77) (c : Laws h s a e k)
    (stop : ∀ f g : Unit → m Nat, (s.reject >>= f) = (s.reject >>= g)) :
    execute i h a = (do eval s; pure 2) := by
  obtain ⟨main,aux⟩ := sound ok a ha
  let l := localArgs [a,e,e,e]
  have inner : dispatch i h marker [a,e,e,e] = (do eval s; pure 2) := by
    obtain ⟨r,rEq,d,dEq,lastEq⟩ := empty i.rest i.first i.second (update l 4 k)
    have first : update l 4 k 1 = e := rfl
    have second : update l 4 k 3 = e := rfl
    rw [first] at rEq
    rw [second] at dEq
    simp only [dispatch,↓reduceIte,aux,prefix_run,AcceptFrames.chief,play,c.blank,c.push,
      c.probe,pure_bind,bind_assoc,eval]
    apply congrArg (Bind.bind _)
    funext b
    cases b with
    | true =>
      simp only [Bool.toNat_true,show ¬(1:Nat) = 0 by decide,↓reduceIte,
        TransferBranches.abort,play,c.fail,bind_assoc,pure_bind]
      exact stop _ _
    | false =>
      change play h (store a (frames (module i.rest) 37 [] (folds i.first i.second)
        [] (update l 4 k))) .ready = _
      simp only [store,AcceptFrames.chief,play,c.blank,c.push,c.write,bind_assoc,
        pure_bind,rEq,c.length,dEq,lastEq,Bool.false_eq_true,↓reduceIte]
  simp only [execute,main,requests,play,host h (dispatch i h) CheckedView.vector (by decide),
    c.blank,pure_bind]
  simp [layer,marker,dispatch] at inner ⊢
  rw [inner]
  simp
end RoleSeeds
