import RemovalGate
namespace ManagerUpgrade
open WasmDecode WasmExecution
open WasmExpr (pack shortSymbol)
open CheckedView (call const_run)
open RankFrames (load)
open SetterFrames (drop_run)
open RemovalImage (frame)
open RemovalEffects (rank)
open RemovalRuntime (Host Calls layer base host privateCall)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure Entry where
  main : CheckedRemoval.Function
  unauthorized : Nat
  deriving DecidableEq

def reviewed : Entry :=
  let a := ("value","operator","Address",0)
  ⟨("upgrade",[("new_wasm_hash","Bytes32"),("operator","Address")],
    [("stmt","check","UnauthorizedRole",1),("builtin","@is_some","bool",1),
     ("call","@has_role","Option<u32>",2),a,("value","'manager'","Symbol",0),
     ("stmt","auth","",1),a,("stmt","do","",1),("builtin","@host::upgrade","void",1),
     ("value","new_wasm_hash","Bytes32",0)]),2000⟩

def len : Import := ([98],[56],1)
def install : Import := ([108],[54],1)
def role := shortSymbol "manager"
structure Image where
  shared : RemovalImage.Image
  main : Body
  size : Nat
  update : Nat

def decode (bs md : Bytes) : Option Image := do
  let s ← RemovalImage.decode bs md
  let leaf ← ExportSlice.read "upgrade".toUTF8.toList md bs
  guard (leaf.arity == 2)
  return ⟨s,leaf.code,leaf.imports.idxOf len,leaf.imports.idxOf install⟩

def change (i : Image) : Ops :=
  [(32,1),(16,i.shared.q.auth),(26,0),(32,0),(16,i.update),(26,0),(66,2)]
def check (i : Image) : Ops :=
  [(32,1),(66,role),(16,i.shared.p.rank),(66,2),(82,0)] ++
  RemovalFrames.guardOps i.shared.p 2000 (change i)
def ops (i : Image) : Ops :=
  [(32,0),(16,i.size),(66,pack 32),(82,0),(4,64),(0,0),(11,0)] ++
    (RemovalCallers.addr 1 ++ check i)
def accepts (i : Image) :=
  RemovalImage.accepts i.shared && i.shared.slots[i.size]? == some len &&
  i.shared.slots[i.update]? == some install && i.main == (0,ops i ++ [(11,0)])

def authorized (hash a : Nat) := Trace.request CheckedAdmin.auth [a] fun _ =>
  .request install [hash] fun _ => .result 2
def requests (hash a : Nat) := Trace.request len [hash] fun n =>
  if n = pack 32 then .request rank [a,role] fun w =>
    if w = 2 then TransferBranches.abort 2000 else authorized hash a
  else .trap

theorem size_run (is : List Import) (tail : Ops) (n : Nat) (l : Locals) :
    run is 31 ([(66,pack 32),(82,0),(4,64),(0,0),(11,0)] ++ tail) [n] l =
      if n = pack 32 then run is 28 tail [] l else .trap := by
  refine Eq.trans (b := if (if n = pack 32 then 0 else 1 : Nat) = 0 then
    run is 28 tail [] l else .trap) ?_ ?_
  · rfl
  by_cases eq : n = pack 32 <;> simp [eq]

theorem present (is : List Import) (f w : Nat) (tail : Ops) (l : Locals) :
    run is (f+2) ((66,2)::(82,0)::tail) [w] l =
      run is f tail [if w = 2 then 0 else 1] l := rfl

theorem runs {i : Image} (ok : accepts i = true) (hash a : Nat) (ha : a &&& 255 = 77) :
    frame i.shared i.main 33 [hash,a] = requests hash a := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨shared,size⟩,update⟩,main⟩ := ok
  simp only [RemovalImage.accepts,Bool.and_eq_true] at shared
  obtain ⟨p,q⟩ := RemovalImage.links shared.1.1.1.1.1.1.1.1.1.1
  let l := CheckedRole.localArgs [hash,a]
  let is := i.shared.slots
  rw [RemovalImage.frame_run _ _ _ _ _ _ main]
  change run is 33 ((32,0)::(16,i.size)::([(66,pack 32),(82,0),(4,64),(0,0),(11,0)] ++
    (RemovalCallers.addr 1 ++ check i))) [] l = _
  rw [load is 32,call size 31 _ _ _ rfl,requests]
  apply congrArg (Trace.request _ _)
  funext n
  rw [size_run,RemovalCallers.addr_run is 21 1 l _ ha]
  split
  · simp only [check,List.cons_append,List.nil_append]
    rw [load is 21,const_run is 20,call p.rank 19 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext w
    rw [present is 17,RemovalFrames.guard_run p 12,change,load is 14,call q.auth 13 _ _ _ rfl]
    by_cases eq : w = 2
    · simp [eq]
    simp only [eq,↓reduceIte,show ¬(1:Nat) = 0 by decide,authorized]
    apply congrArg (Trace.request _ _)
    funext _
    rw [drop_run is 12,load is 11,call update 10 _ _ _ rfl]
    rfl
  · rfl

theorem ends (hash a : Nat) : RankFrames.Ends (requests hash a) := by
  unfold requests
  apply Terminates.request
  intro n _
  split
  · apply Terminates.request
    intro w _
    split
    · exact .request fun _ _ => .trap
    · exact .request fun _ _ => .request fun _ _ => .result
  · exact .trap

structure Source (m : Type → Type) where
  rank : m (Option WasmExpr.U)
  deny : m Unit
  auth : m Unit
  install : m Unit

variable {m : Type → Type} [Monad m] [LawfulMonad m]
def eval (s : Source m) : m Unit := do
  if !(← s.rank).isSome then s.deny
  else
    s.auth
    s.install

structure Laws (h : Host m) (s : Source m) (hash a : Nat) : Prop where
  size : h.call len [hash] .ready = pure (pack 32,.ready)
  fail : h.call MemberFrames.fail [MemberFrames.errorWord 2000] .ready =
    (do s.deny; pure (2,.ready))
  auth : h.call CheckedAdmin.auth [a] .ready = (do s.auth; pure (2,.ready))
  install : h.call ManagerUpgrade.install [hash] .ready = (do s.install; pure (2,.ready))

def execute (i : Image) (h : Host m) (g : Calls m) (hash a : Nat) :=
  play (layer h (base i.shared h g)) (frame i.shared i.main 33 [hash,a]) .ready

theorem agreement {i : Image} (ok : accepts i = true) (h : Host m) (g : Calls m)
    (s : Source m) (hash a : Nat) (ha : a &&& 255 = 77) (c : Laws h s hash a)
    (nested : g.rank a role = (do return CheckedRank.encode (← s.rank)))
    (stop : ∀ k t : Unit → m Nat, (s.deny >>= k) = (s.deny >>= t)) :
    execute i h g hash a = (do eval s; pure 2) := by
  let f := base i.shared h g
  change play (layer h f) (frame i.shared i.main 33 [hash,a]) .ready = _
  rw [runs ok hash a ha,requests,play,host h f len (by decide),c.size,pure_bind]
  simp only [↓reduceIte]
  rw [privateCall _ _ _ rfl,show f rank [a,role] = g.rank a role from rfl,nested]
  simp only [eval,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext v
  cases v with
  | none =>
    simp only [show CheckedRank.encode none = 2 from rfl,Option.isSome_none,Bool.not_false,
      ↓reduceIte,TransferBranches.abort,play,host h f MemberFrames.fail (by decide),
      c.fail,bind_assoc,pure_bind]
    exact stop _ _
  | some n =>
    simp only [show CheckedRank.encode (some n) ≠ 2 from CheckedRank.present_not_void n,
      Option.isSome_some,Bool.not_true,Bool.false_eq_true,↓reduceIte,authorized,play,
      host h f CheckedAdmin.auth (by decide),host h f install (by decide),
      c.auth,c.install,bind_assoc,pure_bind]
end ManagerUpgrade
