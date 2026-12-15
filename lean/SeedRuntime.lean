import ManagerSeeds
namespace ManagerSeeds
open WasmExecution WasmStorage SingletonSeeds
open WasmExpr (pack)
open CheckedView (vector push)
open EmptySeeds (lengthFn itemFn)
open ManagerUpgrade (role)
open RemovalRuntime (Host Local layer host privateCall)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Source (m : Type → Type) extends RoleSeeds.Source m where
  read : m (Option String)
  missing : m Unit
  grant : String → m Unit
variable {m : Type → Type} [Monad m] [LawfulMonad m]
def seed (s : Source m) : m Unit := do
  let some who ← s.read | s.missing
  s.grant who
def eval (s : Source m) : m Unit := do
  if ← s.present then s.reject else
    s.save
    seed s

structure Words where
  admin : Nat
  manager : Nat
  empty : Nat
  key : Nat
  accounts : Nat
  roles : Nat
structure Laws (s : Source m) (h r : Host m) (o : Words) (addr : String → Nat) : Prop where
  base : RoleSeeds.Laws h s.toSource o.admin o.empty o.key
  admin : o.admin &&& 255 = 77
  manager : o.manager &&& 255 = 77
  accountVec : h.call push [o.empty,o.manager] .ready = pure (o.accounts,.ready)
  roleVec : h.call push [o.empty,role] .ready = pure (o.roles,.ready)
  accountLen : h.call lengthFn [o.accounts] .ready = pure (pack 1,.ready)
  roleLen : h.call lengthFn [o.roles] .ready = pure (pack 1,.ready)
  accountItem : h.call itemFn [o.accounts,pack 0] .ready = pure (o.manager,.ready)
  roleItem : h.call itemFn [o.roles,pack 0] .ready = pure (role,.ready)
  blank : r.call vector [] .ready = pure (o.empty,.ready)
  key : r.call push [o.empty,CheckedAdmin.key] .ready = pure (o.key,.ready)
  read : r.call hasKey [o.key,2] .ready =
    (do let v ← s.read; pure (v.isSome.toNat,(v.map RemovalRuntime.Cache.addr).getD .ready))
  fetch : ∀ a, r.call WasmStorage.fetch [o.key,2] (.addr a) = pure (addr a,.ready)
  tag : ∀ a, addr a &&& 255 = 77
  fail : r.call MemberFrames.fail [MemberFrames.errorWord 2001] .ready =
    (do s.missing; pure (2,.ready))

def doRole (i : Image) (r : Host m) (grant : Local m) : Local m :=
  fun fn xs => if fn = roleStep then play (layer r grant) (straight i i.seed xs) .ready else r.invalid
def doAccount (i : Image) (h r : Host m) (grant : Local m) : Local m :=
  fun fn xs => if fn = accountStep then
    play (layer h (doRole i r grant)) (loops i i.inner 48 xs) .ready else h.invalid
def doInit (i : Image) (h r : Host m) (grant : Local m) : Local m :=
  fun fn xs => if fn = RoleSeeds.marker then
    play (layer h (doAccount i h r grant)) (loops i i.init 77 xs) .ready else h.invalid
def execute (i : Image) (h r : Host m) (grant : Local m) (o : Words) :=
  play (layer h (doInit i h r grant)) (invokeMain i o.admin o.manager) .ready

variable {s : Source m} {h r : Host m} {i : Image} {o : Words} {addr : String → Nat}
  {grant : Local m}
def Grants (s : Source m) (grant : Local m) (o : Words) (addr : String → Nat) :=
  ∀ a, grant GrantFrames.grant [o.manager,role,addr a] = (do s.grant a; pure 2)
def Stops (s : Source m) := ∀ k t : Unit → m Nat,
  (s.missing >>= k) = (s.missing >>= t) ∧ (s.reject >>= k) = (s.reject >>= t)

theorem role_eq (ok : Inner i) (c : Laws s h r o addr) (g : Grants s grant o addr) (stop : Stops s) :
    doRole i r grant roleStep [o.manager,role,pack 0] = (do seed s; pure o.manager) := by
  simp only [doRole,↓reduceIte,ok.seed,seedTrace,AcceptFrames.chief,play,
    host r grant vector (by decide),host r grant push (by decide),host r grant hasKey (by decide),
    c.blank,c.key,c.read,pure_bind,bind_assoc,seed]
  apply congrArg (Bind.bind _)
  funext v
  cases v with
  | none =>
    simp only [Option.isSome_none,Bool.toNat_false,Nat.zero_mod,↓reduceIte,Option.map_none,
      Option.getD_none,TransferBranches.abort,play,host r grant MemberFrames.fail (by decide),
      c.fail,bind_assoc,pure_bind]
    exact (stop _ _).1
  | some a =>
    simp only [Option.isSome_some,Bool.toNat_true,show ¬(1:Nat)%2^32 = 0 by decide,
      ↓reduceIte,Option.map_some,Option.getD_some,play,host r grant fetch (by decide),
      c.fetch,pure_bind,c.tag]
    simp only [layer,show GrantFrames.grant.1 = [] by rfl,↓reduceIte,g a,bind_assoc,pure_bind]

theorem account_eq (ok : Inner i) (c : Laws s h r o addr) (g : Grants s grant o addr) (stop : Stops s) :
    doAccount i h r grant accountStep [o.roles,o.manager,pack 0] = (do seed s; pure o.roles) := by
  obtain ⟨_,len,_,item,step⟩ := ok.inner o.roles o.manager
  obtain ⟨_,next,done⟩ := step role (by unfold IndexedFrames.symbol; decide +kernel)
  let f := doRole i r grant
  change play (layer h f) (loops i i.inner 48 [o.roles,o.manager,pack 0]) .ready = _
  simp only [len,play,host h f lengthFn (by decide),c.roleLen,
    pure_bind,item,host h f itemFn (by decide),c.roleItem,next]
  have eq : (layer h f).call roleStep [o.manager,role,pack 0] .ready =
      (do seed s; pure (o.manager,.ready)) := by
    have e := role_eq ok c g stop
    simp [layer,f,show roleStep.1 = [] from rfl,e]
  simp only [eq,bind_assoc,pure_bind,done,play]

theorem init_eq (ok : Inner i) (c : Laws s h r o addr) (g : Grants s grant o addr) (stop : Stops s) :
    doInit i h r grant RoleSeeds.marker [o.admin,o.accounts,o.roles,o.empty] = (do eval s; pure 2) := by
  obtain ⟨_,len,_,item,step⟩ := ok.account o.admin o.accounts o.roles o.empty o.key
  obtain ⟨_,next,done⟩ := step o.manager c.manager
  obtain ⟨_,last,exit⟩ := done o.roles
  let f := doAccount i h r grant
  change play (layer h f) (loops i i.init 77 [o.admin,o.accounts,o.roles,o.empty]) .ready = _
  simp only [ok.init,AcceptFrames.chief,play,host h f vector (by decide),
    host h f push (by decide),host h f hasKey (by decide),c.base.blank,c.base.push,
    c.base.probe,pure_bind,bind_assoc,eval]
  apply congrArg (Bind.bind _)
  funext hit
  cases hit with
  | true =>
    simp only [Bool.toNat_true,show ¬(1:Nat) = 0 by decide,↓reduceIte,TransferBranches.abort,
      play,host h f MemberFrames.fail (by decide),c.base.fail,bind_assoc,pure_bind]
    exact (stop _ _).2
  | false =>
    have eq : (layer h f).call accountStep [o.roles,o.manager,pack 0] .ready =
        (do seed s; pure (o.roles,.ready)) := by
      have e := account_eq ok c g stop
      simp [layer,f,show accountStep.1 = [] from rfl,e]
    simp only [Bool.toNat_false,Bool.false_eq_true,↓reduceIte,EmptySeeds.store,AcceptFrames.chief,
      play,host h f vector (by decide),host h f push (by decide),host h f SetterFrames.write (by decide),
      host h f lengthFn (by decide),host h f itemFn (by decide),c.base.blank,c.base.push,
      c.base.write,bind_assoc,pure_bind,len,c.accountLen,item,c.accountItem,next,eq,last,c.base.length,exit]

theorem agreement (ok : Runs i) (c : Laws s h r o addr) (g : Grants s grant o addr) (stop : Stops s) :
    execute i h r grant o = (do eval s; pure 2) := by
  let f := doInit i h r grant
  have eq : (layer h f).call RoleSeeds.marker [o.admin,o.accounts,o.roles,o.empty] .ready =
      (do eval s; pure (2,.ready)) := by
    have e := init_eq ok.toInner c g stop
    simp [layer,f,show RoleSeeds.marker.1 = [] from rfl,e]
  change play (layer h f) (invokeMain i o.admin o.manager) .ready = _
  simp only [ok.main _ _ c.admin c.manager,caller,play,host h f vector (by decide),
    host h f push (by decide),c.base.blank,c.accountVec,c.roleVec,pure_bind,eq,bind_assoc]
def InnerFinished (i : Image) (o : Words) : Prop :=
  (∃ k, loops i i.init 77 [o.admin,o.accounts,o.roles,o.empty] =
    AcceptFrames.chief k ∧ ∀ key, ∃ next, k key = .request hasKey [key,2] next ∧
      (∀ b, b ≠ 0 → RankFrames.Ends (next b)) ∧
      ∃ tail, next 0 = EmptySeeds.store o.admin tail ∧
        One tail o.accounts o.roles accountStep (fun a => a &&& 255 = 77)
          (fun _ tr => ∃ done, tr = .request lengthFn [o.empty] done ∧ done (pack 0) = .result 2)) ∧
  One (loops i i.inner 48 [o.roles,o.manager,pack 0]) o.roles o.manager roleStep
    IndexedFrames.symbol (fun _ tr => tr = .result o.roles) ∧
  RankFrames.Ends (straight i i.seed [o.manager,role,pack 0])
theorem inner_ends (ok : Inner i) (o : Words) : InnerFinished i o := by
  unfold InnerFinished
  rw [ok.init,ok.seed]
  refine ⟨⟨_,rfl,?_⟩,ok.inner _ _,?_⟩
  · intro k
    refine ⟨_,rfl,?_,_,rfl,ok.account _ _ _ _ k⟩
    intro w ne
    rw [ite_eq_right ne]
    exact .request fun _ _ => .trap
  · refine .request fun _ _ => .request fun _ _ => .request fun _ _ => ?_
    split
    · exact .request fun _ _ => .trap
    refine .request fun _ _ => ?_
    split
    · exact .request fun _ _ => .result
    · exact .trap
def Finished (i : Image) (o : Words) : Prop :=
  RankFrames.Ends (invokeMain i o.admin o.manager) ∧ InnerFinished i o
theorem ends (ok : Runs i) (a : o.admin &&& 255 = 77) (b : o.manager &&& 255 = 77) :
    Finished i o := by
  refine ⟨?_,inner_ends ok.toInner o⟩
  rw [ok.main _ _ a b]
  exact .request fun _ _ => .request fun _ _ => .request fun _ _ =>
    .request fun _ _ => .request fun _ _ => .request fun _ _ => .result
end ManagerSeeds
