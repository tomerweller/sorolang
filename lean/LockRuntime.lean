import LockDetails
namespace LockDetails
open WasmExecution WasmStorage
open WasmExpr (pack)
open WasmKeyMemory (Memory)
open CheckedRole (ReadStage dispatch localArgs)
open RankFrames (triple)
open CountFrames (fromBytes)
open MemberFrames (newMap insert)
open IndexedFrames (ttl)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
structure Source (m : Type → Type) (α : Type) where
  present : m Bool
  renew : m Unit
  read : m (Option α)
  zero : α
def eval (s : Source m α) : m α := do
  if ← s.present then s.renew
  return (← s.read).getD s.zero
abbrev Host (m : Type → Type) (α : Type) := Runtime m (ReadStage α × Memory)
def machine (h : Host m α) (i : Image) : Host m α := { h with
  call := fun fn args st =>
    if fn = emptyFn ∧ args = [] then do return (← play h (empty i) st,st)
    else (dispatch triple h i.helper).call fn args st }
structure Objects (α : Type) where
  name : Nat
  key : Nat
  field : Nat
  blank : Nat
  partialMap : Nat
  vec : Nat
  encode : α → Nat
structure Laws (s : Source m α) (h : Host m α) (o : Objects α) (a b : Nat) : Prop where
  token : a &&& 255 = 77 ∧ a < 2^64
  wallet : b &&& 255 = 77 ∧ b < 2^64
  bound : o.name < 2^64
  tag : ∀ v, o.encode v &&& 255 = 76
  name : ∀ st mem, CheckedCount.bytes mem 47 13 = "LockedDetails".toUTF8.toList →
    h.call fromBytes [pack 47,pack 13] (st,mem) = pure (o.name,st,mem)
  vector : ∀ st mem p, p+24 ≤ 65536 → WasmKeyMemory.slice mem p 3 = [o.name,a,b] →
    h.call WasmKeyMemory.fromMemory [pack p,pack 3] (st,mem) = pure (o.key,st,mem)
  probe : ∀ mem, h.call hasKey [o.key,1] (.probe,mem) =
    (do let t ← s.present; pure (t.toNat,.read,mem))
  renew : ∀ mem, h.call ttl [o.key,1,pack 501120,pack 518400] (.read,mem) =
    (do s.renew; pure (2,.read,mem))
  read : ∀ mem, h.call hasKey [o.key,1] (.read,mem) =
    (do let v ← s.read; pure (v.isSome.toNat,(v.map ReadStage.cached).getD .read,mem))
  fetch : ∀ v mem, h.call WasmStorage.fetch [o.key,1] (.cached v,mem) =
    pure (o.encode v,.read,mem)
  blank : ∀ mem, h.call newMap [] (.read,mem) = pure (o.blank,.read,mem)
  field : ∀ mem, CheckedCount.bytes mem 35 12 = "total_locked".toUTF8.toList →
    h.call fromBytes [pack 35,pack 12] (.read,mem) = pure (o.field,.read,mem)
  total : ∀ mem, h.call insert [o.blank,o.field,11] (.read,mem) = pure (o.partialMap,.read,mem)
  vec : ∀ mem, h.call CheckedView.vector [] (.read,mem) = pure (o.vec,.read,mem)
  record : ∀ mem, h.call insert [o.partialMap,locks,o.vec] (.read,mem) =
    pure (o.encode s.zero,.read,mem)
variable {s : Source m α} {h : Host m α} {o : Objects α} {a b : Nat} {i : Image} {mem : Memory}
theorem build (c : Laws s h o a b) (ok : Ready i.helper mem) (st : ReadStage α) (k : Nat → Trace) :
    ∃ out, Ready i.helper out ∧ play (machine h i) (withKey a b k) (st,mem) =
      play (machine h i) (k o.key) (st,out) := by
  have fits : ∀ j, j < 3 → localArgs [o.name,a,b] j < 2^64 := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    · exact c.bound
    · exact c.token.2
    · exact c.wallet.2
  obtain ⟨out,exec,words,keep⟩ := WasmKeyMemory.checked ok.1.1 _ mem fits
  have sep := ok.2.1
  refine ⟨out,⟨ok.1,sep,(CheckedCount.preserved (by omega) keep).trans ok.2.2.1,
    (CheckedCount.preserved (by omega) keep).trans ok.2.2.2⟩,?_⟩
  have sym : (machine h i).call fromBytes = h.call fromBytes := rfl
  have aux : (machine h i).call triple [o.name,a,b] (st,mem) = pure (o.key,st,out) := by
    change (dispatch triple h i.helper).call triple _ _ = _
    simp only [dispatch,↓reduceIte,exec]
    exact c.vector st out _ ok.1.2 words
  simp only [withKey,play,sym,c.name st mem ok.2.2.2,pure_bind,aux]
theorem final_ok (c : Laws s h o a b) (ok : Ready i.helper mem) (aux : empty i = construct) :
    play (machine h i) (finish a b) (.read,mem) =
      (do return o.encode ((← s.read).getD s.zero)) := by
  obtain ⟨out,ready,built⟩ := build c ok .read fun k =>
    .request hasKey [k,1] fun t => if t%2^32 = 0 then .request emptyFn [] Trace.result else
      .request fetch [k,1] fun v => if v &&& 255 = 76 then .result v else .trap
  have probeEq : (machine h i).call hasKey = h.call hasKey := rfl
  have fetchEq : (machine h i).call fetch = h.call fetch := rfl
  have zero : (machine h i).call emptyFn [] (.read,out) = pure (o.encode s.zero,.read,out) := by
    simp [machine,aux,construct,play,c.blank,c.field out ready.2.2.1,c.total,c.vec,c.record]
  rw [finish,built]
  simp only [play,probeEq,c.read,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext v
  cases v
  · simp [play,zero]
  · simp [play,fetchEq,c.fetch,c.tag]
theorem agreement (c : Laws s h o a b) (ok : Ready i.helper mem) (aux : empty i = construct) :
    play (machine h i) (requests a b) (.probe,mem) = (do return o.encode (← eval s)) := by
  obtain ⟨_,ready,built⟩ := build c ok .probe fun k =>
    .request hasKey [k,1] fun t => if t%2^32 = 0 then finish a b else
      withKey a b fun v => .request ttl [v,1,pack 501120,pack 518400] fun _ => finish a b
  have probeEq : (machine h i).call hasKey = h.call hasKey := rfl
  have extendEq : (machine h i).call ttl = h.call ttl := rfl
  rw [requests,built]
  simp only [play,probeEq,c.probe,eval,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext hit
  cases hit
  · simp [final_ok c ready aux]
  · obtain ⟨_,last,again⟩ := build c ready .read fun v =>
      .request ttl [v,1,pack 501120,pack 518400] fun _ => finish a b
    simp [again,play,extendEq,c.renew,final_ok c last aux]
end LockDetails
