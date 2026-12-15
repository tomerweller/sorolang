import GroupFrames
import CheckedCount
namespace CheckedGroups
open WasmExecution WasmStorage GroupFrames
open CheckedRole (ReadStage)
open CheckedView (vector push)
open IndexedFrames (ttl)
open CountFrames (fromBytes)
open WasmExpr (pack)
open WasmKeyMemory (Memory)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Entry where
  read : CheckedRole.Entry
  fallback : List String
  deriving DecidableEq

def reviewed : Entry := ⟨⟨"get_existing_roles",false,[],"$roles_groups",1,"#ExistingRoles",
  [],[],1537920,1555200,[]⟩,[]⟩
abbrev Source (m : Type → Type) := CheckedRole.IndexedSource m Unit (List String)
abbrev Host (m : Type → Type) := Runtime m (ReadStage (List String) × Memory)
variable {m : Type → Type} [Monad m] [LawfulMonad m]

def eval (s : Source m) (e : Entry) : m (List String) := do
  return (← CheckedRole.eval s e.read ()).getD e.fallback

def Ready (ptr : Nat) (mem : Memory) :=
  ptr+13 ≤ 65536 ∧ CheckedCount.bytes mem ptr 13 = "ExistingRoles".toUTF8.toList

structure Laws (s : Source m) (h : Host m) (vec : List String → Nat) (name : Nat) : Prop where
  tag : ∀ xs, vec xs &&& 255 = 75
  empty : ∀ st mem, h.call vector [] (st,mem) = pure (vec [],st,mem)
  symbol : ∀ st mem p, Ready p mem →
    h.call fromBytes [pack p,pack 13] (st,mem) = pure (name,st,mem)
  key : ∀ st mem, h.call push [vec [],name] (st,mem) = pure (vec ["ExistingRoles"],st,mem)
  probe : ∀ mem, h.call hasKey [vec ["ExistingRoles"],1] (.probe,mem) =
    (do let b ← s.present 1 "#ExistingRoles" (); pure (b.toNat,.read,mem))
  renew : ∀ mem, h.call ttl [vec ["ExistingRoles"],1,pack 1537920,pack 1555200] (.read,mem) =
    (do s.extend 1 "#ExistingRoles" () 1537920 1555200; pure (2,.read,mem))
  read : ∀ mem, h.call hasKey [vec ["ExistingRoles"],1] (.read,mem) =
    (do let v ← s.get 1 "#ExistingRoles" ()
        pure (v.isSome.toNat,(v.map ReadStage.cached).getD .read,mem))
  fetch : ∀ xs mem, h.call WasmStorage.fetch [vec ["ExistingRoles"],1] (.cached xs,mem) =
    pure (vec xs,.read,mem)

variable {s : Source m} {h : Host m} {vec : List String → Nat} {name ptr : Nat} {mem : Memory}

theorem build (c : Laws s h vec name) (ok : Ready ptr mem) (st : ReadStage (List String))
    (k : Nat → Trace) : play h (withKey ptr k) (st,mem) =
      play h (k (vec ["ExistingRoles"])) (st,mem) := by
  simp only [withKey,play,c.empty,c.symbol st mem ptr ok,c.key,pure_bind]

theorem final_ok (c : Laws s h vec name) (ok : Ready ptr mem) :
    play h (finalRead ptr) (.read,mem) =
      (do let v ← s.get 1 "#ExistingRoles" (); pure (vec (v.getD []))) := by
  rw [finalRead,build c ok]
  simp only [play,c.read,bind_assoc,pure_bind]
  congr 1
  funext v
  cases v <;> simp [play,c.empty,c.fetch,c.tag]

theorem agreement (c : Laws s h vec name) (ok : Ready ptr mem) :
    play h (requests ptr) (.probe,mem) =
      (do if ← s.present 1 "#ExistingRoles" () then
            s.extend 1 "#ExistingRoles" () 1537920 1555200
          let v ← s.get 1 "#ExistingRoles" ()
          pure (vec (v.getD []))) := by
  rw [requests,build c ok]
  simp only [play,c.probe,bind_assoc,pure_bind]
  congr 1
  funext hit
  cases hit
  · simp [final_ok c ok]
  · simp [build c ok,play,c.renew,final_ok c ok]
end CheckedGroups
