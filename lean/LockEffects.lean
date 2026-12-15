import LockPreset
namespace LockPreset
open WasmExecution RemovalRuntime
open WasmExpr (pack)
open LockSave (effect event write)
open MemberFrames (insert newMap)
open CountFrames (fromBytes)
open CheckedView (push vector)
open RankFrames (triple)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure Nested (m : Type → Type) where
  read : Nat → m Nat
  sum : Nat → Nat → Nat → m Nat
def outer (i : Image) (h : Host m) (g : Calls m) (d : Nested m) : Local m
  | ([],[60],1),[a] => d.read a
  | ([],[91],3),[a,w,j] => d.sum a w j
  | ([],[],3),args => keyCall h g i.aux args
  | fn,args => PresetMark.outer i.setter h g fn args
structure Objects where
  name : Nat
  key : Nat
  field : Nat
  blank : Nat
  total : Nat → Nat
  record : Nat → Nat
  empty : Nat
  label : Nat
  first : Nat
  second : Nat
  topics : Nat
structure Effects (save emit : Int → m Unit) (h : Host m) (g : Calls m) (o : Objects)
    (a b v : Nat) (enc : Int → Nat) : Prop where
  nameBound : o.name < 2^64
  token : a < 2^64
  wallet : b < 2^64
  name : h.call fromBytes [pack 47,pack 13] .ready = pure (o.name,.ready)
  key : g.vector [o.name,a,b] = pure o.key
  blank : h.call newMap [] .ready = pure (o.blank,.ready)
  field : h.call fromBytes [pack 35,pack 12] .ready = pure (o.field,.ready)
  total : ∀ n, h.call insert [o.blank,o.field,enc n] .ready = pure (o.total (enc n),.ready)
  record : ∀ n, h.call insert [o.total (enc n),LockDetails.locks,v] .ready = pure (o.record (enc n),.ready)
  save : ∀ n, h.call SetterFrames.write [o.key,o.record (enc n),1] .ready = (do save n; pure (2,.ready))
  empty : h.call vector [] .ready = pure (o.empty,.ready)
  label : h.call fromBytes [pack 92,pack 19] .ready = pure (o.label,.ready)
  first : h.call push [o.empty,o.label] .ready = pure (o.first,.ready)
  second : h.call push [o.first,a] .ready = pure (o.second,.ready)
  topics : h.call push [o.second,b] .ready = pure (o.topics,.ready)
  emit : ∀ n, h.call SetterFrames.event [o.topics,o.total (enc n)] .ready = (do emit n; pure (2,.ready))
variable {h : Host m} {g : Calls m} {o : Objects} {a b v : Nat} {i : Image}
    {save emit : Int → m Unit} {enc : Int → Nat}
theorem effect_eq (valid : WasmKeyMemory.check i.aux.imports 3 i.aux.body = some i.aux.ptr)
    (c : Effects save emit h g o a b v enc) (d : Nested m) (n : Int) :
    play (layer h (outer i h g d)) (effect a b v (enc n)) .ready =
      (do save n; emit n; pure 2) := by
  let f := outer i h g d
  have build : f triple [o.name,a,b] = pure o.key := by
    have bounds : ∀ j, j < 3 → CheckedRole.localArgs [o.name,a,b] j < 2^64 := by
      intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
      · exact c.nameBound
      · exact c.token
      · exact c.wallet
    obtain ⟨_,exec,words,_⟩ := WasmKeyMemory.checked valid _ (fun _ => 0) bounds
    change keyCall h g i.aux [o.name,a,b] = _
    simp only [keyCall,exec,List.length_cons,List.length_nil,true_and,↓reduceIte,words]
    exact c.key
  change play (layer h f) _ _ = _
  rw [effect,play,host h f fromBytes (by decide),c.name,pure_bind]
  dsimp only
  rw [privateCall _ _ _ rfl,build,pure_bind]
  simp only [write,event,play,host h f vector (by decide),host h f SetterFrames.write (by decide),
    host h f fromBytes (by decide),host h f push (by decide),host h f newMap (by decide),
    host h f insert (by decide),host h f SetterFrames.event (by decide),c.field,c.blank,c.total,
    c.record,c.save,c.empty,c.label,c.first,c.second,c.topics,c.emit,pure_bind,bind_assoc]
end LockPreset
