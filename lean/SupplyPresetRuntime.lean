import SupplyPreset
namespace SupplyPreset
open WasmExecution RemovalRuntime
open RemovalImage (frame)
open ListedWrite (gate authorize)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {m : Type → Type} [Monad m] [LawfulMonad m]
def outer (i : Image) (h : Host m) (g : Calls m) (read : Nat → m Nat) : Local m
  | ([],[60],1),[a] => read a
  | ([],[61],2),args =>
    play (layer h (base i.setter.shared h g)) (frame i.setter.shared i.helper 24 args) .ready
  | fn,args => PresetMark.outer i.setter h g fn args
def applyChange (s : ListedWrite.Source m) (bad completed : m Unit) (present : m Bool)
    (n : Int) : m Unit := do
  if n ≥ 0 then
    if ← present then completed else do s.change; s.emit
  else bad
theorem agreement {s : ListedWrite.Source m} {bad completed : m Unit} {present : m Bool}
    {h : Host m} {g : Calls m} {o : ListedWrite.Objects} {i : Image}
    {n : Int} {name emptyMap a w x : Nat} {read : Nat → m Nat}
    (c : SupplyWrite.GateLaws s bad h n a w x)
    (e : SupplyWrite.EffectLaws s.change s.emit h g o (data i) name emptyMap a w)
    (r : Runs i a w x) (query : read a = (do return (← present).toNat))
    (already : h.call MemberFrames.fail [MemberFrames.errorWord 395] .ready =
      (do completed; pure (2,.ready)))
    (rank : g.rank x ManagerUpgrade.role = (do return CheckedRank.encode (← s.rank)))
    (stop : ∀ k t : Unit → m Nat, (s.deny >>= k) = (s.deny >>= t))
    (halt : ∀ k t : Unit → m Nat, (bad >>= k) = (bad >>= t))
    (closed : ∀ k t : Unit → m Nat, (completed >>= k) = (completed >>= t)) :
    play (layer h (outer i h g read)) (frame i.setter.shared i.setter.main 63 [a,w,x]) .ready =
      (do authorize s; applyChange s bad completed present n; pure 2) := by
  let f := outer i h g read
  have gateEq : f gate [x] = (do authorize s; pure 2) := by
    change play (layer h (base i.setter.shared h g)) (frame i.setter.shared i.setter.auth 22 [x]) .ready = _
    rw [r.auth,ListedWrite.manager_eq i.setter.shared s c.fail c.auth rank stop]
  have writeEq : f save [a,w] = (do s.change; s.emit; pure 2) := by
    change play (layer h (base i.setter.shared h g)) (frame i.setter.shared i.helper 24 [a,w]) .ready = _
    rw [r.effect]
    exact SupplyWrite.write_eq e i.setter.shared r.valid _ rfl
  have readEq : f probe [a] = (do return (← present).toNat) := query
  change play (layer h f) _ _ = _
  rw [r.entry,requests,privateCall _ _ _ rfl,gateEq]
  simp only [bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext _
  rw [Nonnegative.agreement (layer h f) .ready n _ _ _ c.amount c.compare,applyChange]
  split
  · rw [after,privateCall _ _ _ rfl,readEq]
    simp only [bind_assoc,pure_bind]
    apply congrArg (Bind.bind _)
    funext hit
    cases hit
    · simp [privateCall h f save rfl,writeEq,play]
    · simp only [Bool.toNat_true,show (1 : Nat) ≠ 0 by decide,↓reduceIte,Nonnegative.denied,
        play,host h f MemberFrames.fail (by decide),already,bind_assoc,pure_bind]
      exact closed _ _
  · simp only [Nonnegative.denied,play,host h f MemberFrames.fail (by decide),
      c.invalid,bind_assoc,pure_bind]
    exact halt _ _
end SupplyPreset
