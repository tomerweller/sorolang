import SupplyWrite
namespace SupplyWrite
open WasmExecution RemovalRuntime
open WasmExpr (pack shortSymbol)
open CountFrames (fromBytes longKey)
open CheckedView (vector push)
open CheckedRole (localArgs)
open PresetMark (outer)
open ListedWrite (gate authorize)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure GateLaws (s : ListedWrite.Source m) (bad : m Unit) (h : Host m)
    (n : Int) (a w x : Nat) : Prop where
  token : a &&& 255 = 77
  amount : Nonnegative.Represents n w
  fail : h.call MemberFrames.fail [MemberFrames.errorWord 2000] .ready = (do s.deny; pure (2,.ready))
  auth : h.call CheckedAdmin.auth [x] .ready = (do s.auth; pure (2,.ready))
  compare : w &&& 64 ≠ 0 → ∃ r, h.call WideCompare.cmp [w,11] .ready = pure (r,.ready) ∧
    (WasmDecode.signed64 r ≥ 0 ↔ n ≥ 0)
  invalid : h.call MemberFrames.fail [MemberFrames.errorWord 390] .ready = (do bad; pure (2,.ready))
structure EffectLaws (saveAction emitAction : m Unit) (h : Host m) (g : Calls m)
    (o : ListedWrite.Objects) (d : SupplyEffect.Data) (name emptyMap a w : Nat) : Prop where
  bound : a < 2^64
  fits : name < 2^64
  key : h.call fromBytes [pack d.key,pack d.keyLen] .ready = pure (name,.ready)
  build : g.vector [name,a] = pure o.vec
  save : h.call SetterFrames.write [o.vec,w,1] .ready = (do saveAction; pure (2,.ready))
  empty : h.call vector [] .ready = pure (o.empty,.ready)
  symbol : h.call fromBytes [pack d.topic,pack d.len] .ready = pure (o.label,.ready)
  first : h.call push [o.empty,o.label] .ready = pure (o.first,.ready)
  second : h.call push [o.first,a] .ready = pure (o.topics,.ready)
  map : h.call MemberFrames.newMap [] .ready = pure (emptyMap,.ready)
  field : h.call MemberFrames.insert [emptyMap,d.field,w] .ready = pure (o.data,.ready)
  event : h.call SetterFrames.event [o.topics,o.data] .ready = (do emitAction; pure (2,.ready))
structure Laws (mode : Mode) (s : ListedWrite.Source m) (bad : m Unit) (h : Host m) (g : Calls m)
    (o : ListedWrite.Objects) (i : Image) (n : Int) (name emptyMap a w x : Nat) : Prop extends
    GateLaws s bad h n a w x, EffectLaws s.change s.emit h g o (data mode i) name emptyMap a w
def change (s : ListedWrite.Source m) (bad : m Unit) (n : Int) : m Unit :=
  if n ≥ 0 then do s.change; s.emit else bad
theorem write_eq {save emit : m Unit} {h : Host m} {g : Calls m}
    {o : ListedWrite.Objects} {d : SupplyEffect.Data} {name emptyMap a w : Nat}
    (c : EffectLaws save emit h g o d name emptyMap a w) (i : RemovalImage.Image)
    (valid : CheckedRole.Valid i.pair) (f : Local m)
    (pair : f IndexedFrames.pair [name,a] = keyCall h g i.pair [name,a]) :
    play (layer h f) (SupplyEffect.requests d a w) .ready = (do save; emit; pure 2) := by
  have build : f IndexedFrames.pair [name,a] = pure o.vec := by
    have bounds : ∀ j, j < 2 → localArgs [name,a] j < 2^64 := by
      intro j hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · exact c.fits
      · exact c.bound
    obtain ⟨out,exec,words,_⟩ := WasmKeyMemory.checked valid _ (fun _ => 0) bounds
    rw [pair]
    simp only [keyCall,exec,List.length_cons,List.length_nil,true_and,↓reduceIte,words]
    exact c.build
  have pairEq : (layer h f).call IndexedFrames.pair [name,a] .ready = pure (o.vec,.ready) := by
    simp [layer,show IndexedFrames.pair.1 = [] from rfl,build]
  simp only [SupplyEffect.requests,longKey,IndexedFrames.withKey,pairEq,pure_bind,
    play,host h f SetterFrames.write (by decide),c.save,bind_assoc,SupplyEffect.emitted,
    RenounceFrames.vec,host h f vector (by decide),host h f fromBytes (by decide),
    host h f push (by decide),host h f MemberFrames.newMap (by decide),
    host h f MemberFrames.insert (by decide),host h f SetterFrames.event (by decide),
    c.key,c.empty,c.symbol,c.first,c.second,c.map,c.field,c.event]
theorem agreement {s : ListedWrite.Source m} {bad : m Unit} {h : Host m} {g : Calls m}
    {o : ListedWrite.Objects} {i : Image} {n : Int} {name emptyMap a w x : Nat}
    {mode : Mode} (c : Laws mode s bad h g o i n name emptyMap a w x) (r : Runs mode i a w x)
    (rank : g.rank x ManagerUpgrade.role = (do return CheckedRank.encode (← s.rank)))
    (stop : ∀ k t : Unit → m Nat, (s.deny >>= k) = (s.deny >>= t))
    (halt : ∀ k t : Unit → m Nat, (bad >>= k) = (bad >>= t)) :
    play (layer h (outer i h g)) (RemovalImage.frame i.shared i.main 63 [a,w,x]) .ready =
      (do authorize s; change s bad n; pure 2) := by
  let f := outer i h g
  have gateEq : f gate [x] = (do authorize s; pure 2) := by
    change play (layer h (base i.shared h g)) (RemovalImage.frame i.shared i.auth 22 [x]) .ready = _
    rw [r.auth,ListedWrite.manager_eq i.shared s c.fail c.auth rank stop]
  change play (layer h f) _ _ = _
  rw [r.entry,requests,privateCall _ _ _ rfl,gateEq]
  simp only [bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext _
  rw [Nonnegative.agreement (layer h f) .ready n _ _ _ c.amount c.compare,change]
  split
  · rw [write_eq c.toEffectLaws i.shared r.valid f rfl,bind_assoc]
  · simp only [Nonnegative.denied,play,host h f MemberFrames.fail (by decide),
      c.invalid,bind_assoc,pure_bind]
    exact halt _ _
end SupplyWrite
