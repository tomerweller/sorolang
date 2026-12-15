import IdPreset
namespace IdPreset
open WasmExecution RemovalRuntime
open RemovalImage (frame)
open CheckedView (vector push)
open RankFrames (triple Ends)
open SupplyPreset (probe applyChange)
open ListedWrite (gate authorize)
open WasmExpr (pack)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
theorem finishes {i : Image} (l : Links i) (a b w x : Nat) (ha : a &&& 255 = 77)
    (hb : b &&& 255 = 77) (hw : EmptyHook.tagged w) (hx : x &&& 255 = 77) :
    Ends (frame i.setter.shared i.setter.main 39 [a,b,w,x]) ∧
    Ends (frame i.setter.shared i.setter.auth 22 [x]) ∧
    Ends (frame i.setter.shared i.helper 43 [a,b,w]) := by
  rw [entry_run l a b w x ha hb hw hx,auth_run l,update_run l]
  have done : Ends (effect i a b w) :=
    .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ =>
    .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ =>
    .request fun _ _ => .request fun _ _ => .result
  have next : Ends (.request probe [a] fun t =>
      if t = 0 then effect i a b w else Nonnegative.denied 395) := by
    refine .request fun _ _ => ?_
    split
    · exact done
    · exact .request fun _ _ => .trap
  have bad : Ends (Nonnegative.denied 390) := .request fun _ _ => .trap
  refine ⟨.request (fun _ _ => .request fun _ _ => .result),.request (fun _ _ => ?_),?_⟩
  · split
    · exact .request fun _ _ => .trap
    · exact .request fun _ _ => .result
  · unfold updateTrace Nonnegative.test
    split
    · split <;> assumption
    · refine .request fun _ _ => ?_
      split <;> assumption
variable {m : Type → Type} [Monad m] [LawfulMonad m]
def inner (i : Image) (h : Host m) (g : Calls m) (read : Nat → m Nat) : Local m
  | ([],[60],1),[a] => read a
  | fn,args => base i.setter.shared h g fn args
def outer (i : Image) (h : Host m) (g : Calls m) (read : Nat → m Nat) : Local m
  | ([],[80],3),args =>
    play (layer h (inner i h g read)) (frame i.setter.shared i.helper 43 args) .ready
  | fn,args => PresetMark.outer i.setter h g fn args
structure Effect (save emit : m Unit) (h : Host m) (g : Calls m) (i : Image)
    (o : ListedWrite.Objects) (mid emptyMap a b w : Nat) : Prop where
  token : a < 2^64
  identity : b &&& 255 = 77 ∧ b < 2^64
  build : g.vector [IdBalance.key,a,b] = pure o.vec
  write : h.call SetterFrames.write [o.vec,w,1] .ready = (do save; pure (2,.ready))
  empty : h.call vector [] .ready = pure (o.empty,.ready)
  symbol : h.call CountFrames.fromBytes [pack i.setter.topic,pack 17] .ready = pure (o.label,.ready)
  first : h.call push [o.empty,o.label] .ready = pure (o.first,.ready)
  second : h.call push [o.first,a] .ready = pure (mid,.ready)
  third : h.call push [mid,b] .ready = pure (o.topics,.ready)
  map : h.call MemberFrames.newMap [] .ready = pure (emptyMap,.ready)
  insert : h.call MemberFrames.insert [emptyMap,field,w] .ready = pure (o.data,.ready)
  event : h.call SetterFrames.event [o.topics,o.data] .ready = (do emit; pure (2,.ready))
variable {i : Image} {s : ListedWrite.Source m} {h : Host m} {g : Calls m} {read : Nat → m Nat}
  {o : ListedWrite.Objects} {mid emptyMap a b w x : Nat} {bad completed : m Unit}
  {present : m Bool} {n : Int}
theorem effect_eq (l : Links i) (c : Effect s.change s.emit h g i o mid emptyMap a b w)
    (read : Nat → m Nat) :
    play (layer h (inner i h g read)) (effect i a b w) .ready =
      (do s.change; s.emit; pure 2) := by
  let f := inner i h g read
  have build : f triple [IdBalance.key,a,b] = pure o.vec := by
    obtain ⟨aux,eq,valid⟩ := l.valid
    have bounds : ∀ j, j < 3 → CheckedRole.localArgs [IdBalance.key,a,b] j < 2^64 := by
      intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
      · change IdBalance.key < 2^64
        decide +kernel
      · exact c.token
      · exact c.identity.2
    obtain ⟨out,exec,words,_⟩ := WasmKeyMemory.checked valid _ (fun _ => 0) bounds
    simp only [f,inner,base,triple,eq,keyCall,exec,List.length_cons,List.length_nil,
      true_and,↓reduceIte,words]
    exact c.build
  change play (layer h f) _ _ = _
  rw [effect,privateCall _ _ _ rfl,build,pure_bind]
  simp only [emitted,RenounceFrames.vec,play,host h f vector (by decide),
    host h f SetterFrames.write (by decide),host h f CountFrames.fromBytes (by decide),
    host h f push (by decide),host h f MemberFrames.newMap (by decide),
    host h f MemberFrames.insert (by decide),host h f SetterFrames.event (by decide),
    c.write,c.empty,c.symbol,c.first,c.second,c.third,c.map,c.insert,c.event,pure_bind,bind_assoc]
theorem update_eq (l : Links i) (c : SupplyWrite.GateLaws s bad h n a w x)
    (e : Effect s.change s.emit h g i o mid emptyMap a b w)
    (query : read a = (do return (← present).toNat))
    (already : h.call MemberFrames.fail [MemberFrames.errorWord 395] .ready =
      (do completed; pure (2,.ready)))
    (halt : ∀ k t : Unit → m Nat, (bad >>= k) = (bad >>= t))
    (closed : ∀ k t : Unit → m Nat, (completed >>= k) = (completed >>= t)) :
    outer i h g read preset [a,b,w] = (do applyChange s bad completed present n; pure 2) := by
  let f := inner i h g read
  change play (layer h f) (frame i.setter.shared i.helper 43 [a,b,w]) .ready = _
  have readEq : f probe [a] = (do return (← present).toNat) := query
  rw [update_run l,updateTrace,Nonnegative.agreement (layer h f) .ready n _ _ _ c.amount c.compare,applyChange]
  split
  · rw [privateCall _ _ _ rfl,readEq]
    simp only [bind_assoc,pure_bind]
    apply congrArg (Bind.bind _)
    funext hit
    cases hit
    · simp only [Bool.toNat_false,Bool.false_eq_true,↓reduceIte,bind_assoc]
      exact effect_eq l e read
    · simp only [Bool.toNat_true,show (1 : Nat) ≠ 0 by decide,↓reduceIte,Nonnegative.denied,
        play,host h f MemberFrames.fail (by decide),already,bind_assoc,pure_bind]
      exact closed _ _
  · simp only [Nonnegative.denied,play,host h f MemberFrames.fail (by decide),
      c.invalid,bind_assoc,pure_bind]
    exact halt _ _
theorem agreement (l : Links i) (c : SupplyWrite.GateLaws s bad h n a w x)
    (e : Effect s.change s.emit h g i o mid emptyMap a b w)
    (hx : x &&& 255 = 77) (query : read a = (do return (← present).toNat))
    (already : h.call MemberFrames.fail [MemberFrames.errorWord 395] .ready =
      (do completed; pure (2,.ready)))
    (rank : g.rank x ManagerUpgrade.role = (do return CheckedRank.encode (← s.rank)))
    (stop : ∀ k t : Unit → m Nat, (s.deny >>= k) = (s.deny >>= t))
    (halt : ∀ k t : Unit → m Nat, (bad >>= k) = (bad >>= t))
    (closed : ∀ k t : Unit → m Nat, (completed >>= k) = (completed >>= t)) :
    play (layer h (outer i h g read)) (frame i.setter.shared i.setter.main 39 [a,b,w,x]) .ready =
      (do authorize s; applyChange s bad completed present n; pure 2) := by
  have gateEq : outer i h g read gate [x] = (do authorize s; pure 2) := by
    change play (layer h (base i.setter.shared h g)) (frame i.setter.shared i.setter.auth 22 [x]) .ready = _
    rw [auth_run l,ListedWrite.manager_eq i.setter.shared s c.fail c.auth rank stop]
  rw [entry_run l a b w x c.token e.identity.1 c.amount.tag hx,requests,privateCall _ _ _ rfl,gateEq]
  simp only [bind_assoc,pure_bind,privateCall h _ preset rfl,update_eq l c e query already halt closed]
  rfl
end IdPreset
