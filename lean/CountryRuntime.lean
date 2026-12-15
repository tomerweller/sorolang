import CountryFrames
namespace CountryChange
open WasmExecution RemovalRuntime
open WasmExpr (U pack)
open RemovalImage (frame)
open CheckedView (vector push)
open ListedWrite (gate authorize)
open EmptySeeds (lengthFn itemFn)
open CountFrames (fromBytes)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
variable {M : Type → Type} [Monad M] [LawfulMonad M]
structure Source (M : Type → Type) where
  manager : ListedWrite.Source M
  read : Int → M Bool
  save : Int → M Unit
  emit : Int → M Unit
def change (s : Source M) (m : Mode) (b : Int) : M Unit := do
  if (← s.read b) != m.add then
    s.save b
    s.emit b
def inner (i : Image) (h : Host M) (g : Calls M) (read : Nat → Nat → M Nat) : RemovalRuntime.Local M
  | ([],[73],2),[a,b] => read a b
  | ([],[72],2),args => play (layer h (base i.shared h g)) (frame i.shared i.change 25 args) .ready
  | _,_ => h.invalid
def callback (i : Image) (h : Host M) (g : Calls M) (read : Nat → Nat → M Nat) : RemovalRuntime.Local M
  | ([],[71],3),args => play (layer h (inner i h g read)) (frame i.shared i.callback 11 args) .ready
  | _,_ => h.invalid
def outer (i : Image) (h : Host M) (g : Calls M) (read : Nat → Nat → M Nat) (n : Nat) :
    RemovalRuntime.Local M
  | ([],[20],1),args => play (layer h (base i.shared h g)) (frame i.shared i.auth 22 args) .ready
  | ([],[70],2),args => play (layer h (callback i h g read)) (loopTrace i n args) .ready
  | _,_ => h.invalid
structure Effect (s : Source M) (h : Host M) (g : Calls M) (m : Mode) (i : Image)
    (a : Nat) (y : U) (o : ListedWrite.Objects) (sym emptyMap : Nat) : Prop where
  token : a < 2^64
  bound : sym < 2^64
  key : h.call fromBytes [pack i.data.key,pack (keyLen m)] .ready = pure (sym,.ready)
  build : g.vector [sym,a,pack y.val] = pure o.vec
  save : m.add = true → h.call SetterFrames.write [o.vec,2,1] .ready = (do s.save y.val; pure (2,.ready))
  del : m.add = false → h.call RenounceFrames.remove [o.vec,1] .ready = (do s.save y.val; pure (2,.ready))
  empty : h.call vector [] .ready = pure (o.empty,.ready)
  symbol : h.call fromBytes [pack i.data.topic,pack i.data.len] .ready = pure (o.label,.ready)
  first : h.call push [o.empty,o.label] .ready = pure (o.first,.ready)
  second : h.call push [o.first,a] .ready = pure (o.topics,.ready)
  map : h.call MemberFrames.newMap [] .ready = pure (emptyMap,.ready)
  field : h.call MemberFrames.insert [emptyMap,i.data.field,pack y.val] .ready = pure (o.data,.ready)
  log : h.call SetterFrames.event [o.topics,o.data] .ready = (do s.emit y.val; pure (2,.ready))
variable {s : Source M} {h : Host M} {g : Calls M} {m : Mode} {i : Image} {a b v x : Nat}
  {read : Nat → Nat → M Nat} {y : U}
theorem effect_eq (r : Links m i) {o : ListedWrite.Objects} {sym emptyMap : Nat}
    (c : Effect s h g m i a y o sym emptyMap) :
    inner i h g read effect [a,pack y.val] = (do s.save y.val; s.emit y.val; pure 2) := by
  let f := base i.shared h g
  have build : f RankFrames.triple [sym,a,pack y.val] = pure o.vec := by
    obtain ⟨aux,eq,valid⟩ := r.valid
    have bounds : ∀ j, j < 3 → CheckedRole.localArgs [sym,a,pack y.val] j < 2^64 := by
      intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
      · exact c.bound
      · exact c.token
      · change pack y.val < 2^64
        have := y.isLt
        unfold pack; omega
    obtain ⟨out,exec,words,_⟩ := WasmKeyMemory.checked valid _ (fun _ => 0) bounds
    simp only [f,base,RankFrames.triple,eq,keyCall,exec,List.length_cons,List.length_nil,
      true_and,↓reduceIte,words]
    exact c.build
  have event : play (layer h f) (SupplyEffect.emitted i.data a (pack y.val)) .ready =
      (do s.emit y.val; pure 2) := by
    simp only [SupplyEffect.emitted,RenounceFrames.vec,play,host h f vector (by decide),
      host h f fromBytes (by decide),host h f push (by decide),host h f MemberFrames.newMap (by decide),
      host h f MemberFrames.insert (by decide),host h f SetterFrames.event (by decide),
      c.empty,c.symbol,c.first,c.second,c.map,c.field,c.log,pure_bind,bind_assoc]
  change play (layer h f) (frame i.shared i.change 25 [a,pack y.val]) .ready = _
  rw [change_run r,applied,CountryRead.withKey,play,host h f fromBytes (by decide),c.key,pure_bind]
  simp only [privateCall h f RankFrames.triple rfl,build,pure_bind]
  cases add : m.add
  · simp only [Bool.false_eq_true,↓reduceIte,play,host h f RenounceFrames.remove (by decide),
      c.del add,bind_assoc,pure_bind,event]
  · simp only [↓reduceIte,play,host h f SetterFrames.write (by decide),c.save add,bind_assoc,pure_bind,event]
theorem callback_eq (r : Links m i) (probe : read a (pack y.val) = (do return (← s.read y.val).toNat))
    (law : ∃ o sym emptyMap, Effect s h g m i a y o sym emptyMap) (k : Nat) :
    callback i h g read step [a,pack y.val,k] = (do change s m y.val; pure a) := by
  obtain ⟨_,_,_,c⟩ := law
  let f := inner i h g read
  have check : f query [a,pack y.val] = (do return (← s.read y.val).toNat) := probe
  change play (layer h f) (frame i.shared i.callback 11 [a,pack y.val,k]) .ready = _
  rw [step_run r,updateIf,privateCall _ _ _ rfl,check,change]
  simp only [bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext hit
  cases hit <;> cases add : m.add <;>
    simp [privateCall h f effect rfl,show f effect [a,pack y.val] = _ from effect_eq (read := read) r c,play]
structure Laws (s : Source M) (h : Host M) (g : Calls M) (read : Nat → Nat → M Nat)
    (m : Mode) (i : Image) (a b v x : Nat) (ys : List U) : Prop where
  token : a &&& 255 = 77
  operator : x &&& 255 = 77
  arg : if m.batch then b &&& 255 = 75 else b%2^32 = 4
  batchArg : m.batch = true → b = v
  singleton : m.batch = false → ∃ empty,
    h.call vector [] .ready = pure (empty,.ready) ∧ h.call push [empty,b] .ready = pure (v,.ready)
  bound : ys.length < 2^32
  fail : h.call MemberFrames.fail [MemberFrames.errorWord 2000] .ready = (do s.manager.deny; pure (2,.ready))
  auth : h.call CheckedAdmin.auth [x] .ready = (do s.manager.auth; pure (2,.ready))
  length : h.call lengthFn [v] .ready = pure (pack ys.length,.ready)
  item : ∀ k y, ys[k]? = some y → h.call itemFn [v,pack k] .ready = pure (pack y.val,.ready)
  effects : ∀ y ∈ ys, ∃ o sym emptyMap, Effect s h g m i a y o sym emptyMap
theorem agreement {ys : List U} (r : Links m i) (c : Laws s h g read m i a b v x ys)
    (probe : ∀ y ∈ ys, read a (pack y.val) = (do return (← s.read y.val).toNat))
    (rank : g.rank x ManagerUpgrade.role = (do return CheckedRank.encode (← s.manager.rank)))
    (stop : ∀ k t : Unit → M Nat, (s.manager.deny >>= k) = (s.manager.deny >>= t)) :
    play (layer h (outer i h g read ys.length)) (frame i.shared i.main 29 [a,b,x]) .ready =
      (do authorize s.manager; ScopedBatch.changes (change s m) (ys.map fun n => (n.val : Int)); pure 2) := by
  let f := outer i h g read ys.length
  have gateEq : f gate [x] = (do authorize s.manager; pure 2) := by
    change play (layer h (base i.shared h g)) (frame i.shared i.auth 22 [x]) .ready = _
    rw [auth_run r,ListedWrite.manager_eq i.shared s.manager c.fail c.auth rank stop]
  have loopEq : f batch [a,v] =
      (do ScopedBatch.changes (change s m) (ys.map fun n => (n.val : Int)); pure 2) := by
    change play (layer h (callback i h g read)) (loopTrace i ys.length [a,v]) .ready = _
    simp only [loopTrace,r.loopBody,List.dropLast_concat]
    exact CountryFold.agreement r.len r.get r.cb rfl rfl _ _ _ _ _ _ _ c.bound c.length c.item
      (fun y hy => callback_eq r (probe y hy) (c.effects y hy))
  change play (layer h f) _ _ = _
  rw [main_run r _ _ _ c.token c.arg c.operator,requests,privateCall _ _ _ rfl,gateEq]
  cases mode : m.batch
  · obtain ⟨_,empty,pushEq⟩ := c.singleton mode
    have done : play (layer h f) (invokeBatch a v) .ready =
        (do ScopedBatch.changes (change s m) (ys.map fun n => (n.val : Int)); pure 2) := by
      rw [invokeBatch,privateCall _ _ _ rfl,loopEq]
      simp [play]
    simp only [Bool.false_eq_true,↓reduceIte,bind_assoc,pure_bind,play,host h f vector (by decide),
      empty,host h f push (by decide),pushEq,done]
  · simp only [↓reduceIte,c.batchArg mode,invokeBatch,privateCall h f batch rfl,loopEq,
      bind_assoc,pure_bind,play]
end CountryChange
