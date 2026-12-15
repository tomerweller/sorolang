import ListedWrite
namespace ListedWrite
open WasmExecution RemovalEffects
open WasmExpr (pack)
open RemovalRuntime (Host Calls Local layer base host privateCall keyCall)
open RemovalImage (frame)
open ListedRead (key)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Source (m : Type → Type) where
  rank : m (Option WasmExpr.U)
  deny : m Unit
  auth : m Unit
  present : m Bool
  change : m Unit
  emit : m Unit
variable {m : Type → Type} [Monad m] [LawfulMonad m]
def authorize (s : Source m) : m Unit := do
  if !(← s.rank).isSome then s.deny else s.auth
def eval (s : Source m) (add : Bool) : m Unit := do
  authorize s
  if (← s.present) != add then
    s.change
    s.emit
def outer (i : Image) (h : Host m) (g : Calls m) : Local m
  | ([],[20],1), args => play (layer h (base i.shared h g)) (frame i.shared i.guardBody 22 args) .ready
  | ([],[21],1), args => play (layer h (base i.shared h g)) (frame i.shared i.change 22 args) .ready
  | fn,args => base i.shared h g fn args

structure Objects where
  vec : Nat
  empty : Nat
  label : Nat
  first : Nat
  topics : Nat
  data : Nat
structure Laws (s : Source m) (h : Host m) (g : Calls m) (o : Objects)
    (add : Bool) (a x ptr : Nat) : Prop where
  tag : a &&& 255 = 77
  bound : a < 2^64
  fail : h.call MemberFrames.fail [MemberFrames.errorWord 2000] .ready = (do s.deny; pure (2,.ready))
  auth : h.call CheckedAdmin.auth [x] .ready = (do s.auth; pure (2,.ready))
  vector : g.vector [key,a] = pure o.vec
  probe : h.call WasmStorage.hasKey [o.vec,1] .ready = (do return ((← s.present).toNat,.ready))
  save : add = true → h.call SetterFrames.write [o.vec,2,1] .ready = (do s.change; pure (2,.ready))
  del : add = false → h.call RenounceFrames.remove [o.vec,1] .ready = (do s.change; pure (2,.ready))
  empty : h.call CheckedView.vector [] .ready = pure (o.empty,.ready)
  symbol : h.call CountFrames.fromBytes [pack ptr,pack (topic add).length] .ready = pure (o.label,.ready)
  first : h.call CheckedView.push [o.empty,o.label] .ready = pure (o.first,.ready)
  second : h.call CheckedView.push [o.first,a] .ready = pure (o.topics,.ready)
  data : h.call MemberFrames.newMap [] .ready = pure (o.data,.ready)
  event : h.call SetterFrames.event [o.topics,o.data] .ready = (do s.emit; pure (2,.ready))

variable {s : Source m} {h : Host m} {g : Calls m} {o : Objects}
  {add : Bool} {a x : Nat} {i : Image}
theorem manager_eq (shared : RemovalImage.Image) (s : Source m)
    (fail : h.call MemberFrames.fail [MemberFrames.errorWord 2000] .ready = (do s.deny; pure (2,.ready)))
    (auth : h.call CheckedAdmin.auth [x] .ready = (do s.auth; pure (2,.ready)))
    (nested : g.rank x ManagerUpgrade.role = (do return CheckedRank.encode (← s.rank)))
    (stop : ∀ k t : Unit → m Nat, (s.deny >>= k) = (s.deny >>= t)) :
    play (layer h (base shared h g)) (guarded x) .ready = (do authorize s; pure 2) := by
  let f := base shared h g
  change play (layer h f) _ _ = _
  rw [guarded,privateCall _ _ _ rfl,show f rank [x,ManagerUpgrade.role] = g.rank x ManagerUpgrade.role from rfl,nested]
  simp only [authorize,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext v
  cases v with
  | none =>
    simp only [show CheckedRank.encode none = 2 from rfl,Option.isSome_none,Bool.not_false,
      ↓reduceIte,TransferBranches.abort,play,host h f MemberFrames.fail (by decide),
      fail,bind_assoc,pure_bind]
    exact stop _ _
  | some n =>
    simp only [show CheckedRank.encode (some n) ≠ 2 from CheckedRank.present_not_void n,
      Option.isSome_some,Bool.not_true,Bool.false_eq_true,↓reduceIte,play,
      host h f CheckedAdmin.auth (by decide),auth,bind_assoc,pure_bind]

omit [LawfulMonad m] in
theorem build (c : Laws s h g o add a x i.ptr) (r : Runs i add a x) :
    keyCall h g i.shared.pair [key,a] = pure o.vec := by
  have bound : ∀ j, j < 2 → CheckedRole.localArgs [key,a] j < 2^64 := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact show key < 2^64 by decide
    · exact c.bound
  obtain ⟨out,exec,words,_⟩ := WasmKeyMemory.checked r.valid _ (fun _ => 0) bound
  simp only [keyCall,exec,List.length_cons,List.length_nil,true_and,↓reduceIte,words]
  exact c.vector

theorem event_eq (c : Laws s h g o add a x i.ptr) (f : Local m) :
    play (layer h f) (emitted i.ptr (topic add).length a) .ready = (do s.emit; pure 2) := by
  simp only [emitted,RenounceFrames.vec,play,host h f CheckedView.vector (by decide),
    host h f CountFrames.fromBytes (by decide),host h f CheckedView.push (by decide),
    host h f MemberFrames.newMap (by decide),host h f SetterFrames.event (by decide),
    c.empty,c.symbol,c.first,c.second,c.data,c.event,pure_bind,bind_assoc]

theorem change_eq (c : Laws s h g o add a x i.ptr) (r : Runs i add a x) :
    play (layer h (base i.shared h g)) (changed add i.ptr a) .ready =
      (do s.change; s.emit; pure 2) := by
  let f := base i.shared h g
  change play (layer h f) _ _ = _
  rw [changed,IndexedFrames.withKey,privateCall _ _ _ rfl,
    show f IndexedFrames.pair [key,a] = pure o.vec from build c r,pure_bind]
  cases add
  · simp only [Bool.false_eq_true,↓reduceIte,play,host h f RenounceFrames.remove (by decide),
      c.del rfl,bind_assoc,pure_bind,event_eq c f]
  · simp only [↓reduceIte,play,host h f SetterFrames.write (by decide),
      c.save rfl,bind_assoc,pure_bind,event_eq c f]

theorem agreement (c : Laws s h g o add a x i.ptr) (r : Runs i add a x)
    (nested : g.rank x ManagerUpgrade.role = (do return CheckedRank.encode (← s.rank)))
    (stop : ∀ k t : Unit → m Nat, (s.deny >>= k) = (s.deny >>= t)) :
    play (layer h (outer i h g)) (frame i.shared i.main 30 [a,x]) .ready =
      (do eval s add; pure 2) := by
  let f := outer i h g
  have auth : f gate [x] = (do authorize s; pure 2) := by
    change play (layer h (base i.shared h g)) (frame i.shared i.guardBody 22 [x]) .ready = _
    rw [r.guard,manager_eq i.shared s c.fail c.auth nested stop]
  have effectEq : f effect [a] = (do s.change; s.emit; pure 2) := by
    change play (layer h (base i.shared h g)) (frame i.shared i.change 22 [a]) .ready = _
    rw [r.effect,change_eq c r]
  change play (layer h f) _ _ = _
  rw [r.main,requests,privateCall _ _ _ rfl,auth]
  simp only [eval,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext _
  rw [IndexedFrames.withKey,privateCall _ _ _ rfl,
    show f IndexedFrames.pair [key,a] = pure o.vec from build c r,pure_bind,
    play,host h f WasmStorage.hasKey (by decide),c.probe]
  simp only [bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext hit
  have result (v : Nat) : play (layer h f) (.result v) .ready = pure v := rfl
  cases add <;> cases hit <;> simp [cond,privateCall h f effect rfl,effectEq,result]

theorem ends (r : Runs i add a x) : RankFrames.Ends (frame i.shared i.main 30 [a,x]) ∧
    RankFrames.Ends (frame i.shared i.guardBody 22 [x]) ∧
    RankFrames.Ends (frame i.shared i.change 22 [a]) := by
  rw [r.main,r.guard,r.effect]
  refine ⟨.request fun _ _ => .request fun _ _ => .request fun _ _ => ?_,
    .request fun _ _ => ?_,.request fun _ _ => ?_⟩
  · split
    · exact .result
    · exact .request fun _ _ => .result
  · split
    · exact .request fun _ _ => .trap
    · exact .request fun _ _ => .result
  · split <;> exact .request fun _ _ => .request fun _ _ => .request fun _ _ =>
      .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ => .result
end ListedWrite
