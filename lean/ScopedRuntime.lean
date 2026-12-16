import ScopedChange
namespace ScopedChange
open WasmExecution
open WasmExpr (pack shortSymbol)
open RemovalRuntime (Host Calls Local layer host privateCall base)
open RemovalImage (frame)
open ListedWrite (Source gate topic authorize eval)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {m : Type → Type} [Monad m] [LawfulMonad m]
def inner (i : Image) (h : Host m) : Local m
  | ([],[26],2),[a,b] => ScopedRead.reader i.read h a b
  | ([],[25],2),args => play h (frame i.shared i.change 28 args) .ready
  | _,_ => h.invalid
def outer (i : Image) (h : Host m) (g : Calls m) : Local m
  | ([],[20],1),args => play (layer h (base i.shared h g)) (frame i.shared i.auth 22 args) .ready
  | ([],[24],3),args => play (layer h (inner i h)) (frame i.shared i.callback 12 args) .ready
  | _,_ => h.invalid
structure Objects where
  key : ScopedRead.Objects
  label : Nat
  first : Nat
  topics : Nat
  empty : Nat
  record : Nat
structure Laws (s : Source m) (membership : ListedRead.Source m) (h : Host m) (o : Objects)
    (i : Image) (add : Bool) (a b x : Nat) : Prop where
  read : ScopedRead.Laws membership h o.key i.read.ptr a b
  fail : h.call MemberFrames.fail [MemberFrames.errorWord 2000] .ready = (do s.deny; pure (2,.ready))
  auth : h.call CheckedAdmin.auth [x] .ready = (do s.auth; pure (2,.ready))
  save : add = true → h.call SetterFrames.write [o.key.key,2,1] .ready = (do s.change; pure (2,.ready))
  del : add = false → h.call RenounceFrames.remove [o.key.key,1] .ready = (do s.change; pure (2,.ready))
  symbol : h.call CountFrames.fromBytes [pack i.ptr,pack (topic add).length] .ready = pure (o.label,.ready)
  first : h.call CheckedView.push [o.key.empty,o.label] .ready = pure (o.first,.ready)
  second : h.call CheckedView.push [o.first,a] .ready = pure (o.topics,.ready)
  empty : h.call MemberFrames.newMap [] .ready = pure (o.empty,.ready)
  user : h.call MemberFrames.insert [o.empty,shortSymbol "user",b] .ready = pure (o.record,.ready)
  event : h.call SetterFrames.event [o.topics,o.record] .ready = (do s.emit; pure (2,.ready))

variable {s : Source m} {membership : ListedRead.Source m} {h : Host m} {o : Objects}
  {i : Image} {add : Bool} {a b x : Nat} {g : Calls m}
theorem event_eq (c : Laws s membership h o i add a b x) :
    play h (emitted i.ptr (topic add).length a b) .ready = (do s.emit; pure 2) := by
  simp only [emitted,RenounceFrames.vec,play,c.read.empty,c.symbol,c.first,c.second,c.empty,
    c.user,c.event,pure_bind,bind_assoc]
theorem change_eq (c : Laws s membership h o i add a b x) (r : Runs i add a b x) :
    inner i h effect [a,b] = (do s.change; s.emit; pure 2) := by
  change play h (frame i.shared i.change 28 [a,b]) .ready = _
  rw [r.change,changed,ScopedRead.key_eq c.read.toKeyLaws]
  cases add
  · simp only [Bool.false_eq_true,↓reduceIte,play,c.del rfl,bind_assoc,pure_bind,event_eq c]
  · simp only [↓reduceIte,play,c.save rfl,bind_assoc,pure_bind,event_eq c]
def update (s : Source m) (add : Bool) : m Unit := do
  if (← s.present) != add then s.change; s.emit
theorem callback_eq (c : Laws s membership h o i add a b x) (r : Runs i add a b x)
    (probe : s.present = ListedRead.eval membership) (n : Nat) :
    play (layer h (inner i h)) (frame i.shared i.callback 12 [a,b,n]) .ready =
      (do update s add; pure a) := by
  have read : inner i h query [a,b] = (do return (← s.present).toNat) := by
    rw [probe]
    exact ScopedRead.agreement c.read r.read
  rw [r.cb,callback,privateCall _ _ _ rfl,read]
  simp only [update,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext v
  have result : play (layer h (inner i h)) (.result a) .ready = pure a := rfl
  cases add <;> cases v <;>
    simp [ListedWrite.cond,privateCall h (inner i h) effect rfl,change_eq c r,result]
theorem agreement (c : Laws s membership h o i add a b x) (r : Runs i add a b x)
    (probe : s.present = ListedRead.eval membership)
    (nested : g.rank x ManagerUpgrade.role = (do return CheckedRank.encode (← s.rank)))
    (stop : ∀ k t : Unit → m Nat, (s.deny >>= k) = (s.deny >>= t)) :
    play (layer h (outer i h g)) (frame i.shared i.main 28 [a,b,x]) .ready =
      (do eval s add; pure 2) := by
  let f := outer i h g
  have auth : f gate [x] = (do authorize s; pure 2) := by
    change play (layer h (base i.shared h g)) (frame i.shared i.auth 22 [x]) .ready = _
    rw [r.auth,ListedWrite.manager_eq i.shared s c.fail c.auth nested stop]
  have cb : f step [a,b,4] = (do update s add; pure a) := callback_eq c r probe 4
  change play (layer h f) _ _ = _
  rw [r.main,requests,privateCall _ _ _ rfl,auth]
  simp only [privateCall h f step rfl,cb,bind_assoc,pure_bind,eval,update]
  rfl

theorem ends (r : Runs i add a b x) :
    RankFrames.Ends (frame i.shared i.main 28 [a,b,x]) ∧
    RankFrames.Ends (frame i.shared i.auth 22 [x]) ∧
    (∀ n, RankFrames.Ends (frame i.shared i.callback 12 [a,b,n])) ∧
    RankFrames.Ends (frame i.shared i.change 28 [a,b]) ∧
    RankFrames.Ends (frame i.read.shared i.read.main 30 [a,b]) ∧
    RankFrames.Ends (frame i.read.shared i.read.aux 16 [a,b]) := by
  rw [r.main,r.auth,r.change]
  refine ⟨.request fun _ _ => .request fun _ _ => .result,.request fun _ _ => ?_,?_,?_,
    ScopedRead.ends r.read⟩
  · split
    · exact .request fun _ _ => .trap
    · exact .request fun _ _ => .result
  · intro n
    rw [r.cb]
    refine .request fun _ _ => ?_
    split
    · exact .result
    · exact .request fun _ _ => .result
  · refine .request fun _ _ => .request fun _ _ => .request fun _ _ =>
      .request fun _ _ => .request fun _ _ => ?_
    split <;> exact .request fun _ _ => .request fun _ _ => .request fun _ _ =>
      .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ =>
      .request fun _ _ => .result
end ScopedChange
