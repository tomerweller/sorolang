import AssetCall
namespace AssetCall
open WasmExecution WasmStorage
open WasmExpr (pack shortSymbol)
open RemovalRuntime (Host Calls Local host layer privateCall base)
open CheckedView (vector push)
open RemovalImage (frame)
open ListedWrite (gate authorize)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

structure Source (m : Type → Type) where
  read : m (Option String)
  missing : m Unit
  invoke : String → m Unit
structure Objects where
  address : String → Nat
  empty : Nat
  keyVec : Nat
  first : Nat
  args : Nat
  long : Nat
def symbol (o : Objects) (op : Method) :=
  if op = .authorize then o.long else shortSymbol (name op)
variable {m : Type → Type} [Monad m] [LawfulMonad m]
def eval (s : Source m) : m Unit := do
  match ← s.read with
  | none => s.missing
  | some t => s.invoke t
def outer (i : Image) (h : Host m) (g : Calls m) : Local m
  | ([],[20],1),args => play (layer h (base i.shared h g)) (frame i.shared i.aux 22 args) .ready
  | _,_ => h.invalid
-- Retain the logical target from the fetch through dispatch. Distinct
-- invocations need not assign the same handle to an address.
structure Target (s : Source m) (h : Host m) (o : Objects) : Prop where
  empty : ∀ st, h.call vector [] st = pure (o.empty,st)
  build : h.call push [o.empty,key] .ready = pure (o.keyVec,.ready)
  read : h.call hasKey [o.keyVec,2] .ready =
    (do let v ← s.read; pure (v.isSome.toNat,(v.map RemovalRuntime.Cache.addr).getD .ready))
  fetch : ∀ t, h.call WasmStorage.fetch [o.keyVec,2] (.addr t) = pure (o.address t,.addr t)
  tag : ∀ t, o.address t &&& 255 = 77
  fail : h.call MemberFrames.fail [MemberFrames.errorWord 109] .ready = (do s.missing; pure (2,.ready))
structure Laws (s : Source m) (h : Host m) (o : Objects) (op : Method) (a b : Nat) : Prop
    extends Target s h o where
  label : op = .authorize → ∀ t, h.call CountFrames.fromBytes [pack 0,pack 14] (.addr t) =
    pure (o.long,.addr t)
  first : ∀ t, h.call push [o.empty,a] (.addr t) = pure (o.first,.addr t)
  second : ∀ t, h.call push [o.first,b] (.addr t) = pure (o.args,.addr t)
  invoke : ∀ t, h.call invokeFn [o.address t,symbol o op,o.args] (.addr t) =
    (do s.invoke t; pure (2,.ready))
variable {s : Source m} {h : Host m} {o : Objects} {op : Method} {a b x : Nat} {i : Image}
theorem send_eq (c : Laws s h o op a b) (f : Local m) (t : String) :
    play (layer h f) (send op a b (o.address t)) (.addr t) = (do s.invoke t; pure 2) := by
  have sentEq : play (layer h f) (sent (o.address t) (symbol o op) a b) (.addr t) =
      (do s.invoke t; pure 2) := by
    simp only [sent,play,host h f vector (by decide),host h f push (by decide),
      host h f invokeFn (by decide),c.empty,c.first,c.second,c.invoke,pure_bind,bind_assoc,↓reduceIte]
  rw [send]
  unfold symbol at sentEq
  split
  · rename_i eq
    rw [ite_eq_left eq] at sentEq
    rw [play,host h f CountFrames.fromBytes (by decide),c.label eq,pure_bind]
    exact sentEq
  · rename_i eq
    rw [ite_eq_right eq] at sentEq
    exact sentEq
theorem target_eq (c : Target s h o) (f : Local m) (j : Nat) (next : Nat → Trace)
    (sent : ∀ t, play (layer h f) (next (o.address t)) (.addr t) = (do s.invoke t; pure 2))
    (stop : ∀ k t : Unit → m Nat, (s.missing >>= k) = (s.missing >>= t)) :
    play (layer h f) (required j next) .ready = (do eval s; pure 2) := by
  simp only [required,RequiredRead.requests,play,host h f vector (by decide),host h f push (by decide),
    host h f hasKey (by decide),c.empty,c.build,c.read,pure_bind,bind_assoc,eval]
  apply congrArg (Bind.bind _)
  funext v
  cases v with
  | none =>
    simp only [Option.isSome_none,Bool.toNat_false,Nat.zero_mod,↓reduceIte,Option.map_none,
      Option.getD_none,TransferBranches.abort,play,host h f MemberFrames.fail (by decide),
      c.fail,bind_assoc,pure_bind]
    exact stop _ _
  | some t =>
    simp only [Option.isSome_some,Bool.toNat_true,show (1:Nat)%2^32 ≠ 0 by decide,↓reduceIte,
      Option.map_some,Option.getD_some,play,host h f fetch (by decide),c.fetch,pure_bind,c.tag,sent]
theorem agreement {g : Calls m} (c : Laws s h o op a b) (r : Runs i op a b x)
    (manager : ListedWrite.Source m)
    (fail : h.call MemberFrames.fail [MemberFrames.errorWord 2000] .ready = (do manager.deny; pure (2,.ready)))
    (auth : h.call CheckedAdmin.auth [x] .ready = (do manager.auth; pure (2,.ready)))
    (nested : g.rank x ManagerUpgrade.role = (do return CheckedRank.encode (← manager.rank)))
    (deny : ∀ k t : Unit → m Nat, (manager.deny >>= k) = (manager.deny >>= t))
    (stop : ∀ k t : Unit → m Nat, (s.missing >>= k) = (s.missing >>= t)) :
    play (layer h (outer i h g)) (frame i.shared i.main 66 [a,b,x]) .ready =
      (do authorize manager; eval s; pure 2) := by
  let f := outer i h g
  have guardEq : f gate [x] = (do authorize manager; pure 2) := by
    change play (layer h (base i.shared h g)) (frame i.shared i.aux 22 [x]) .ready = _
    rw [r.auth,ListedWrite.manager_eq i.shared manager fail auth nested deny]
  change play (layer h f) _ _ = _
  rw [r.main,requests,privateCall _ _ _ rfl,guardEq]
  simp only [bind_assoc,pure_bind,target_eq c.toTarget f (slot op) (send op a b) (send_eq c f) stop]
theorem ends (r : Runs i op a b x) :
    RankFrames.Ends (frame i.shared i.main 66 [a,b,x]) ∧ RankFrames.Ends (frame i.shared i.aux 22 [x]) := by
  rw [r.main,r.auth]
  constructor
  · refine .request fun _ _ => .request fun _ _ => .request fun _ _ => RequiredRead.ends _ _ _ ?_
    intro t
    have done (fn : Nat) : RankFrames.Ends (sent t fn a b) := by
      refine .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ => ?_
      split
      · exact .result
      · exact .trap
    unfold send
    split
    · exact .request fun fn _ => done fn
    · exact done _
  · refine .request fun _ _ => ?_
    split
    · exact .request fun _ _ => .trap
    · exact .request fun _ _ => .result
end AssetCall
