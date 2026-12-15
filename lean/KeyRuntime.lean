import KeyUpdate
namespace KeyUpdate
open WasmExecution WasmStorage
open RemovalRuntime (Host Cache Calls Local layer base host privateCall keyCall)
open RemovalImage (frame)
open WasmExpr (pack U)
open FixedRead (key)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

abbrev Value := List UInt8
structure Source (m : Type → Type) where
  rank : m (Option U)
  auth : m Unit
  fail : Nat → m Unit
  get : m (Option Value)
  check : m Nat
  write : m Unit
  emit : Value → m Unit
  malformed : m Nat

variable {m : Type → Type} [Monad m] [LawfulMonad m]
def authorize (s : Source m) : m Unit := do
  if !(← s.rank).isSome then s.fail 2000 else s.auth
def commit (s : Source m) (old : Value) : m Nat := do
  let _ ← s.check
  s.write
  s.emit old
  pure 2
def afterRead (s : Source m) (rot : Bool) : Option Value → m Nat
  | none => if rot then do s.fail 3301; pure 2 else commit s []
  | some old => if rot then
      if old.length = 64 then commit s old else s.malformed
    else do s.fail 3300; pure 2
def eval (s : Source m) (rot : Bool) : m Nat := do
  authorize s
  s.get >>= afterRead s rot
def outer (i : Image) (h : Host m) (g : Calls m) (validator : ExportSlice.Leaf) : Local m
  | ([],[20],1), args => play (layer h (base i.shared h g)) (frame i.shared i.auth 22 args) .ready
  | ([],[22],1), [w] => play h (PointSource.trace validator w) .ready
  | fn,args => base i.shared h g fn args

structure Objects where
  vec : Nat
  blank : Nat
  label : Nat
  first : Nat
  topics : Nat
  empty : Nat
  old : Value → Nat
  firstField : Nat
  data : Nat
def stage (rot : Bool) (old : Value) : Cache := if rot then .bytes old else .ready
def cached (rot : Bool) (hit : Option Value) := (hit.map (stage rot)).getD .ready
structure Laws (s : Source m) (h : Host m) (g : Calls m) (o : Objects)
    (rot : Bool) (a w x ptr : Nat) : Prop where
  length : h.call ManagerUpgrade.len [w] .ready = pure (pack 64,.ready)
  auth : h.call CheckedAdmin.auth [x] .ready = (do s.auth; pure (2,.ready))
  fail : ∀ n, n ∈ [2000,3300,3301] →
    h.call MemberFrames.fail [MemberFrames.errorWord n] .ready = (do s.fail n; pure (2,.ready))
  vector : g.vector [key,pack a] = pure o.vec
  probe : h.call hasKey [o.vec,1] .ready =
    (do let v ← s.get; pure (v.isSome.toNat,cached rot v))
  get : ∀ old, rot = true → h.call fetch [o.vec,1] (.bytes old) = pure (o.old old,.bytes old)
  size : ∀ old, rot = true → h.call ManagerUpgrade.len [o.old old] (.bytes old) =
    pure (pack old.length,.bytes old)
  trap : h.trap = s.malformed
  write : ∀ st, h.call SetterFrames.write [o.vec,w,1] st = (do s.write; pure (2,st))
  empty : ∀ st, h.call CheckedView.vector [] st = pure (o.blank,st)
  label : ∀ st, h.call CountFrames.fromBytes [pack ptr,pack (topic rot).length] st = pure (o.label,st)
  first : ∀ st, h.call CheckedView.push [o.blank,o.label] st = pure (o.first,st)
  topics : ∀ st, h.call CheckedView.push [o.first,pack a] st = pure (o.topics,st)
  map : ∀ st, h.call MemberFrames.newMap [] st = pure (o.empty,st)
  oldField : ∀ old, rot = true → h.call MemberFrames.insert [o.empty,oldKey,o.old old] (.bytes old) =
    pure (o.firstField,.bytes old)
  newField : ∀ st, h.call MemberFrames.insert [if rot then o.firstField else o.empty,field rot,w] st =
    pure (o.data,st)
  event : ∀ old, (rot = false → old = []) →
    h.call SetterFrames.event [o.topics,o.data] (stage rot old) = (do s.emit old; pure (2,.ready))

variable {s : Source m} {h : Host m} {g : Calls m} {o : Objects} {i : Image}
  {rot : Bool} {a w x : Nat} {leaf : ExportSlice.Leaf}
def Stops (s : Source m) := ∀ n, n ∈ [2000,3300,3301] →
  ∀ k t : Unit → m Nat, (s.fail n >>= k) = (s.fail n >>= t)
theorem error (c : Laws s h g o rot a w x i.ptr) (stop : Stops s) (f : Local m) (n : Nat)
    (hn : n ∈ [2000,3300,3301]) :
    play (layer h f) (TransferBranches.abort n) .ready = (do s.fail n; pure 2) := by
  simp only [TransferBranches.abort,play,host h f MemberFrames.fail (by decide),
    c.fail n hn,bind_assoc,pure_bind]
  exact stop n hn _ _
theorem auth_eq (c : Laws s h g o rot a w x i.ptr)
    (nested : g.rank x ManagerUpgrade.role = (do return CheckedRank.encode (← s.rank)))
    (stop : Stops s) :
    play (layer h (base i.shared h g)) (ListedWrite.guarded x) .ready = (do authorize s; pure 2) := by
  let f := base i.shared h g
  change play (layer h f) _ _ = _
  rw [ListedWrite.guarded,privateCall _ _ _ rfl,
    show f RemovalEffects.rank [x,ManagerUpgrade.role] = g.rank x ManagerUpgrade.role from rfl,nested]
  simp only [authorize,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext v
  cases v with
  | none => exact error c stop f 2000 (by decide)
  | some n =>
    simp only [show CheckedRank.encode (some n) ≠ 2 from CheckedRank.present_not_void n,
      Option.isSome_some,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,play,host h f CheckedAdmin.auth (by decide),c.auth,bind_assoc,pure_bind]

omit [LawfulMonad m] in
theorem build (c : Laws s h g o rot a w x i.ptr) (r : Runs i rot a w x) (bound : a < 2^32) :
    keyCall h g i.shared.pair [key,pack a] = pure o.vec := by
  have fits : ∀ j, j < 2 → CheckedRole.localArgs [key,pack a] j < 2^64 := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact show key < 2^64 by decide
    · change pack a < 2^64
      unfold pack
      omega
  obtain ⟨out,exec,words,_⟩ := WasmKeyMemory.checked r.valid _ (fun _ => 0) fits
  simp only [keyCall,exec,List.length_cons,List.length_nil,true_and,↓reduceIte,words]
  exact c.vector
theorem event_eq (c : Laws s h g o rot a w x i.ptr) (f : Local m)
    (old : Value) (ok : rot = false → old = []) :
    play (layer h f) (emitted rot i.ptr (pack a) w (if rot then o.old old else 0))
      (stage rot old) = (do s.emit old; pure 2) := by
  have event := c.event old ok
  have fieldEq := c.newField
  simp only [emitted,RenounceFrames.vec,play,host h f CheckedView.vector (by decide),
    host h f CountFrames.fromBytes (by decide),host h f CheckedView.push (by decide),
    host h f MemberFrames.newMap (by decide),c.empty,c.label,c.first,c.topics,c.map,pure_bind]
  cases rot
  · simp only [record,Bool.false_eq_true,↓reduceIte] at fieldEq ⊢
    simp only [play,host h f MemberFrames.insert (by decide),host h f SetterFrames.event (by decide),
      fieldEq,event,pure_bind,bind_assoc]
  · simp only [record,↓reduceIte,stage] at fieldEq event ⊢
    simp only [play,host h f MemberFrames.insert (by decide),host h f SetterFrames.event (by decide),
      c.oldField old rfl,fieldEq,event,pure_bind,bind_assoc]

theorem save_eq (c : Laws s h g o rot a w x i.ptr) (r : Runs i rot a w x)
    (bound : a < 2^32) (point : play h (PointSource.trace leaf w) .ready = s.check)
    (old : Value) (ok : rot = false → old = []) :
    play (layer h (outer i h g leaf)) (save rot i.ptr (pack a) w (if rot then o.old old else 0))
      (stage rot old) = commit s old := by
  let f := outer i h g leaf
  have valid : (layer h f).call validate [w] (stage rot old) =
      (do return (← s.check,stage rot old)) := by
    rw [← point]; rfl
  have pair : (layer h f).call IndexedFrames.pair [key,pack a] (stage rot old) =
      pure (o.vec,stage rot old) := by
    change (do return (← keyCall h g i.shared.pair [key,pack a],stage rot old)) = _
    rw [build c r bound,pure_bind]
  change play (layer h f) _ _ = _
  simp only [save,IndexedFrames.withKey,play,valid,pair,host h f SetterFrames.write (by decide),
    c.write,bind_assoc,pure_bind,event_eq c f old ok,commit]

theorem agreement (c : Laws s h g o rot a w x i.ptr) (r : Runs i rot a w x)
    (bound : a < 2^32) (point : play h (PointSource.trace leaf w) .ready = s.check)
    (nested : g.rank x ManagerUpgrade.role = (do return CheckedRank.encode (← s.rank)))
    (stop : Stops s) :
    play (layer h (outer i h g leaf)) (frame i.shared i.main 70 [pack a,w,x]) .ready =
      eval s rot := by
  let f := outer i h g leaf
  have auth : f ListedWrite.gate [x] = (do authorize s; pure 2) := by
    change play (layer h (base i.shared h g)) (frame i.shared i.auth 22 [x]) .ready = _
    rw [r.guard,auth_eq c nested stop]
  change play (layer h f) _ _ = _
  rw [r.main,requests,play,host h f ManagerUpgrade.len (by decide),c.length,pure_bind]
  simp only [↓reduceIte,privateCall h f ListedWrite.gate rfl,auth,eval,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext _
  rw [IndexedFrames.withKey,privateCall _ _ _ rfl,
    show f IndexedFrames.pair [key,pack a] = pure o.vec from build c r bound,pure_bind,
    play,host h f hasKey (by decide),c.probe]
  simp only [bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext hit
  cases rot <;> cases hit with
  | none =>
    first
    | exact save_eq c r bound point [] (fun _ => rfl)
    | exact error c stop f 3301 (by decide)
  | some old =>
    first
    | exact error c stop f 3300 (by decide)
    | have size : pack old.length = pack 64 ↔ old.length = 64 := by unfold pack; omega
      simp only [proceed,afterRead,Option.isSome_some,Bool.toNat_true,cached,Option.map_some,
        Option.getD_some,stage,↓reduceIte,show ¬(1:Nat)%2^32 = 0 by decide,play,
        host h f fetch (by decide),c.get old rfl,host h f ManagerUpgrade.len (by decide),
        c.size old rfl,pure_bind,size]
      split
      · exact save_eq c r bound point old (by simp)
      · exact c.trap
theorem saved (rot : Bool) (ptr a w old : Nat) : RankFrames.Ends (save rot ptr a w old) := by
  refine .request fun _ _ => .request fun _ _ => .request fun _ _ =>
    .request fun _ _ => .request fun _ _ => .request fun _ _ =>
    .request fun _ _ => .request fun _ _ => ?_
  cases rot
  · exact .request fun _ _ => .request fun _ _ => .result
  · exact .request fun _ _ => .request fun _ _ => .request fun _ _ => .result
theorem ends (r : Runs i rot a w x) :
    RankFrames.Ends (frame i.shared i.main 70 [pack a,w,x]) ∧
    RankFrames.Ends (frame i.shared i.auth 22 [x]) := by
  rw [r.main,r.guard]
  refine ⟨.request fun _ _ => ?_,.request fun _ _ => ?_⟩
  · split
    · refine .request fun _ _ => .request fun _ _ => .request fun _ _ => ?_
      unfold proceed
      split
      · split
        · exact .request fun _ _ => .trap
        refine .request fun _ _ => .request fun _ _ => ?_
        split
        · exact saved _ _ _ _ _
        · exact .trap
      · split
        · exact saved _ _ _ _ _
        · exact .request fun _ _ => .trap
    · exact .trap
  · split
    · exact .request fun _ _ => .trap
    · exact .request fun _ _ => .result
end KeyUpdate
