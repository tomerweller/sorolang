import IdBatch
namespace IdBatch
open WasmExecution RemovalRuntime
open WasmExpr (pack)
open EmptySeeds (lengthFn itemFn)
open MemberFrames (newMap insert fail errorWord)
open RenounceFrames (lookup)
open ListedWrite (gate)
open RankFrames (Ends)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
variable {i : Image}
theorem cb_ends (l : Links i) (b y j : Nat) : Ends (callback i b y j) := by
  rw [callback_run l]
  refine .request fun _ _ => ?_
  split
  · refine .request fun _ _ => ?_
    split
    · refine .request fun _ _ => ?_
      split
      · exact .request fun _ _ => .result
      · exact .trap
    · exact .trap
  · exact .trap
variable {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
def outer (i : Image) (h : Host m) (g : Calls m) (read : Nat → m Nat) : Local m
  | ([],[81],3),[b,y,j] =>
    play (layer h (IdPreset.outer i.single h g read)) (callback i b y j) .ready
  | fn,args => IdPreset.outer i.single h g read fn args
def changes (change : α → Nat → m Unit) : List α → Nat → m Unit
  | [],_ => pure ()
  | y::ys,j => do change y j; changes change ys (j+1)
theorem fold_eq (change : α → Nat → m Unit) (cb : β → α → Int → m β) (batch : β)
    (eq : ∀ y (j : Nat), cb batch y j = (do change y j; pure batch))
    (ys : List α) (j : Nat) :
    (ys.zipIdx j).foldlM (fun t p => cb t p.1 p.2) batch =
      (do changes change ys j; pure batch) := by
  induction ys generalizing j with
  | nil => simp [changes]
  | cons y ys ih =>
    rw [List.zipIdx_cons,List.foldlM_cons,eq,changes]
    simp only [bind_assoc,pure_bind,ih]
variable {h : Host m} {g : Calls m} {read : Nat → m Nat}
  {a b v ns x : Nat} {change : α → Nat → m Unit} {word : α → Nat}
theorem callback_eq (l : Links i) (y j w : Nat) (update : m Unit)
    (tokenRead : h.call lookup [b,token] .ready = pure (a,.ready)) (ha : a &&& 255 = 77)
    (vectorRead : h.call lookup [b,balances] .ready = pure (ns,.ready)) (hn : ns &&& 255 = 75)
    (item : h.call itemFn [ns,pack j] .ready = pure (w,.ready)) (hw : EmptyHook.tagged w)
    (preset : IdPreset.outer i.single h g read IdPreset.preset [a,y,w] =
      (do update; pure 2)) :
    outer i h g read step [b,y,pack j] = (do update; pure b) := by
  let f := IdPreset.outer i.single h g read
  change play (layer h f) (callback i b y (pack j)) .ready = _
  unfold EmptyHook.tagged at hw
  simp only [callback_run l,applied,play,host h f lookup (by decide),tokenRead,vectorRead,
    host h f itemFn (by decide),item,pure_bind,ha,hn,hw,↓reduceIte]
  simp only [layer,show IdPreset.preset.1 = [] from rfl,↓reduceIte,f,preset,bind_assoc,pure_bind]
theorem walk_eq (ys : List α) (j : Nat)
    (get : ∀ k y, ys[k]? = some y → h.call itemFn [v,pack (j+k)] .ready = pure (word y,.ready))
    (cb : ∀ k y, ys[k]? = some y → word y &&& 255 = 77 ∧
      outer i h g read step [b,word y,pack (j+k)] = (do change y (j+k); pure b)) :
    play (layer h (outer i h g read)) (AddressFold.walk step v ys.length j b) .ready =
      (do changes change ys j; pure 2) := by
  induction ys generalizing j with
  | nil => simp [AddressFold.walk,changes,play]
  | cons y ys ih =>
    have next := ih (j+1) (fun k z hz => by
      rw [show j+1+k = j+(k+1) by omega]
      exact get (k+1) z hz) (fun k z hz => by
      rw [show j+1+k = j+(k+1) by omega]
      exact cb (k+1) z hz)
    obtain ⟨tag,eq⟩ := cb 0 y rfl
    have first := get 0 y rfl
    rw [Nat.add_zero] at first eq
    rw [List.length_cons,AddressFold.walk,play,host _ _ itemFn (by decide),first]
    simp only [pure_bind,tag,↓reduceIte,privateCall _ _ step rfl,eq,bind_assoc,next,changes]
structure Seed (h : Host m) (a ns b : Nat) : Prop where
  build : ∃ e t, h.call newMap [] .ready = pure (e,.ready) ∧
    h.call insert [e,token,a] .ready = pure (t,.ready) ∧
    h.call insert [t,balances,ns] .ready = pure (b,.ready)
  tokenRead : h.call lookup [b,token] .ready = pure (a,.ready)
  vectorRead : h.call lookup [b,balances] .ready = pure (ns,.ready)
theorem agreement (l : Links i) (ha : a &&& 255 = 77) (hv : v &&& 255 = 75)
    (hn : ns &&& 255 = 75) (hx : x &&& 255 = 77)
    (ys : List α) (n : Nat) (bound : ys.length < 2^32)
    (auth mismatch : m Unit) (gateEq : outer i h g read gate [x] = (do auth; pure 2))
    (len : h.call lengthFn [v] .ready = pure (pack ys.length,.ready))
    (size : h.call lengthFn [ns] .ready = pure (pack n,.ready))
    (bad : h.call fail [errorWord 397] .ready = (do mismatch; pure (2,.ready)))
    (halt : ∀ k t : Unit → m Nat, (mismatch >>= k) = (mismatch >>= t))
    (seed : ys.length = n → Seed h a ns b)
    (get : ys.length = n → ∀ k y, ys[k]? = some y → h.call itemFn [v,pack k] .ready = pure (word y,.ready))
    (cb : ys.length = n → ∀ k y, ys[k]? = some y → word y &&& 255 = 77 ∧
      outer i h g read step [b,word y,pack k] = (do change y k; pure b)) :
    play (layer h (outer i h g read)) (trace i a v ns x ys.length) .ready =
      (do auth; (if ys.length = n then changes change ys 0 else mismatch); pure 2) := by
  obtain ⟨k,run,rest⟩ := sound l a v ns x ys.length ha hv hn hx bound
  rw [run,requests,privateCall _ _ _ rfl,gateEq]
  simp only [bind_assoc,pure_bind,play,host _ _ lengthFn (by decide),len,size]
  have same : pack ys.length = pack n ↔ ys.length = n := by unfold pack; omega
  simp only [same]
  by_cases eq : ys.length = n
  · obtain ⟨e,t,empty,first,second⟩ := (seed eq).build
    have walk := walk_eq (h := h) (i := i) (g := g) (read := read) (word := word)
      (v := v) (b := b) (change := change) ys 0 (by simpa using get eq) (by simpa using cb eq)
    simp only [eq,↓reduceIte,seeded,play,host _ _ newMap (by decide),host _ _ insert (by decide),
      host _ _ lengthFn (by decide),empty,first,second,len,pure_bind]
    rw [← eq,rest,walk]
  · simp only [eq,↓reduceIte,Nonnegative.denied,play,host _ _ fail (by decide),bad,bind_assoc,pure_bind]
    apply congrArg (Bind.bind _)
    funext _
    exact halt _ _
end IdBatch
