import RegistryWrite
namespace RegistryWrite
open WasmExecution RemovalRuntime
open RemovalImage (frame)
open ListedWrite (gate guarded authorize)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {m : Type → Type} [Monad m] [LawfulMonad m]
def outer (i : Image) (h : Host m) (g : Calls m) : Local m
  | ([],[20],1),args => play (layer h (base i.shared h g)) (frame i.shared i.auth 22 args) .ready
  | fn,args => base i.shared h g fn args
variable {i : Image} {a b x : Nat} {h : Host m} {g : Calls m}
theorem agreement (r : Runs i a b x) (s : ListedWrite.Source m) (save : m Unit)
    (fail : h.call MemberFrames.fail [MemberFrames.errorWord 2000] .ready = (do s.deny; pure (2,.ready)))
    (auth : h.call CheckedAdmin.auth [x] .ready = (do s.auth; pure (2,.ready)))
    (rank : g.rank x ManagerUpgrade.role = (do return CheckedRank.encode (← s.rank)))
    (stop : ∀ k t : Unit → m Nat, (s.deny >>= k) = (s.deny >>= t))
    (bound : a < 2^64) (v : Nat) (vector : g.vector [key,a] = pure v)
    (put : h.call SetterFrames.write [v,b,1] .ready = (do save; pure (2,.ready))) :
    play (layer h (outer i h g)) (main i a b x) .ready = (do authorize s; save; pure 2) := by
  let f := outer i h g
  have gateEq : f gate [x] = (do authorize s; pure 2) := by
    change play (layer h (base i.shared h g)) (frame i.shared i.auth 22 [x]) .ready = _
    rw [r.auth,ListedWrite.manager_eq i.shared s fail auth rank stop]
  have build : f IndexedFrames.pair [key,a] = pure v := by
    have bounds : ∀ j, j < 2 → CheckedRole.localArgs [key,a] j < 2^64 := by
      intro j hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · exact show key < 2^64 by decide
      · exact bound
    obtain ⟨out,exec,words,_⟩ := WasmKeyMemory.checked r.valid _ (fun _ => 0) bounds
    change keyCall h g i.shared.pair [key,a] = _
    simp only [keyCall,exec,List.length_cons,List.length_nil,true_and,↓reduceIte,words]
    exact vector
  change play (layer h f) _ _ = _
  rw [r.entry,requests,privateCall _ _ _ rfl,gateEq]
  simp only [stored,IndexedFrames.withKey,privateCall h f IndexedFrames.pair rfl,build,pure_bind,
    play,host h f SetterFrames.write (by decide),put,bind_assoc]
theorem ends (r : Runs i a b x) :
    RankFrames.Ends (main i a b x) ∧ RankFrames.Ends (frame i.shared i.auth 22 [x]) ∧
    ∀ j body, i.extra = some (j,body) → RankFrames.Ends (frame i.shared body 10 [a,b]) := by
  rw [r.entry,r.auth]
  refine ⟨.request fun _ _ => .request fun _ _ => .request fun _ _ => .result,
    .request fun _ _ => ?_,?_⟩
  · split
    · exact .request fun _ _ => .trap
    · exact .request fun _ _ => .result
  · intro j body e
    rw [r.aux j body e]
    exact .request fun _ _ => .request fun _ _ => .result
end RegistryWrite
