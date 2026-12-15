import RemovalAgreement
namespace RemovalRuntime
open WasmExecution WasmStorage RemovalEffects RemovalCallers
open RemovalImage (Image Runs frame)
open CheckedRemoval (Source)
open CheckedAdmin (auth)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {m : Type → Type} [Monad m] [LawfulMonad m] {s : Source m}
  {h : Host m} {g : Calls m} {o : Objects} {i : Image}

theorem fallback (c : Laws s h g o i.data) (stop : Stops s) (f : Local m) (who : String)
    (hc : o.account who = who) :
    play (layer h f) (admin (o.addr who)) .ready = (do CheckedRemoval.fallback s who; pure 2) := by
  have probeLaw := c.probe
  have readLaw := c.admin
  have getLaw := c.chief
  unfold adminKey at probeLaw readLaw getLaw
  simp only [admin,probe,AcceptFrames.chief,play,host h f CheckedView.vector (by decide),
    host h f CheckedView.push (by decide),host h f hasKey (by decide),c.empty,c.push,
    List.nil_append,probeLaw,CheckedRemoval.fallback,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext b
  cases b with
  | false => exact error c stop f 2000 (by decide)
  | true =>
    simp only [Bool.toNat_true,show 1%2^32 ≠ 0 by decide,↓reduceIte,play,
      host h f CheckedView.vector (by decide),host h f CheckedView.push (by decide),
      host h f hasKey (by decide),c.empty,c.push,List.nil_append,readLaw,pure_bind,bind_assoc]
    apply congrArg (Bind.bind _)
    funext hit
    cases hit with
    | none => exact c.trap
    | some a =>
      obtain ⟨w,eq,cmp⟩ := c.cmp who a hc
      simp only [Option.isSome_some,Bool.toNat_true,Option.map_some,Option.getD_some,
        show 1%2^32 ≠ 0 by decide,↓reduceIte,play,host h f fetch (by decide),getLaw,
        pure_bind,(c.addr a).1,host h f TransferBranches.cmp (by decide),cmp,eq,beq_iff_eq]
      split
      · simp [play]
      · exact error c stop f 2000 (by decide)

theorem authorized (c : Laws s h g o i.data) (ok : Runs i) (sib : Siblings s g o)
    (stop : Stops s) (who r : String) (hc : o.account who = who) :
    outer i h g authorize [o.addr who,o.sym r] = (do CheckedRemoval.gate s who r; pure 2) := by
  change play (layer h (base i h g)) (frame i i.gate _ _) .ready = _
  rw [ok.gate,RemovalCallers.requests,play,host h _ auth (by decide),c.auth]
  simp only [CheckedRemoval.gate,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext _
  rw [privateCall _ _ _ rfl,show base i h g manager [o.sym r] = _ from sib.manager r]
  simp only [bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext hit
  cases hit with
  | none => exact fallback c stop _ who hc
  | some role =>
    have ne : o.sym role ≠ 2 := by
      intro eq
      have tag := (c.sym role).1
      rw [eq] at tag
      exact absurd tag (by unfold IndexedFrames.symbol; decide)
    simp only [Option.map_some,Option.getD_some,ne,↓reduceIte,bind_assoc]
    rw [privateCall _ _ _ rfl,show base i h g rank [o.addr who,o.sym role] = _ from sib.rank who role]
    simp only [bind_assoc,pure_bind]
    apply congrArg (Bind.bind _)
    funext v
    cases v with
    | none => exact fallback c stop _ who hc
    | some j =>
      simp only [show CheckedRank.encode (some j) ≠ 2 from CheckedRank.present_not_void j,
        Option.isSome_some,↓reduceIte,play,pure_bind]

def execute (i : Image) (h : Host m) (g : Calls m) (own : Bool) (a r who : Nat) :=
  play (layer h (outer i h g)) (if own then frame i i.selfCode 27 [r,who]
    else frame i i.main 34 [a,r,who]) .ready

theorem composed (c : Laws s h g o i.data) (ok : Runs i) (sib : Siblings s g o)
    (stop : Stops s) (own : Bool) (a r who : String) (hr : o.role r = r)
    (hc : o.account who = who) :
    execute i h g own (o.addr a) (o.sym r) (o.addr who) =
      (do CheckedRemoval.eval s (CheckedRemoval.reviewed own) a r who; pure 2) := by
  cases own with
  | false =>
    change play (layer h (outer i h g)) (frame i i.main 34 _) .ready =
      (do (do CheckedRemoval.gate s who r; CheckedRemoval.remove s a r who); pure 2)
    rw [ok.main _ _ _ (c.addr a).1 (c.sym r).1 (c.addr who).1,other,privateCall _ _ _ rfl,
      authorized c ok sib stop who r hc,bind_assoc]
    simp only [pure_bind,tail,privateCall h (outer i h g) revoke rfl,shared c ok sib stop a r who hr,
      play,bind_assoc]
  | true =>
    change play (layer h (outer i h g)) (frame i i.selfCode 27 _) .ready =
      (do (do s.auth who; CheckedRemoval.remove s who r who); pure 2)
    rw [ok.selfCall _ _ (c.sym r).1 (c.addr who).1,RemovalCallers.self,play,host h _ auth (by decide),
      c.auth,bind_assoc]
    simp only [pure_bind,tail,privateCall h (outer i h g) revoke rfl,shared c ok sib stop who r who hr,
      bind_assoc]
    rfl

theorem gate_done (who r : Nat) : RankFrames.Ends (RemovalCallers.requests who r) := by
  have err : RankFrames.Ends denied := .request fun _ _ => .trap
  have fallbackDone : RankFrames.Ends (admin who) := by
    unfold admin probe AcceptFrames.chief
    iterate 3 (apply Terminates.request; intro _ _)
    split
    · exact err
    iterate 3 (apply Terminates.request; intro _ _)
    split
    · exact .trap
    apply Terminates.request
    intro a _
    split
    · apply Terminates.request
      intro w _
      split
      · exact .result
      · exact err
    · exact .trap
  unfold RemovalCallers.requests
  iterate 2 (apply Terminates.request; intro _ _)
  split
  · exact fallbackDone
  apply Terminates.request
  intro x _
  split
  · exact fallbackDone
  · exact .result
end RemovalRuntime
