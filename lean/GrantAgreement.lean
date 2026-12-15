import GrantRuntime
namespace GrantRuntime
open WasmExecution WasmStorage GrantFrames
open WasmExpr (U pack)
open GrantImage (Image Runs data)
open RemovalImage (frame)
open RemovalRuntime (Objects Siblings Calls Host Local layer privateCall host)
open CheckedRemoval (Source)
open CheckedGrant (Effects)
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {m : Type → Type} [Monad m] [LawfulMonad m]
  {i : Image} {h : Host m} {s : Source m} {e : Effects m} {g : Calls m} {o : Objects}
theorem started (c : Laws s e h g o i) (ok : Runs i) (sib : Siblings s g o)
    (stop : Stops s e) (err : Overflow h e) (a r who : String) (hr : o.role r = r) (n : U) :
    play (layer h (inner i h g)) (GrantAppend.started i.shared.p.build i.q.add (data i)
      (o.addr a) (o.sym r) (o.addr who) (pack n.val)) .ready =
      (do CheckedGrant.start s e a r who n; pure 2) := by
  rw [GrantAppend.started,CheckedGrant.start]
  have eq : pack n.val = 4 ↔ n.val = 0 := by unfold pack; omega
  simp only [eq]
  split
  · rw [privateCall _ _ _ rfl,group c ok sib stop r hr]
    simp only [bind_assoc,pure_bind,inserted c ok stop err]
  · exact inserted c ok stop err a r who n

theorem appended (c : Laws s e h g o i) (ok : Runs i) (sib : Siblings s g o)
    (stop : Stops s e) (err : Overflow h e) (a r who : String) (hr : o.role r = r) :
    middle i h g appendMember [o.addr a,o.sym r,o.addr who] =
      (do CheckedGrant.append s e a r who; pure 2) := by
  change play (layer h (inner i h g)) (frame i.shared i.appendBody _ _) .ready = _
  rw [ok.append,GrantAppend.requests,show (data i).members = i.shared.data.members from rfl,
    RemovalRuntime.size c.common ok.shared (keys i h g) r]
  simp only [play,host h (inner i h g) hasKey (by decide),c.common.size,CheckedGrant.append,
    bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext v
  cases v with
  | none =>
    simp only [Option.isSome_none,Bool.toNat_false,Option.map_none,Option.getD_none,
      show 0%2^32 = 0 by decide,↓reduceIte]
    simpa only [show pack (0 : U).val = 4 from rfl] using started c ok sib stop err a r who hr 0
  | some n =>
    simp only [Option.isSome_some,Bool.toNat_true,Option.map_some,Option.getD_some,
      show 1%2^32 ≠ 0 by decide,↓reduceIte,play,host h (inner i h g) fetch (by decide),
      c.common.getSize,pure_bind,show pack n.val % 2^32 = 4 by unfold pack; omega]
    exact started c ok sib stop err a r who hr n

omit [LawfulMonad m] in
theorem trap_irrelevant (s : Source m) (e : Effects m) (a r who : String) :
    CheckedGrant.append {s with trap := e.overflow} e a r who =
    CheckedGrant.append s e a r who := by
  have store (v : Option U) : CheckedGrant.store {s with trap := e.overflow} e a r who v =
      CheckedGrant.store s e a r who v := by cases v <;> rfl
  have grow (n : U) : CheckedGrant.grow {s with trap := e.overflow} e a r who n =
      CheckedGrant.grow s e a r who n := by rw [CheckedGrant.grow,store]; rfl
  simp only [CheckedGrant.append,CheckedGrant.start,CheckedGrant.group,CheckedGrant.insert,grow]

theorem granted (c : Laws s e h g o i) (ok : Runs i) (sib : Siblings s g o)
    (stop : Stops s e) (a r who : String) (hr : o.role r = r) :
    outer i h g (do e.overflow; pure 2) grant [o.addr a,o.sym r,o.addr who] =
      (do CheckedGrant.grant s e a r who; pure 2) := by
  let ah := arithmetic h (do e.overflow; pure 2)
  let st := {s with trap := e.overflow}
  have sib' : Siblings st g o := ⟨sib.rank,sib.manager,sib.groups⟩
  have stop' : Stops st e := ⟨stop.gate,stop.full,stop.overflow⟩
  change play (layer h (middle i ah g)) (frame i.shared i.grantBody 14 _) .ready = _
  rw [ok.grant,grantTrace,privateCall _ _ _ rfl,
    show middle i ah g RemovalEffects.rank [o.addr a,o.sym r] = _ from sib.rank a r]
  simp only [CheckedGrant.grant,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext v
  cases v with
  | none =>
    rw [ite_eq_left (show CheckedRank.encode none = 2 from rfl),privateCall _ _ _ rfl]
    have eq := appended (lift c) ok sib' stop' rfl a r who hr
    rw [trap_irrelevant] at eq
    rw [eq,bind_assoc]
    simp [play]
  | some n =>
    simp only [show CheckedRank.encode (some n) ≠ 2 from CheckedRank.present_not_void n,
      Option.isSome_some,↓reduceIte,play,pure_bind]

theorem composed (c : Laws s e h g o i) (ok : Runs i) (sib : Siblings s g o)
    (stop : Stops s e) (a r who : String) (hr : o.role r = r) (hc : o.account who = who) :
    execute i h g (do e.overflow; pure 2) (o.addr a) (o.sym r) (o.addr who) =
      (do CheckedGrant.eval s e CheckedGrant.reviewed a r who; pure 2) := by
  let f := outer i h g (do e.overflow; pure 2)
  change play (layer h f) (frame i.shared i.main 34 _) .ready =
    (do (do CheckedRemoval.gate s who r; CheckedGrant.grant s e a r who); pure 2)
  rw [ok.entry _ _ _ (c.common.addr a).1 (c.common.sym r).1 (c.common.addr who).1,
    GrantFrames.entry,privateCall _ _ _ rfl,
    show f RemovalEffects.authorize [o.addr who,o.sym r] = _ from
      RemovalRuntime.authorized c.common ok.shared sib stop.gate who r hc,bind_assoc,bind_assoc]
  apply congrArg (Bind.bind _)
  funext _
  rw [pure_bind,privateCall _ _ _ rfl,show f grant [o.addr a,o.sym r,o.addr who] = _ from
    granted c ok sib stop a r who hr,bind_assoc]
  simp [play]
end GrantRuntime
