import RemovalRuntime
namespace RemovalRuntime
open WasmExecution WasmDecode WasmStorage RemovalEffects
open WasmExpr (pack U shortSymbol)
open RemovalImage (Image Runs frame)
open CheckedRemoval (Source)
open CheckedView (push vector)
open MemberFrames (insert newMap)
open SetterFrames (write event)
open CountFrames (fromBytes)
open RenounceFrames (remove vec)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {m : Type → Type} [Monad m] [LawfulMonad m] {s : Source m}
  {h : Host m} {g : Calls m} {o : Objects} {i : Image}

def Keys (h : Host m) (f : Local m) (i : Image) (g : Calls m) : Prop :=
  (∀ xs, f IndexedFrames.pair xs = keyCall h g i.pair xs) ∧
  (∀ aux, i.triple = some aux → ∀ xs, f RankFrames.triple xs = keyCall h g aux xs)

omit [LawfulMonad m] in
theorem baseKeys (i : Image) (h : Host m) (g : Calls m) : Keys h (base i h g) i g :=
  ⟨fun _ => rfl,fun aux eq xs => by simp [base,RankFrames.triple,eq]⟩
omit [LawfulMonad m] in
theorem nestedKeys (i : Image) (h : Host m) (g : Calls m) : Keys h (nested i h g) i g :=
  ⟨fun _ => rfl,fun aux eq xs => by simp [nested,base,RankFrames.triple,eq]⟩

theorem privateCall (h : Host m) (f : Local m) (fn : Import) (mark : fn.1 = [])
    (args : List Nat) (k : Nat → Trace) :
    play (layer h f) (.request fn args k) .ready =
      (do let w ← f fn args; play (layer h f) (k w) .ready) := by
  rw [play]
  simp [layer,mark]

variable {f : Local m}
theorem pair (c : Laws s h g o i.data) (ok : Runs i) (keys : Keys h f i g)
    (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) (k : Nat → Trace) :
    play (layer h f) (IndexedFrames.withKey a b k) .ready =
      play (layer h f) (k (o.vec [a,b])) .ready := by
  have bound : ∀ j, j < [a,b].length → CheckedRole.localArgs [a,b] j < 2^64 := by
    intro j hj
    simp only [List.length_cons,List.length_nil] at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact ha
    · exact hb
  rw [IndexedFrames.withKey,privateCall _ _ _ rfl,keys.1,key_ok c i.pair [a,b] ok.pair bound,pure_bind]

theorem member (c : Laws s h g o i.data) (ok : Runs i) (keys : Keys h f i g)
    (r : String) (j : U) (k : Nat → Trace) :
    play (layer h f) (memberKey i.data.members (o.sym r) (pack j.val) k) .ready =
      play (layer h f) (k (memberKeyWord o r j)) .ready := by
  simp only [memberKey,MemberFrames.withRecord,play,host h f fromBytes (by decide),
    host h f newMap (by decide),host h f insert (by decide),c.members,c.blank,c.first,
    c.second r j,pure_bind]
  exact pair c ok keys _ _ (c.sym _).2 (c.bound r j) k

theorem size (c : Laws s h g o i.data) (ok : Runs i) (keys : Keys h f i g)
    (r : String) (k : Nat → Trace) :
    play (layer h f) (CountFrames.longKey i.data.members 17 (o.sym r) k) .ready =
      play (layer h f) (k (sizeKey o r)) .ready := by
  simp only [CountFrames.longKey,play,host h f fromBytes (by decide),c.sizes,pure_bind]
  exact pair c ok keys _ _ (c.sym _).2 (c.sym _).2 k

theorem rankWord (c : Laws s h g o i.data) (ok : Runs i) (keys : Keys h f i g)
    (a r : String) (k : Nat → Trace) :
    play (layer h f) (RankFrames.withKey i.p.build (o.addr a) (o.sym r) k) .ready =
      play (layer h f) (k (rankKey o a r)) .ready := by
  have valid := ok.triple
  generalize i.p.build = b at valid ⊢
  cases b with
  | pushes =>
    simp only [RankFrames.withKey,play,host h f vector (by decide),host h f push (by decide),
      c.empty,c.push,List.nil_append,List.cons_append,pure_bind,rankKey]
  | localKey =>
    cases eq : i.triple with
    | none => simp [eq,CheckedRank.Valid] at valid
    | some aux =>
      rw [eq] at valid
      let xs := [RankFrames.key,o.addr a,o.sym r]
      have bound : ∀ j, j < xs.length → CheckedRole.localArgs xs j < 2^64 := by
        intro j hj
        change j < 3 at hj
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
        · exact show RankFrames.key < 2^64 by decide
        · exact (c.addr a).2
        · exact (c.sym r).2
      rw [RankFrames.withKey,privateCall _ _ _ rfl,keys.2 aux eq,key_ok c aux xs valid bound,pure_bind]
      rfl

theorem moved (c : Laws s h g o i.data) (ok : Runs i) (r : String) (j n : U) :
    nested i h g move [o.sym r,pack j.val,pack n.val] =
      (do CheckedRemoval.move s r j n; pure 2) := by
  let f := base i h g
  have keys := baseKeys i h g
  change play (layer h f) (frame i i.moving _ _) .ready = _
  rw [ok.move,RemovalMove.requests,member c ok keys r n]
  simp only [play,host h (base i h g) hasKey (by decide),c.member,CheckedRemoval.move,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext v
  cases v with
  | none => exact c.trap
  | some a =>
    simp only [Option.isSome_some,Bool.toNat_true,Option.map_some,Option.getD_some,
      show 1%2^32 ≠ 0 by decide,↓reduceIte,play,host h (base i h g) fetch (by decide),c.getMember,
      pure_bind,(c.addr a).1,RemovalMove.replaced,bind_assoc]
    rw [member c ok keys r j]
    simp only [play,host h (base i h g) write (by decide),c.putMember,bind_assoc,pure_bind,
      rankWord c ok keys,c.putRank a r j]

theorem erased (c : Laws s h g o i.data) (ok : Runs i) (sib : Siblings s g o) (r : String)
    (hr : o.role r = r) :
    nested i h g erase [o.sym r] = (do CheckedRemoval.erase s r; pure 2) := by
  let f := base i h g
  change play (layer h f) (frame i i.erasing 26 _) .ready = _
  rw [ok.erase,RemovalErase.requests,privateCall _ _ _ rfl,
    show f roles [] = g.groups from rfl,sib.groups]
  simp only [CheckedRemoval.erase,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext xs
  simp only [play,host h f find (by decide),c.find _ r hr xs.property,pure_bind]
  cases e : xs.val.findIdx? (· == r) with
  | none => simp [play]
  | some n =>
    obtain ⟨lt,_⟩ := List.findIdx?_eq_some_iff_getElem.mp e
    have bound := Nat.lt_trans lt xs.property
    have put := c.putGroups
    unfold groupKey at put
    simp only [Option.map_some,Option.getD_some,show pack n ≠ 2 by unfold pack; omega,
      ↓reduceIte,vec,play,host h f vector (by decide),host h f push (by decide),
      host h f fromBytes (by decide),host h f removeAt (by decide),host h f write (by decide),
      c.empty,c.push,c.groups,c.removeAt _ _ bound,put,List.nil_append,pure_bind,bind_assoc]

theorem sent_ok (c : Laws s h g o i.data) (f : Local m) (a r who : String) :
    play (layer h f) (sent i.data (o.addr a) (o.sym r) (o.addr who)) .ready =
      (do s.log r a who; pure 2) := by
  simp only [sent,vec,play,host h f vector (by decide),host h f push (by decide),
    host h f fromBytes (by decide),host h f newMap (by decide),host h f insert (by decide),
    host h f event (by decide),c.empty,c.push,c.topic,c.blank,c.caller,c.event,List.nil_append,
    List.cons_append,pure_bind,bind_assoc]

theorem deleted_ok (c : Laws s h g o i.data) (ok : Runs i) (sib : Siblings s g o)
    (a r who : String) (hr : o.role r = r) (n : U) :
    play (layer h (nested i h g)) (deleted i.p.build i.data (o.addr a) (o.sym r)
      (o.addr who) (pack n.val)) .ready = (do CheckedRemoval.finish s a r who n; pure 2) := by
  have keys := nestedKeys i h g
  rw [deleted,member c ok keys r n]
  simp only [play,host h (nested i h g) remove (by decide),c.delMember,bind_assoc,pure_bind,
    rankWord c ok keys,c.delRank,resized,size c ok keys,host h (nested i h g) write (by decide),
    c.putSize r n,CheckedRemoval.finish,cleaned,show pack n.val = 4 ↔ n.val = 0 by unfold pack; omega]
  by_cases eq : n.val = 0
  · simp only [eq,↓reduceIte]
    simp only [privateCall h (nested i h g) erase rfl,erased c ok sib r hr,sent_ok c,bind_assoc,pure_bind]
  · simp only [eq,↓reduceIte,sent_ok c]

omit [LawfulMonad m] in
theorem decrement (ok : Runs i) (h : Host m) (g : Calls m) (n : U) (pos : n.val ≠ 0) :
    nested i h g subtract [pack n.val,pack 1] = pure (pack (CheckedRemoval.pred n).val) := by
  change play h (TransferFrames.runPair i.sub (pack n.val) (pack (1 : U).val)) .ready = _
  rw [ok.sub]
  have eq : WasmExpr.arith .sub n 1 = some (CheckedRemoval.pred n) := by
    change WasmExpr.narrow ((n.val : Int) - 1) = _
    rw [WasmExpr.narrow,dite_eq_left (by omega)]
    congr 1
    apply Fin.ext
    simp [CheckedRemoval.pred]
  rw [eq]
  rfl

def rest (s : Source m) (a r who : String) (j n : U) : m Unit := do
  if n.val = 0 then s.fail 2008 else
    let last := CheckedRemoval.pred n
    if j.val ≠ last.val then CheckedRemoval.move s r j last
    CheckedRemoval.finish s a r who last

theorem reduced (c : Laws s h g o i.data) (ok : Runs i) (sib : Siblings s g o)
    (stop : Stops s) (a r who : String) (hr : o.role r = r) (j n : U) :
    play (layer h (nested i h g)) (RemovalFrames.reduce i.p.build i.data (o.addr a)
      (o.sym r) (o.addr who) (pack j.val) (pack n.val)) .ready =
      (do rest s a r who j n; pure 2) := by
  rw [RemovalFrames.reduce,rest]
  by_cases zero : n.val = 0
  · rw [ite_eq_right (show ¬pack n.val > 4 by unfold pack; omega),ite_eq_left zero]
    exact error c stop _ _ (by decide)
  rw [ite_eq_left (show pack n.val > 4 by unfold pack; omega),ite_eq_right zero,
    privateCall _ _ _ rfl,decrement ok h g n zero,pure_bind,RemovalFrames.swap,
    ite_eq_right (show pack j.val ≠ 2 by unfold pack; omega)]
  have eq : pack j.val = pack (CheckedRemoval.pred n).val ↔ j.val = (CheckedRemoval.pred n).val := by
    unfold pack; omega
  by_cases same : j.val = (CheckedRemoval.pred n).val
  · rw [ite_eq_left (eq.mpr same)]
    simpa [same] using deleted_ok c ok sib a r who hr (CheckedRemoval.pred n)
  · rw [ite_eq_right (mt eq.mp same),privateCall _ _ _ rfl,moved c ok r j (CheckedRemoval.pred n)]
    simp [same,deleted_ok c ok sib a r who hr]

theorem shared (c : Laws s h g o i.data) (ok : Runs i) (sib : Siblings s g o)
    (stop : Stops s) (a r who : String) (hr : o.role r = r) :
    outer i h g revoke [o.addr a,o.sym r,o.addr who] =
      (do CheckedRemoval.remove s a r who; pure 2) := by
  change play (layer h (nested i h g)) (frame i i.removal _ _) .ready = _
  rw [ok.shared,RemovalFrames.requests,privateCall _ _ _ rfl,
    show nested i h g rank [o.addr a,o.sym r] = _ from sib.rank a r]
  simp only [CheckedRemoval.remove,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext v
  cases v with
  | none => exact error c stop _ 2007 (by decide)
  | some j =>
    rw [ite_eq_right (show CheckedRank.encode (some j) ≠ 2 from CheckedRank.present_not_void j),RemovalFrames.count,
      size c ok (nestedKeys i h g) r]
    simp only [play,host h (nested i h g) hasKey (by decide),c.size,bind_assoc,pure_bind]
    apply congrArg (Bind.bind _)
    funext v
    cases v with
    | none => exact error c stop _ 2008 (by decide)
    | some n =>
      simp only [Option.isSome_some,Bool.toNat_true,Option.map_some,Option.getD_some,
        show 1%2^32 ≠ 0 by decide,↓reduceIte,play,host h (nested i h g) fetch (by decide),
        c.getSize,pure_bind,show pack n.val % 2^32 = 4 by unfold pack; omega]
      exact reduced c ok sib stop a r who hr j n
end RemovalRuntime
