import CheckedGrant
namespace GrantRuntime
open WasmExecution WasmStorage GrantFrames
open WasmExpr (U pack)
open GrantImage (Image Runs data)
open RemovalImage (frame)
open RemovalRuntime (Objects Siblings Calls Host Local layer privateCall host base Keys)
open CheckedRemoval (Source)
open CheckedGrant (Effects)
open SetterFrames (write)
open CheckedView (vector push)
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {m : Type → Type} [Monad m] [LawfulMonad m]
-- After a successful typed count read the only reachable trap in the
-- append body is checked addition. Authorization keeps its ordinary trap.
def arithmetic (h : Host m) (overflow : m Nat) : Host m := {h with trap := overflow}
def inner (i : Image) (h : Host m) (g : Calls m) : Local m
  | ([],[12],2),[a,b] => match i.addition with
    | some leaf => play h (TransferFrames.runPair leaf a b) .ready
    | none => h.invalid
  | ([],[11],1),[r] => play (layer h (base i.shared h g)) (frame i.shared i.groupBody 20 [r]) .ready
  | fn,args => base i.shared h g fn args
def middle (i : Image) (h : Host m) (g : Calls m) : Local m
  | ([],[10],3),[a,r,c] => play (layer h (inner i h g))
      (frame i.shared i.appendBody (GrantAppend.fuel i.shared.p) [a,r,c]) .ready
  | fn,args => base i.shared h g fn args
def outer (i : Image) (h : Host m) (g : Calls m) (overflow : m Nat) : Local m
  | ([],[9],3),[a,r,c] => play (layer h (middle i (arithmetic h overflow) g))
      (frame i.shared i.grantBody 14 [a,r,c]) .ready
  | fn,args => RemovalRuntime.outer i.shared h g fn args
def execute (i : Image) (h : Host m) (g : Calls m) (overflow : m Nat) (a r c : Nat) :=
  play (layer h (outer i h g overflow)) (frame i.shared i.main 34 [a,r,c]) .ready

structure Laws (s : Source m) (e : Effects m) (h : Host m) (g : Calls m) (o : Objects)
    (i : Image) : Prop where
  common : RemovalRuntime.Laws s h g o i.shared.data
  len : ∀ xs : List String, xs.length < 2^32 →
    h.call length [o.groups xs] .ready = pure (pack xs.length,.ready)
  pushGroup : ∀ (xs : List String) r, o.role r = r → xs.length < 256 →
    h.call push [o.groups xs,o.sym r] .ready = pure (o.groups (xs ++ [r]),.ready)
  fail : h.call MemberFrames.fail [MemberFrames.errorWord 2010] .ready =
    (do e.full; pure (2,.ready))
  topic : h.call CountFrames.fromBytes [pack i.topic,pack 12] .ready =
    pure (o.sym "role_granted",.ready)
  event : ∀ r a c, h.call SetterFrames.event
    [o.vec [o.sym "role_granted",o.sym r,o.addr a],o.event c] .ready =
      (do e.log r a c; pure (2,.ready))

structure Stops (s : Source m) (e : Effects m) : Prop where
  gate : RemovalRuntime.Stops s
  full : ∀ k t : Unit → m Nat, (e.full >>= k) = (e.full >>= t)
  overflow : ∀ k t : Unit → m Nat, (e.overflow >>= k) = (e.overflow >>= t)

variable {i : Image} {h : Host m} {s : Source m} {e : Effects m} {g : Calls m} {o : Objects}
omit [LawfulMonad m] in
theorem keys (i : Image) (h : Host m) (g : Calls m) : Keys h (inner i h g) i.shared g :=
  ⟨fun _ => rfl,fun aux eq xs => by simp [inner,base,RankFrames.triple,eq]⟩

omit [LawfulMonad m] in
theorem lift (c : Laws s e h g o i) :
    Laws {s with trap := e.overflow} e (arithmetic h (do e.overflow; pure 2)) g o i := by
  refine ⟨?_,c.len,c.pushGroup,c.fail,c.topic,c.event⟩
  let b := c.common
  exact ⟨b.addr,b.sym,b.bound,b.vector,b.empty,b.push,b.members,b.sizes,b.groups,b.topic,
    b.blank,b.first,b.second,b.caller,b.event,b.auth,b.probe,b.admin,b.chief,b.cmp,b.size,
    b.getSize,b.member,b.getMember,b.putMember,b.putRank,b.delMember,b.delRank,b.putSize,
    b.find,b.removeAt,b.putGroups,b.fail,rfl⟩

theorem group (c : Laws s e h g o i) (ok : Runs i) (sib : Siblings s g o)
    (stop : Stops s e) (r : String) (hr : o.role r = r) :
    inner i h g newGroup [o.sym r] = (do CheckedGrant.group s e r; pure 2) := by
  let f := base i.shared h g
  change play (layer h f) (frame i.shared i.groupBody 20 _) .ready = _
  rw [ok.group,groupTrace,privateCall _ _ _ rfl,
    show f RemovalEffects.roles [] = g.groups from rfl,sib.groups]
  simp only [CheckedGrant.group,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext xs
  have cmp : pack xs.val.length < pack 256 ↔ xs.val.length < 256 := by unfold pack; omega
  simp only [play,host h f length (by decide),c.len _ xs.property,pure_bind,cmp]
  split
  next lt =>
    have put := c.common.putGroups
    unfold RemovalRuntime.groupKey at put
    simp only [RenounceFrames.vec,play,host h f vector (by decide),host h f push (by decide),
      host h f CountFrames.fromBytes (by decide),host h f write (by decide),c.common.empty,
      c.common.push,c.common.groups,c.pushGroup _ _ hr lt,put,List.nil_append,pure_bind,bind_assoc]
  · simp only [TransferBranches.abort,play,host h f MemberFrames.fail (by decide),c.fail,
      bind_assoc,pure_bind]
    exact stop.full _ _

theorem sent (c : Laws s e h g o i) (f : Local m) (a r who : String) :
    play (layer h f) (RemovalEffects.sent (data i) (o.addr a) (o.sym r) (o.addr who)) .ready =
      (do e.log r a who; pure 2) := by
  simp only [RemovalEffects.sent,data,RenounceFrames.vec,play,host h f vector (by decide),
    host h f push (by decide),host h f CountFrames.fromBytes (by decide),
    host h f MemberFrames.newMap (by decide),host h f MemberFrames.insert (by decide),
    host h f SetterFrames.event (by decide),c.common.empty,c.common.push,c.topic,
    c.common.blank,c.common.caller,c.event,List.nil_append,List.cons_append,pure_bind,bind_assoc]

def Overflow (h : Host m) (e : Effects m) := h.trap = (do e.overflow; pure 2)
def resume (h : Host m) (e : Effects m) (k : Nat → Trace) : Option U → m Nat
  | none => do e.overflow; pure 2
  | some w => play h (k (pack w.val)) .ready
theorem increase (ok : Runs i) (stop : Stops s e) (err : Overflow h e)
    (n : U) (k : Nat → Trace) :
    play (layer h (inner i h g)) (GrantAppend.increased i.q.add (pack n.val) k) .ready =
      resume (layer h (inner i h g)) e k (WasmExpr.arith .add n 1) := by
  unfold Overflow at err
  cases eq : i.q.add with
  | none =>
    rw [GrantAppend.increased,WasmExpr.unpack]
    change play _ (match WasmExpr.checkedWord .add n.val (1 : U).val with
      | some w => k w | none => .trap) _ = _
    rw [WasmExpr.checked_correct]
    cases WasmExpr.arith .add n 1
    · exact err
    · rfl
  | some j =>
    obtain ⟨leaf,aux,add⟩ := ok.plus j eq
    have step : inner i h g plus [pack n.val,pack 1] =
        play h (TransferFrames.reply (WasmExpr.encoded (WasmExpr.arith .add n 1))) .ready := by
      rw [← add]
      simp [inner,plus,aux]
    rw [GrantAppend.increased,privateCall _ _ _ rfl,step]
    cases WasmExpr.arith .add n 1
    · simp only [WasmExpr.encoded,Option.map_none,TransferFrames.reply,play,err,bind_assoc]
      exact stop.overflow _ _
    · simp [WasmExpr.encoded,TransferFrames.reply,play,resume]

theorem store (c : Laws s e h g o i) (a r who : String) (next : Option U) :
    resume (layer h (inner i h g)) e (fun w =>
        .request write [RemovalRuntime.sizeKey o r,w,1] fun _ =>
          RemovalEffects.sent (data i) (o.addr a) (o.sym r) (o.addr who)) next =
    (do CheckedGrant.store s e a r who next; pure 2) := by
  cases next with
  | none => rfl
  | some w =>
    simp only [resume,CheckedGrant.store,play,host h (inner i h g) write (by decide),c.common.putSize r w,
      sent c,bind_assoc,pure_bind]

theorem grown (c : Laws s e h g o i) (ok : Runs i) (stop : Stops s e) (err : Overflow h e)
    (a r who : String) (n : U) :
    play (layer h (inner i h g)) (GrantAppend.grown i.q.add (data i) (o.addr a) (o.sym r)
      (o.addr who) (pack n.val)) .ready = (do CheckedGrant.grow s e a r who n; pure 2) := by
  rw [GrantAppend.grown,show (data i).members = i.shared.data.members from rfl,
    RemovalRuntime.size c.common ok.shared (keys i h g) r]
  rw [increase ok stop err,CheckedGrant.grow]
  exact store c a r who _

theorem inserted (c : Laws s e h g o i) (ok : Runs i) (stop : Stops s e) (err : Overflow h e)
    (a r who : String) (n : U) :
    play (layer h (inner i h g)) (GrantAppend.inserted i.shared.p.build i.q.add (data i)
      (o.addr a) (o.sym r) (o.addr who) (pack n.val)) .ready =
      (do CheckedGrant.insert s e a r who n; pure 2) := by
  rw [GrantAppend.inserted,show (data i).members = i.shared.data.members from rfl,
    RemovalRuntime.member c.common ok.shared (keys i h g) r n]
  simp only [play,host h (inner i h g) write (by decide),c.common.putMember,
    RemovalRuntime.rankWord c.common ok.shared (keys i h g),c.common.putRank a r n,
    grown c ok stop err,CheckedGrant.insert,bind_assoc,pure_bind]
end GrantRuntime
