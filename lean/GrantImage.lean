import GrantAppend
namespace GrantImage
open WasmDecode WasmExecution GrantFrames
open TransferFrames (runPair reply)
open RemovalImage (atCall offset frame)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Image where
  shared : RemovalImage.Image
  q : Slots
  main : Body
  grantBody : Body
  appendBody : Body
  groupBody : Body
  topic : Nat
  addition : Option ExportSlice.Leaf

def data (i : Image) : RemovalEffects.Data := {i.shared.data with topic := i.topic}

def decode (bs md : Bytes) : Option Image := do
  let shared ← RemovalImage.decode bs md
  let dir ← ExportSlice.directory md bs
  let lookup := fun (j n : Nat) => do
    let leaf ← dir.lookup j
    guard (leaf.arity == n)
    pure leaf.code
  let main ← lookup (← dir.exports.lookup "grant_role".toUTF8.toList) 3
  let grantId ← atCall main 36
  let grantBody ← lookup grantId 3
  let appendId ← atCall grantBody 10
  let appendBody ← lookup appendId 3
  let groupId ← atCall appendBody 29
  let groupBody ← lookup groupId 1
  let n := appendBody.2.length
  let topic := offset appendBody (n-16)
  guard (RenounceImage.literal dir.data topic 12 "role_granted" &&
    topic+12 ≤ shared.pair.ptr && shared.triple.all fun t => decide (topic+12 ≤ t.ptr))
  let (add,extra,addition) ← if appendBody.1 == 3 then do
      let j ← atCall appendBody (n-21)
      pure (some j,[(j,plus)],some (← dir.lookup j))
    else pure (none,[],none)
  let names := [(grantId,grant),(appendId,appendMember),(groupId,newGroup)] ++ extra
  let slots := shared.slots.zipIdx.map fun (fn,j) =>
    match names.lookup j with
    | none => fn
    | some name => (name.1,name.2.1,fn.2.2)
  let q := Slots.mk grantId appendId groupId (dir.imports.idxOf length) add
  return ⟨{shared with slots},q,main,grantBody,appendBody,groupBody,topic,addition⟩

def plusOK (is : List Import) : Option Nat → Option ExportSlice.Leaf → Bool
  | none,none => true
  | some j,some leaf => is[j]? == some plus && leaf.arity == 2 && leaf.code == WasmExpr.helperBody .add
  | _,_ => false
def accepts (i : Image) :=
  let s := i.shared
  RemovalImage.accepts s &&
  s.slots[i.q.entry]? == some grant && s.slots[i.q.append]? == some appendMember &&
  s.slots[i.q.group]? == some newGroup && s.slots[i.q.len]? == some length &&
  plusOK s.slots i.q.add i.addition &&
  i.main == (1,caller s.q i.q ++ [(11,0)]) &&
  i.grantBody == (0,grantOps s.p i.q ++ [(11,0)]) &&
  i.appendBody == (if i.q.add.isSome then 3 else 4,GrantAppend.ops s.p i.q (data i) ++ [(11,0)]) &&
  i.groupBody == (1,groupOps s.p i.q s.data.groups ++ [(11,0)])

structure Runs (i : Image) : Prop where
  shared : RemovalImage.Runs i.shared
  entry : ∀ a r c, a &&& 255 = 77 → IndexedFrames.symbol r → c &&& 255 = 77 →
    frame i.shared i.main 34 [a,r,c] = GrantFrames.entry a r c
  grant : ∀ a r c, frame i.shared i.grantBody 14 [a,r,c] = grantTrace a r c
  append : ∀ a r c, frame i.shared i.appendBody (GrantAppend.fuel i.shared.p) [a,r,c] =
    GrantAppend.requests i.shared.p.build i.q.add (data i) a r c
  group : ∀ r, frame i.shared i.groupBody 20 [r] = groupTrace i.shared.data.groups r
  plus : ∀ j, i.q.add = some j → ∃ leaf, i.addition = some leaf ∧ ∀ a b : WasmExpr.U,
    runPair leaf (WasmExpr.pack a.val) (WasmExpr.pack b.val) =
      reply (WasmExpr.encoded (WasmExpr.arith .add a b))

theorem sound {i : Image} (ok : accepts i = true) : Runs i := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨base,a⟩,b⟩,c⟩,d⟩,plus⟩,main⟩,g⟩,ap⟩,grp⟩ := ok
  have shared := RemovalImage.sound base
  simp only [RemovalImage.accepts,Bool.and_eq_true] at base
  obtain ⟨h,w⟩ := RemovalImage.links base.1.1.1.1.1.1.1.1.1.1
  have bound : Bound i.shared.slots i.q := by
    refine ⟨a,b,c,d,?_⟩
    intro j eq
    cases aux : i.addition <;> simp [plusOK,eq,aux] at plus
    exact plus.1.1
  refine ⟨shared,?_,?_,?_,?_,?_⟩
  · intro a r c ha hr hc
    rw [RemovalImage.frame_run _ _ _ _ _ _ main]
    exact caller_run w bound _ hr ha hc
  · intro a r c
    rw [RemovalImage.frame_run _ _ _ _ _ _ g,grant_run h bound]
    rfl
  · intro a r c
    rw [RemovalImage.frame_run _ _ _ _ _ _ ap,GrantAppend.runs h bound]
    rfl
  · intro r
    rw [RemovalImage.frame_run _ _ _ _ _ _ grp,group_run h bound]
    rfl
  · intro j eq
    cases aux : i.addition <;> simp [plusOK,eq,aux] at plus
    exact ⟨_,rfl,addition _ plus.1.2 plus.2⟩
end GrantImage
