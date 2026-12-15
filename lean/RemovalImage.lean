import RemovalCallers
import RemovalMove
import RemovalErase
import RankImage
import GroupImage
import IndexedImage
namespace RemovalImage
open WasmExecution WasmDecode WasmStorage RemovalEffects RemovalCallers
open RankFrames (Builder)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Image where
  data : Data
  p : Links
  q : Slots
  slots : List Import
  main : Body
  selfCode : Body
  gate : Body
  removal : Body
  moving : Body
  erasing : Body
  pair : CheckedRole.Helper
  triple : Option CheckedRole.Helper
  sub : ExportSlice.Leaf

def atCall (body : Body) (i : Nat) : Option Nat := do
  let op : Instruction ← body.2[i]?
  let (16,j) := op | none
  return j
def offset (body : Body) (i : Nat) := (body.2[i]?.getD (0,0)).2 / 2^32
def helper (dir : ExportSlice.Directory) (j n : Nat) : Option CheckedRole.Helper := do
  let leaf ← dir.lookup j
  guard (leaf.arity == n)
  return ⟨dir.imports,leaf.code,← WasmKeyMemory.check dir.imports n leaf.code⟩

def decode (bs md : Bytes) : Option Image := do
  let dir ← ExportSlice.directory md bs
  let is := dir.imports
  guard (!(is.any fun fn => fn.1.isEmpty))
  let exportedIndex := fun (s : String) => dir.exports.lookup s.toUTF8.toList
  let localBody := fun (j arity : Nat) => do
    let leaf ← dir.lookup j
    guard (leaf.arity == arity)
    pure leaf.code
  let main ← localBody (← exportedIndex "revoke_role") 3
  let selfCode ← localBody (← exportedIndex "renounce_role") 2
  let gateId ← atCall main 31
  let gate ← localBody gateId 2
  let shared ← atCall main 36
  let removal ← localBody shared 3
  let moveId ← atCall removal 70
  let moving ← localBody moveId 3
  let eraseId ← atCall removal (removal.2.length-20)
  let erasing ← localBody eraseId 1
  let pairId ← atCall removal 16
  let pair ← helper dir pairId 2
  let subId ← atCall removal 47
  let sub ← dir.lookup subId
  let rankId ← exportedIndex "has_role"
  let rolesId ← exportedIndex "get_existing_roles"
  let managerId ← exportedIndex "get_role_admin"
  let d := Data.mk (offset removal 12) (offset erasing 9) (offset removal (removal.2.length-16))
  -- Nested exports must use the same checked scratch buffers and literal.
  let managerBody ← localBody managerId 1
  let rankBody ← localBody rankId 2
  let groupBody ← localBody rolesId 0
  guard (atCall managerBody 15 == some pairId && offset groupBody 1 == d.groups)
  let limit := max (d.members+17) (max (d.groups+13) (d.topic+12))
  guard (limit ≤ pair.ptr && RenounceImage.literal dir.data d.members 17 "RoleAccountsCount" &&
    RenounceImage.literal dir.data d.groups 13 "ExistingRoles" &&
    RenounceImage.literal dir.data d.topic 12 "role_revoked")
  let (build,triple,extra) ← if removal.2.length == 128 then do
      let j ← atCall removal 90
      let aux ← helper dir j 3
      guard (limit ≤ aux.ptr && atCall rankBody 24 == some j)
      pure (Builder.localKey j,some aux,[(j,RankFrames.triple)])
    else do
      guard (atCall rankBody 21 == some (is.idxOf CheckedView.vector))
      pure (Builder.pushes (is.idxOf CheckedView.vector) (is.idxOf CheckedView.push),none,[])
  let names := [(shared,revoke),(gateId,authorize),(moveId,move),(eraseId,erase),
    (rankId,rank),(rolesId,roles),(managerId,manager),(pairId,IndexedFrames.pair),
    (subId,subtract)] ++ extra
  let slots := is ++ dir.arities.zipIdx.map fun (arity,j) =>
    let name := (names.lookup (is.length+j)).getD ([],[255],0)
    (name.1,name.2.1,arity)
  let base := RenounceFrames.Links.mk
    ⟨is.idxOf CheckedView.vector,is.idxOf CheckedView.push,is.idxOf hasKey,is.idxOf fetch⟩
    (is.idxOf CountFrames.fromBytes) (is.idxOf RenounceFrames.ledger) (is.idxOf RenounceFrames.lookup)
    (is.idxOf MemberFrames.fail) (is.idxOf RenounceFrames.remove) (is.idxOf MemberFrames.newMap)
    (is.idxOf SetterFrames.event)
  let p := Links.mk base pairId build (is.idxOf MemberFrames.insert) (is.idxOf SetterFrames.write)
    rankId subId moveId eraseId rolesId (is.idxOf find) (is.idxOf removeAt)
  let q := Slots.mk (is.idxOf CheckedAdmin.auth) gateId managerId shared (is.idxOf TransferBranches.cmp)
  return ⟨d,p,q,slots,main,selfCode,gate,removal,moving,erasing,pair,triple,sub⟩

def linked (is : List Import) (p : Links) (q : Slots) :=
  is[p.newVec]? == some CheckedView.vector && is[p.append]? == some CheckedView.push &&
  is[p.has]? == some hasKey && is[p.get]? == some fetch &&
  is[p.sym]? == some CountFrames.fromBytes && is[p.now]? == some RenounceFrames.ledger &&
  is[p.field]? == some RenounceFrames.lookup && is[p.abort]? == some MemberFrames.fail &&
  is[p.del]? == some RenounceFrames.remove && is[p.map]? == some MemberFrames.newMap &&
  is[p.log]? == some SetterFrames.event && is[p.pair]? == some IndexedFrames.pair &&
  RankFrames.linked is p.build && is[p.add]? == some MemberFrames.insert &&
  is[p.put]? == some SetterFrames.write && is[p.rank]? == some rank &&
  is[p.sub]? == some subtract && is[p.move]? == some move && is[p.erase]? == some erase &&
  is[p.roles]? == some roles && is[p.find]? == some find && is[p.removeAt]? == some removeAt &&
  is[q.auth]? == some CheckedAdmin.auth && is[q.authorize]? == some authorize &&
  is[q.manager]? == some manager && is[q.revoke]? == some revoke && is[q.cmp]? == some TransferBranches.cmp

theorem links {is : List Import} {p : Links} {q : Slots} (ok : linked is p q = true) :
    Linked is p ∧ Bound is q := by
  simp only [linked,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨rest,a⟩,b⟩,c⟩,d⟩,e⟩ := ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨base,k⟩,builder⟩,add⟩,put⟩,r⟩,sub⟩,m⟩,er⟩,g⟩,f⟩,rm⟩ := rest
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v,t⟩,has⟩,get⟩,s⟩,n⟩,field⟩,err⟩,del⟩,map⟩,log⟩ := base
  exact ⟨⟨⟨⟨v,t,has,get⟩,s,n,field,err,del,map,log⟩,k,builder,add,put,r,sub,m,er,g,f,rm⟩,
    ⟨a,b,c,d,e⟩⟩

def accepts (i : Image) :=
  linked i.slots i.p i.q &&
  i.main == (1,withdraw i.q ++ [(11,0)]) && i.selfCode == (1,renounce i.q ++ [(11,0)]) &&
  i.gate == (6,RemovalCallers.ops i.p i.q ++ [(11,0)]) &&
  i.removal == (7,RemovalFrames.ops i.p i.data ++ [(11,0)]) &&
  i.moving == (3,RemovalMove.ops i.p i.data ++ [(11,0)]) &&
  i.erasing == (3,RemovalErase.ops i.p i.data ++ [(11,0)]) &&
  i.sub.arity == 2 && i.sub.code == WasmExpr.helperBody .sub &&
  WasmKeyMemory.check i.pair.imports 2 i.pair.body == some i.pair.ptr &&
  RankImage.helperOK i.p.build i.triple

def frame (i : Image) (body : Body) (fuel : Nat) (args : List Nat) : Trace := Id.run do
  let (11,0)::rev := body.2.reverse | return .invalid
  return run i.slots fuel rev.reverse [] (CheckedRole.localArgs args)

theorem frame_run (i : Image) (body : Body) (n : Nat) (code : Ops) (fuel : Nat) (args : List Nat)
    (eq : body = (n,code ++ [(11,0)])) :
    frame i body fuel args = run i.slots fuel code [] (CheckedRole.localArgs args) := by
  simp [frame,eq]

structure Runs (i : Image) : Prop where
  main : ∀ a r c, a &&& 255 = 77 → IndexedFrames.symbol r → c &&& 255 = 77 →
    frame i i.main 34 [a,r,c] = other a r c
  selfCall : ∀ r c, IndexedFrames.symbol r → c &&& 255 = 77 →
    frame i i.selfCode 27 [r,c] = RemovalCallers.self r c
  gate : ∀ c r, frame i i.gate 59 [c,r] = RemovalCallers.requests c r
  shared : ∀ a r c, frame i i.removal (RemovalFrames.fuel i.p) [a,r,c] =
    RemovalFrames.requests i.p.build i.data a r c
  move : ∀ r j n, frame i i.moving (RemovalMove.cost i.p+42) [r,j,n] =
    RemovalMove.requests i.p.build i.data r j n
  erase : ∀ r, frame i i.erasing 26 [r] = RemovalErase.requests i.data r
  sub : ∀ a b : WasmExpr.U, TransferFrames.runPair i.sub (WasmExpr.pack a.val) (WasmExpr.pack b.val) =
    TransferFrames.reply (WasmExpr.encoded (WasmExpr.arith .sub a b))
  pair : CheckedRole.Valid i.pair
  triple : CheckedRank.Valid i.p.build i.triple

theorem sound {i : Image} (ok : accepts i = true) : Runs i := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨link,main⟩,sc⟩,gate⟩,shared⟩,mv⟩,er⟩,arity⟩,sub⟩,pair⟩,triple⟩ := ok
  obtain ⟨h,b⟩ := links link
  constructor
  · intro a r c ha hr hc
    rw [frame_run _ _ _ _ _ _ main]
    exact other_run b _ hr ha hc
  · intro r c hr hc
    rw [frame_run _ _ _ _ _ _ sc]
    exact self_run b _ hr hc
  · intro c r
    rw [frame_run _ _ _ _ _ _ gate,RemovalCallers.runs h b]
    rfl
  · intro a r c
    rw [frame_run _ _ _ _ _ _ shared,RemovalFrames.runs h]
    rfl
  · intro r j n
    rw [frame_run _ _ _ _ _ _ mv,RemovalMove.runs h]
    rfl
  · intro r
    rw [frame_run _ _ _ _ _ _ er,RemovalErase.runs h]
    rfl
  · exact TransferFrames.subtract _ arity sub
  · exact pair
  · generalize i.p.build = kind, i.triple = aux at triple ⊢
    cases kind <;> cases aux <;> simp_all [RankImage.helperOK,CheckedRank.Valid]
end RemovalImage
