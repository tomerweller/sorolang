import AcceptFrames
namespace AcceptImage
open WasmDecode WasmExecution WasmStorage AcceptFrames
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def name := "accept_admin_transfer".toUTF8.toList
def links (is : List Import) : Links :=
  ⟨⟨⟨is.idxOf CheckedView.vector,is.idxOf CheckedView.push,is.idxOf hasKey,is.idxOf fetch⟩,
     is.idxOf CountFrames.fromBytes,is.idxOf RenounceFrames.ledger,is.idxOf RenounceFrames.lookup,
     is.idxOf MemberFrames.fail,is.idxOf RenounceFrames.remove,is.idxOf MemberFrames.newMap,
     is.idxOf SetterFrames.event⟩,is.idxOf CheckedAdmin.auth,is.idxOf SetterFrames.write,
     is.idxOf MemberFrames.insert⟩

def offsets (leaf : ExportSlice.Leaf) : Data :=
  let ptr := fun (i : Nat) => (leaf.code.2[i]?.getD (0,0)).2 / 2^32
  ⟨ptr 27,ptr 56,ptr 105,ptr 112⟩

def accepts (data : Bytes) (leaf : ExportSlice.Leaf) :=
  let is := leaf.imports
  let p := links is
  let d := offsets leaf
  is[p.newVec]? == some CheckedView.vector && is[p.append]? == some CheckedView.push &&
  is[p.has]? == some hasKey && is[p.get]? == some fetch &&
  is[p.sym]? == some CountFrames.fromBytes && is[p.now]? == some RenounceFrames.ledger &&
  is[p.field]? == some RenounceFrames.lookup && is[p.abort]? == some MemberFrames.fail &&
  is[p.del]? == some RenounceFrames.remove && is[p.map]? == some MemberFrames.newMap &&
  is[p.log]? == some SetterFrames.event && is[p.authorize]? == some CheckedAdmin.auth &&
  is[p.put]? == some SetterFrames.write && is[p.add]? == some MemberFrames.insert &&
  leaf.arity == 0 && leaf.code == (8,ops p d ++ [(11,0)]) &&
  RenounceImage.literal data d.pending 12 "PendingAdmin" &&
  RenounceImage.literal data d.deadline 17 "live_until_ledger" &&
  RenounceImage.literal data d.topic 24 "admin_transfer_completed" &&
  RenounceImage.literal data d.previous 14 "previous_admin"

def verified (bs md : Bytes) :=
  (ExportSlice.directory md bs).any fun dir =>
    (ExportSlice.read name md bs).any (accepts dir.data)

def execute (bs md : Bytes) : Trace := Id.run do
  let some leaf := ExportSlice.read name md bs | return .invalid
  let (11,0)::rev := leaf.code.2.reverse | return .invalid
  return run leaf.imports 99 rev.reverse [] (fun _ => 0)

theorem decoded {bs md : Bytes} (ok : verified bs md = true) :
    ∃ leaf, ExportSlice.read name md bs = some leaf ∧
      execute bs md = requests (offsets leaf) := by
  unfold verified at ok
  cases dir : ExportSlice.directory md bs with
  | none => simp [dir] at ok
  | some dir' =>
    cases dec : ExportSlice.read name md bs with
    | none => simp [dir,dec] at ok
    | some leaf =>
      simp only [dir,dec,Option.any_some,accepts,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨⟨⟨link,_⟩,body⟩,_⟩,_⟩,_⟩,_⟩ := ok
      obtain ⟨⟨⟨base,a⟩,w⟩,i⟩ := link
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v,p⟩,b⟩,g⟩,s⟩,clock⟩,f⟩,err⟩,del⟩,m⟩,e⟩ := base
      have h : Linked leaf.imports (links leaf.imports) :=
        ⟨⟨⟨v,p,b,g⟩,s,clock,f,err,del,m,e⟩,a,w,i⟩
      refine ⟨leaf,rfl,?_⟩
      simp [execute,dec,body,runs h]
end AcceptImage
