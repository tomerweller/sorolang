import TransferBranches
namespace TransferLocals
open WasmDecode WasmExecution WasmStorage TransferBranches
open TransferImage (Extra)
open AdminImage (Image)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def ptr (x : Extra) := ((x.cancel.body.code.2[1]?).getD (0,0)).2 / 2^32
def index (x : Extra) := ((x.nominate.body.code.2[19]?).getD (0,0)).2
def marker (x : Extra) : Import :=
  ([],(toString (index x - x.nominate.body.imports.length)).toUTF8.toList,2)
def links (i : Image) (x : Extra) : Links :=
  let is := i.slots
  ⟨RenounceImage.links i,is.idxOf TransferBranches.cmp,is.idxOf maximum,index x,
    is.idxOf MemberFrames.insert,is.idxOf SetterFrames.write,is.idxOf IndexedFrames.ttl⟩

def linked (i : Image) (x : Extra) :=
  let p := links i x
  let is := i.slots
  is[p.newVec]? == some CheckedView.vector && is[p.append]? == some CheckedView.push &&
  is[p.has]? == some hasKey && is[p.get]? == some fetch &&
  is[p.sym]? == some CountFrames.fromBytes && is[p.now]? == some RenounceFrames.ledger &&
  is[p.field]? == some RenounceFrames.lookup && is[p.abort]? == some MemberFrames.fail &&
  is[p.del]? == some RenounceFrames.remove && is[p.map]? == some MemberFrames.newMap &&
  is[p.log]? == some SetterFrames.event && is[p.compare]? == some TransferBranches.cmp &&
  is[p.maxLive]? == some maximum && is[p.sub]? == some (marker x) &&
  is[p.add]? == some MemberFrames.insert && is[p.put]? == some SetterFrames.write &&
  is[p.extend]? == some IndexedFrames.ttl

def accepts (i : Image) (x : Extra) :=
  linked i x && RenounceImage.literal x.data (ptr x) 12 "PendingAdmin" &&
  x.cancel.body.code == (4,cancelOps (links i x) (ptr x) ++ [(11,0)]) &&
  x.nominate.body.code == (1,nominateOps (links i x) (ptr x) x.deadline ++ [(11,0)])

def verified (bs md : Bytes) :=
  (AdminImage.decode .transfer bs md).any fun i =>
    (TransferImage.info bs md i).any (accepts i)

def frame (i : Image) (leaf : ExportSlice.Leaf) (fuel : Nat) (args : List Nat) : Trace := Id.run do
  let (11,0)::rev := leaf.code.2.reverse | return .invalid
  return run i.slots fuel rev.reverse [] (CheckedRole.localArgs args)

structure Bound (i : Image) (x : Extra) : Prop where
  cancel : ∀ a, frame i x.cancel.body 46 [a] = TransferBranches.cancel (ptr x) a
  nominate : ∀ a w, frame i x.nominate.body 43 [a,w] =
    TransferBranches.nominate (marker x) (ptr x) x.deadline a w
  subtract : ∀ a b : WasmExpr.U,
    TransferFrames.runPair x.subtract (WasmExpr.pack a.val) (WasmExpr.pack b.val) =
      TransferFrames.reply (WasmExpr.encoded (WasmExpr.arith .sub a b))

theorem frame_run (i : Image) (leaf : ExportSlice.Leaf) (ops : Ops) (n fuel : Nat)
    (args : List Nat) (eq : leaf.code = (n,ops ++ [(11,0)])) :
    frame i leaf fuel args = run i.slots fuel ops [] (CheckedRole.localArgs args) := by
  simp [frame,eq]

theorem bound {bs md : Bytes} (outer : TransferImage.verified bs md = true)
    (ok : verified bs md = true) {i : Image} (dec : AdminImage.decode .transfer bs md = some i)
    {x : Extra} (extra : TransferImage.info bs md i = some x) : Bound i x := by
  simp only [verified,dec,extra,Option.any_some,accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨link,_⟩,c⟩,n⟩ := ok
  simp only [linked,Bool.and_eq_true,beq_iff_eq] at link
  obtain ⟨⟨⟨⟨⟨⟨base,cmp⟩,max⟩,sub⟩,add⟩,put⟩,ttl⟩ := link
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v,p⟩,b⟩,g⟩,s⟩,clock⟩,f⟩,err⟩,del⟩,m⟩,e⟩ := base
  have h : Linked i.slots (links i x) (marker x) :=
    ⟨⟨⟨v,p,b,g⟩,s,clock,f,err,del,m,e⟩,cmp,max,sub,rfl,add,put,ttl⟩
  constructor
  · intro a
    rw [frame_run _ _ _ _ _ _ c,cancel_run h]
    rfl
  · intro a w
    rw [frame_run _ _ _ _ _ _ n,nominate_run h]
    rfl
  · exact TransferImage.subtraction outer dec extra
end TransferLocals
