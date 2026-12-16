import TransferFrames
import RenounceImage
namespace TransferImage
open WasmExecution TransferFrames
open WasmDecode (Bytes Instruction Import)
open AdminImage (Image)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- These are decoded local frames, not host imports. The caller theorem
-- stops at the requests; executing both bodies is a separate obligation.
structure Local where
  id : Nat
  marker : Import
  body : ExportSlice.Leaf

structure Extra where
  data : Bytes
  topic : Nat
  deadline : Nat
  cancel : Local
  nominate : Local
  subtract : ExportSlice.Leaf
  links : Links

def resolveLocal (dir : ExportSlice.Directory) (i : Image) (pos arity : Nat) : Option Local := do
  let inst : Instruction ← i.tail[pos]?
  let (16,j) := inst | none
  let aux ← dir.lookup j
  guard (aux.arity == arity && j != i.index)
  return ⟨j,([],(toString (j-dir.imports.length)).toUTF8.toList,arity),aux⟩

def info (bs md : Bytes) (i : Image) : Option Extra := do
  let dir ← ExportSlice.directory md bs
  let cancel ← resolveLocal dir i 5 1
  let nominate ← resolveLocal dir i 9 2
  let inst : Instruction ← nominate.body.code.2[19]?
  let (16,j) := inst | none
  let subtract ← dir.lookup j
  let offset := fun (idx : Nat) => do
    let inst : Instruction ← i.tail[idx]?
    let (66,w) := inst | none
    return w / 2^32
  let is := dir.imports
  let links := Links.mk cancel.id nominate.id (is.idxOf CheckedView.vector)
    (is.idxOf CheckedView.push) (is.idxOf CountFrames.fromBytes) (is.idxOf MemberFrames.newMap)
    (is.idxOf MemberFrames.insert) (is.idxOf SetterFrames.event)
  return ⟨dir.data,← offset 13,← offset 23,cancel,nominate,subtract,links⟩

def accepts (i : Image) (x : Extra) :=
  let p := x.links
  let is := i.slots
  is[p.cancel]? == some x.cancel.marker && x.cancel.marker.2.2 == 1 &&
  is[p.nominate]? == some x.nominate.marker && x.nominate.marker.2.2 == 2 &&
  is[p.empty]? == some CheckedView.vector && is[p.append]? == some CheckedView.push &&
  is[p.sym]? == some CountFrames.fromBytes && is[p.map]? == some MemberFrames.newMap &&
  is[p.add]? == some MemberFrames.insert && is[p.log]? == some SetterFrames.event &&
  i.tail == branch p ++ send p x.topic x.deadline &&
  RenounceImage.literal x.data x.topic 24 "admin_transfer_initiated" &&
  RenounceImage.literal x.data x.deadline 17 "live_until_ledger" &&
  x.subtract.arity == 2 && x.subtract.code == WasmExpr.helperBody .sub

def verified (bs md : Bytes) :=
  (AdminImage.decode .transfer bs md).any fun i => (info bs md i).any (accepts i)

theorem resolve {bs md : Bytes} (ok : verified bs md = true) {i : Image}
    (dec : AdminImage.decode .transfer bs md = some i) :
    ∃ x, info bs md i = some x ∧ ∀ l, ∀ a, AdminImage.rest .transfer i l 28 a =
      requests x.cancel.marker x.nominate.marker x.topic x.deadline a (l 0) (l 1) := by
  rw [verified,dec,Option.any_some] at ok
  cases extra : info bs md i with
  | none => simp [extra] at ok
  | some x =>
    simp only [extra,Option.any_some,accepts,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨ok,_⟩,_⟩ := ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c,u⟩,n⟩,b⟩,v⟩,p⟩,s⟩,m⟩,add⟩,e⟩,code⟩,_⟩,_⟩ := ok
    have link : Linked i.slots x.links x.cancel.marker x.nominate.marker :=
      ⟨c,u,n,b,v,p,s,m,add,e⟩
    refine ⟨x,rfl,fun l a => ?_⟩
    rw [AdminImage.rest,code,runs link]
    rfl

theorem subtraction {bs md : Bytes} (ok : verified bs md = true) {i : Image}
    (dec : AdminImage.decode .transfer bs md = some i) {x : Extra} (extra : info bs md i = some x)
    (a b : WasmExpr.U) :
    runPair x.subtract (WasmExpr.pack a.val) (WasmExpr.pack b.val) =
      reply (WasmExpr.encoded (WasmExpr.arith .sub a b)) := by
  simp only [verified,dec,extra,Option.any_some,accepts,Bool.and_eq_true,beq_iff_eq] at ok
  exact subtract x.subtract ok.1.2 ok.2 a b
end TransferImage
