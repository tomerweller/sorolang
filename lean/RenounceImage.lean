import CheckedRenounce
namespace RenounceImage
open WasmExecution WasmStorage RenounceFrames
open WasmDecode (Bytes Instruction)
open AdminImage (Image)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def offsets (i : Image) : Option Data := do
  let offset := fun (idx : Nat) => do
    let inst : Instruction ← i.tail[idx]?
    let (66,w) := inst | none
    return w / 2^32
  return ⟨← offset 1,← offset 38,← offset 74⟩

def links (i : Image) : Links :=
  let is := i.slots
  ⟨i.links.toLinks,is.idxOf CountFrames.fromBytes,is.idxOf ledger,is.idxOf lookup,
   is.idxOf MemberFrames.fail,is.idxOf remove,is.idxOf MemberFrames.newMap,is.idxOf SetterFrames.event⟩

def literal (data : Bytes) (ptr len : Nat) (text : String) :=
  decide (ptr+len ≤ 65536) && ((data.drop ptr).take len == text.toUTF8.toList)

def accepts (data : Bytes) (i : Image) (d : Data) :=
  let p := links i
  let is := i.slots
  is[p.newVec]? == some CheckedView.vector && is[p.append]? == some CheckedView.push &&
  is[p.has]? == some hasKey && is[p.get]? == some fetch &&
  is[p.sym]? == some CountFrames.fromBytes && is[p.now]? == some ledger &&
  is[p.field]? == some lookup && is[p.abort]? == some MemberFrames.fail &&
  is[p.del]? == some remove && is[p.map]? == some MemberFrames.newMap &&
  is[p.log]? == some SetterFrames.event && i.tail == ops p d &&
  literal data d.pending 12 "PendingAdmin" && literal data d.deadline 17 "live_until_ledger" &&
  literal data d.topic 15 "admin_renounced"

def verified (bs md : Bytes) :=
  (ExportSlice.directory md bs).any fun dir =>
    (AdminImage.decode .renounce bs md).any fun i => (offsets i).any (accepts dir.data i)

theorem resolve {bs md : Bytes} (ok : verified bs md = true) {i : Image}
    (dec : AdminImage.decode .renounce bs md = some i) :
    ∃ d, offsets i = some d ∧ ∀ l, ∀ a, AdminImage.rest .renounce i l 72 a = requests d a := by
  rw [verified,dec] at ok
  cases dir : ExportSlice.directory md bs with
  | none => simp [dir] at ok
  | some dir' =>
    cases ds : offsets i with
    | none => simp [dir,ds] at ok
    | some d =>
      simp only [dir,ds,Option.any_some,accepts,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v,p⟩,has⟩,g⟩,s⟩,n⟩,f⟩,b⟩,del⟩,m⟩,e⟩,code⟩,_⟩,_⟩,_⟩ := ok
      have link : Linked i.slots (links i) := ⟨⟨v,p,has,g⟩,s,n,f,b,del,m,e⟩
      refine ⟨d,rfl,fun l a => ?_⟩
      rw [AdminImage.rest,code,runs link]
      rfl
end RenounceImage
