import RelationCode
import RemovalImage
namespace RelationCode
open WasmExecution WasmDecode RelationPayload
open EmptySeeds (lengthFn itemFn)
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

structure Image where
  leaf : ExportSlice.Leaf
  slots : Slots
  base : Nat
  data : Bytes
def decode (index : Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let is := d.imports
  let f ← d.lookup (is.length + index)
  let p := Slots.mk (is.idxOf lengthFn) (is.idxOf itemFn) (is.idxOf CountFrames.fromBytes)
    (is.idxOf WideCompare.cmp)
  return ⟨f,p,RemovalImage.offset f.code 5,d.data⟩
def labels : List (Nat × String) :=
  [(0,"Individual"),(10,"Citizenship"),(21,"SourceOfFunds"),(34,"TaxResidency"),
   (46,"Organization"),(58,"Incorporation"),(71,"OperatingJurisdiction"),(92,"TaxJurisdiction")]
def literals (i : Image) := labels.all fun (off,name) =>
  RenounceImage.literal i.data (i.base+off) name.length name
def accepts (i : Image) :=
  let is := i.leaf.imports
  let p := i.slots
  i.leaf.arity == 1 && is[p.len]? == some lengthFn && is[p.get]? == some itemFn &&
    is[p.sym]? == some CountFrames.fromBytes && is[p.cmp]? == some WideCompare.cmp &&
    literals i && valid p i.base && i.leaf.code == (43,ops p i.base ++ [(11,0)])
def execute (i : Image) (x : Nat) :=
  run i.leaf.imports 178 i.leaf.code.2.dropLast [] (CheckedRole.localArgs [x])
theorem sound {i : Image} (ok : accepts i = true) (x : Nat) :
    literals i = true ∧ execute i x = requests i.base x := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨_,len⟩,get⟩,sym⟩,cmp⟩,text⟩,checked⟩,body⟩ := ok
  refine ⟨text,?_⟩
  simp only [execute,body,List.dropLast_concat]
  exact runs ⟨len,get,sym,cmp⟩ _ checked (CheckedRole.localArgs [x])
open RankFrames (Ends)
theorem longEnds {yes no : Trace} (ptr len w : Nat) (hit : Ends yes) (miss : Ends no) :
    Ends (LongUnionTag.test ptr len w yes no) := by
  refine .request fun _ _ => ?_
  split
  · split <;> assumption
  · exact .request fun _ _ => by split <;> assumption
theorem payloadEnds (v : Nat) (extra : Bool) : Ends (RelationPayload.requests v extra) := by
  have num (k : Nat) : Ends (code v k) :=
    .request fun _ _ => by split; exact .result; exact .trap
  have sym : Ends (named v) :=
    .request fun _ _ => by split; exact num 2; exact .trap
  refine .request fun _ _ => ?_
  cases extra <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split
  all_goals first | exact num 1 | exact sym | exact .trap
theorem nestedEnds (x : Nat) (xs : List RelationCases.Arm) : Ends (nested x xs) := by
  refine .request fun _ _ => ?_
  split
  · refine .request fun v _ => ?_
    split
    · refine .request fun tag _ => ?_
      induction xs with
      | nil => exact .trap
      | cons a xs ih =>
        rw [RelationCases.trace,RelationCases.test]
        have hit := payloadEnds v a.custom
        cases a.label with
        | literal ptr name => exact longEnds _ _ _ hit ih
        | direct name =>
          simp only [UnionTag.test]
          split
          · split <;> assumption
          · exact .request fun _ _ => by split <;> assumption
    · exact .trap
  · exact .trap
theorem finishes {i : Image} (ok : accepts i = true) (x : Nat) : Ends (execute i x) := by
  rw [(sound ok x).2]
  exact .request fun _ _ => longEnds _ _ _ (nestedEnds _ _) (longEnds _ _ _ (nestedEnds _ _) .trap)
end RelationCode
