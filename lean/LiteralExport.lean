import CheckedView
namespace LiteralExport
open WasmExecution WasmDecode
open WasmExpr (pack)

-- Nullary public views with a single typed String literal return.
structure Entry where
  name : String
  text : String
def stringFromMemory : Import := ([98],[105],2)
def image (e : Entry) (ptr idx : Nat) (d : ExportSlice.Directory) :=
  let bytes := e.text.toUTF8.toList
  ptr + bytes.length ≤ d.data.length &&
  (d.data.drop ptr).take bytes.length == bytes &&
  ((d.exports.lookup e.name.toUTF8.toList).bind d.lookup).any fun leaf =>
    leaf.imports[idx]? == some stringFromMemory && leaf.arity == 0 &&
    leaf.code == (0,[(66,pack ptr),(66,pack bytes.length),(16,idx),(11,0)])

def request (ptr : Nat) (bytes : Bytes) :=
  Trace.request stringFromMemory [pack ptr,pack bytes.length] Trace.result

theorem decoded {e : Entry} {ptr idx : Nat} {bs md : Bytes}
    (ok : (ExportSlice.directory md bs).any (image e ptr idx) = true) :
    (∃ d, ExportSlice.directory md bs = some d ∧
      ptr + e.text.toUTF8.toList.length ≤ d.data.length ∧
      (d.data.drop ptr).take e.text.toUTF8.toList.length = e.text.toUTF8.toList) ∧
    ExportSlice.execute bs e.name.toUTF8.toList md [] = request ptr e.text.toUTF8.toList := by
  cases dir : ExportSlice.directory md bs with
  | none => simp [dir] at ok
  | some d =>
    simp only [dir,Option.any_some,image,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨bound,data⟩,leaf⟩ := ok
    refine ⟨⟨d,rfl,bound,data⟩,?_⟩
    have same : ExportSlice.read e.name.toUTF8.toList md bs =
        (d.exports.lookup e.name.toUTF8.toList).bind d.lookup := by
      simp [ExportSlice.read,dir]
    rw [← same] at leaf
    cases h : ExportSlice.read e.name.toUTF8.toList md bs with
    | none => rw [h] at leaf; contradiction
    | some f =>
      simp only [h,Option.any_some,Bool.and_eq_true,beq_iff_eq] at leaf
      obtain ⟨⟨link,arity⟩,code⟩ := leaf
      simp only [ExportSlice.execute,h,arity,code]
      exact CheckedView.call link 1 [] [pack e.text.toUTF8.toList.length,pack ptr]
        (fun _ => 0) rfl
end LiteralExport
