import CheckedGroups
namespace GroupImage
open WasmDecode WasmExecution WasmStorage GroupFrames CheckedGroups
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Image where
  leaf : ExportSlice.Leaf
  data : Bytes
  ptr : Nat
  links : Links

def initial (i : Image) : WasmKeyMemory.Memory := fun j => i.data[j]?.getD 0

def decode (bs metadata : Bytes) : Option Image := do
  let dir ← ExportSlice.directory metadata bs
  let main ← dir.lookup (← dir.exports.lookup "get_existing_roles".toUTF8.toList)
  guard (main.arity == 0)
  let addr : Instruction ← main.code.2[1]?
  let (66,w) := addr | none
  let is := main.imports
  return ⟨main,dir.data,w / 2^32,
    ⟨CheckedView.resolve main,is.idxOf CountFrames.fromBytes,is.idxOf IndexedFrames.ttl⟩⟩

def accepts (i : Image) : Bool :=
  let p := i.links
  let is := i.leaf.imports
  is[p.newVec]? == some CheckedView.vector && is[p.append]? == some CheckedView.push &&
  is[p.has]? == some hasKey && is[p.get]? == some fetch &&
  is[p.sym]? == some CountFrames.fromBytes && is[p.extend]? == some IndexedFrames.ttl &&
  decide (i.ptr+13 ≤ 65536) &&
  CheckedCount.bytes (initial i) i.ptr 13 == "ExistingRoles".toUTF8.toList &&
  i.leaf.code == (3,ops p i.ptr ++ [(11,0)])

def trace (i : Image) : Trace := Id.run do
  let (11,0)::rev := i.leaf.code.2.reverse | return .invalid
  return run i.leaf.imports 42 rev.reverse [] (fun _ => 0)

theorem sound (i : Image) (ok : accepts i = true) :
    Ready i.ptr (initial i) ∧ trace i = requests i.ptr := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,sym⟩,ttl⟩,bound⟩,lit⟩,code⟩ := ok
  refine ⟨⟨bound,lit⟩,?_⟩
  simp only [trace,code,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,List.reverse_reverse]
  exact runs (is := i.leaf.imports) (p := i.links) ⟨⟨a,b,c,d⟩,sym,ttl⟩ _ _

variable {m : Type → Type} [Monad m] [LawfulMonad m]
def execute (bs metadata : Bytes) (h : Host m) : m Nat :=
  match decode bs metadata with
  | none => h.invalid
  | some i => play h (trace i) (.probe,initial i)

theorem composed (entry : Entry) (table : entry = reviewed)
    (bs metadata : Bytes) (ok : (decode bs metadata).any accepts = true)
    (s : Source m) (h : Host m) (vec : List String → Nat) (name : Nat)
    (c : Laws s h vec name) :
    (do s.enter "get_existing_roles" (); execute bs metadata h) =
      (do return vec (← eval s entry)) := by
  cases dec : decode bs metadata with
  | none => simp [dec] at ok
  | some i =>
    rw [dec,Option.any_some] at ok
    obtain ⟨ready,eq⟩ := sound i ok
    simp [execute,dec,eq,agreement c ready,table,eval,CheckedRole.eval,reviewed]
    iterate 2 (congr 1; funext hit)
    cases hit <;> simp

theorem terminates (bs metadata : Bytes) (ok : (decode bs metadata).any accepts = true) :
    ∃ i, decode bs metadata = some i ∧ Ready i.ptr (initial i) ∧ RankFrames.Ends (trace i) := by
  cases dec : decode bs metadata with
  | none => simp [dec] at ok
  | some i =>
    rw [dec,Option.any_some] at ok
    obtain ⟨ready,eq⟩ := sound i ok
    refine ⟨i,rfl,ready,?_⟩
    rw [eq]
    exact done _
end GroupImage
