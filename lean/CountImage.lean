import CheckedCount
import IndexedImage
namespace CountImage
open WasmDecode WasmExecution WasmStorage CheckedCount CountFrames
open IndexedFrames (pair ttl symbol)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Image extends IndexedImage.Image where
  data : Bytes
  ptr : Nat
  idx : Nat

def initial (i : Image) : WasmKeyMemory.Memory := fun j => i.data[j]?.getD 0

def decodeAt (name : String) (arity literalPos helperPos : Nat) (bs metadata : Bytes) : Option Image := do
  let dir ← ExportSlice.directory metadata bs
  let main ← dir.lookup (← dir.exports.lookup name.toUTF8.toList)
  guard (main.arity == arity)
  let addr : Instruction ← main.code.2[literalPos]?
  let call : Instruction ← main.code.2[helperPos]?
  let (66,w) := addr | none
  let (16,j) := call | none
  let aux ← dir.lookup j
  let is := dir.imports
  guard (aux.arity == 2 && !(is.contains pair))
  let scratch ← WasmKeyMemory.check is 2 aux.code
  let links := IndexedFrames.Links.mk j (is.idxOf hasKey) (is.idxOf fetch) (is.idxOf ttl)
  return ⟨⟨main.code,⟨is,aux.code,scratch⟩,links⟩,dir.data,w / 2^32,is.idxOf fromBytes⟩

def decode := decodeAt "get_role_member_count" 1 13 17

def checks (i : Image) (n : Nat) (text : Bytes) : Bool :=
  let p := i.links
  let is := IndexedImage.slots i.toImage
  is[p.helper]? == some pair && is[p.has]? == some hasKey && is[p.get]? == some fetch &&
  is[p.extend]? == some ttl && is[i.idx]? == some fromBytes &&
  WasmKeyMemory.check i.helper.imports 2 i.helper.body == some i.helper.ptr &&
  decide (i.ptr+n ≤ i.helper.ptr) && decide (i.helper.ptr+16 ≤ 65536) &&
  bytes (initial i) i.ptr n == text

theorem checked (i : Image) (n : Nat) (text : Bytes) (ok : checks i n text = true) :
    KeyReady n text i.helper i.ptr (initial i) ∧
    IndexedFrames.Linked (IndexedImage.slots i.toImage) i.links ∧
    (IndexedImage.slots i.toImage)[i.idx]? = some fromBytes := by
  simp only [checks,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,link⟩,valid⟩,sep⟩,bound⟩,lit⟩ := ok
  exact ⟨⟨valid,sep,bound,lit⟩,⟨a,b,c,d⟩,link⟩

def accepts (i : Image) : Bool :=
  checks i 17 CheckedCount.literal && i.code == (4,caller i.links i.ptr i.idx ++ [(11,0)])

def trace (i : Image) (r : Nat) : Trace := Id.run do
  let (11,0)::rev := i.code.2.reverse | return .invalid
  return run (IndexedImage.slots i.toImage) 52 rev.reverse [] (CheckedRole.localArgs [r])

theorem sound (i : Image) (ok : accepts i = true) (r : Nat) (tag : symbol r) :
    Ready i.helper i.ptr (initial i) ∧ trace i r = count i.ptr r := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨good,code⟩ := ok
  obtain ⟨ready,base,link⟩ := checked _ _ _ good
  refine ⟨ready,?_⟩
  simp only [trace,code,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,List.reverse_reverse]
  exact count_run base link _ _ tag

variable {m : Type → Type} [Monad m] [LawfulMonad m]
def execute (bs metadata : Bytes) (h : Host m) (role : Nat) : m Nat :=
  match decode bs metadata with
  | none => h.invalid
  | some i => play (CheckedRole.dispatch pair h i.helper) (trace i role) (.probe,initial i)

theorem composed (entry : Entry) (table : entry = reviewed)
    (bs metadata : Bytes) (ok : (decode bs metadata).any accepts = true)
    (s : Source m) (h : Host m) (r : String) (role name vec : Nat) (bad : m (Option WasmExpr.U))
    (c : Laws s h r role name vec bad) :
    (do s.enter "get_role_member_count" r; execute bs metadata h role) =
      (do result bad (← eval s entry r)) := by
  cases dec : decode bs metadata with
  | none => simp [dec] at ok
  | some i =>
    rw [dec,Option.any_some] at ok
    obtain ⟨ready,eq⟩ := sound i ok _ c.tag
    simp [execute,dec,eq,agreement c ready,table,eval,CheckedRole.eval,reviewed]
    iterate 2 (congr 1; funext hit)
    cases hit <;> simp

theorem terminates (bs metadata : Bytes) (ok : (decode bs metadata).any accepts = true)
    (r : Nat) (tag : symbol r) :
    ∃ i, decode bs metadata = some i ∧ Ready i.helper i.ptr (initial i) ∧
      RankFrames.Ends (trace i r) := by
  cases dec : decode bs metadata with
  | none => simp [dec] at ok
  | some i =>
    rw [dec,Option.any_some] at ok
    obtain ⟨ready,eq⟩ := sound i ok r tag
    refine ⟨i,rfl,ready,?_⟩
    rw [eq]
    exact done _ _
end CountImage
