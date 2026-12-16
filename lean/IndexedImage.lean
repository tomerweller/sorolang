import CheckedRole
namespace IndexedImage
open WasmDecode WasmExecution IndexedFrames CheckedRole WasmStorage
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Image where
  code : Body
  helper : Helper
  links : Links

def decode (bs metadata : Bytes) : Option Image := do
  let dir ← ExportSlice.directory metadata bs
  let main ← dir.lookup (← dir.exports.lookup "get_role_admin".toUTF8.toList)
  guard (main.arity == 1)
  -- The index is an untrusted candidate. The body check below verifies
  -- the opcode and all three occurrences of this local call.
  let op : WasmDecode.Instruction ← main.code.2[15]?
  let (16,j) := op | none
  let aux ← dir.lookup j
  guard (aux.arity == 2)
  let is := dir.imports
  guard (is.length ≤ j && !(is.contains pair))
  let ptr ← WasmKeyMemory.check is 2 aux.code
  return ⟨main.code,⟨is,aux.code,ptr⟩,⟨j,is.idxOf hasKey,is.idxOf fetch,is.idxOf ttl⟩⟩

-- Give the stack interpreter a dispatch slot for the checked local body.
-- Unrelated locals are unreachable: the full code comparison fixes all calls.
def slots (i : Image) : List Import :=
  let is := i.helper.imports
  is ++ (List.replicate (i.links.helper-is.length) ([],[],0) ++ [pair])

def accepts (i : Image) : Bool :=
  let p := i.links
  let is := slots i
  is[p.helper]? == some pair && is[p.has]? == some hasKey &&
  is[p.get]? == some fetch && is[p.extend]? == some ttl &&
  WasmKeyMemory.check i.helper.imports 2 i.helper.body == some i.helper.ptr &&
  i.code == (4,ops p key 1537920 1555200 ++ [(11,0)])

def trace (i : Image) (role : Nat) : Trace := Id.run do
  let (11,0)::rev := i.code.2.reverse | return .invalid
  return run (slots i) 51 rev.reverse [] (fun j => [role][j]?.getD 0)

theorem sound (i : Image) (ok : accepts i = true) (role : Nat) (tag : symbol role) :
    Valid i.helper ∧ trace i role = requests key role 1537920 1555200 := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,valid⟩,code⟩ := ok
  refine ⟨valid,?_⟩
  simp only [trace,code,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,List.reverse_reverse]
  exact runs (is := slots i) (p := i.links) ⟨a,b,c,d⟩ key _ _ role tag

variable {m : Type → Type} [Monad m] [LawfulMonad m]
def execute (bs metadata : Bytes) (h : Host m) (role : Nat) (mem : WasmKeyMemory.Memory) : m Nat :=
  match decode bs metadata with
  | none => h.invalid
  | some i => play (machine h i.helper) (trace i role) (.probe,mem)

theorem composed (entry : Entry) (table : entry = reviewed)
    (bs metadata : Bytes) (ok : (decode bs metadata).any accepts = true)
    (s : Source m) (h : Host m) (enc vec : String → Nat) (c : Laws s h enc vec)
    (role : String) (mem : WasmKeyMemory.Memory) :
    (do s.enter "get_role_admin" role; execute bs metadata h (enc role) mem) =
      (do let v ← eval s entry role; pure ((v.map enc).getD 2)) := by
  cases dec : decode bs metadata with
  | none => simp [dec] at ok
  | some i =>
    rw [dec,Option.any_some] at ok
    obtain ⟨valid,eq⟩ := sound i ok _ (c.tag role)
    simp [execute,dec,eq,agreement c valid,table,eval,reviewed]
    iterate 2 (congr 1; funext a)
    cases a <;> simp

theorem terminates (bs metadata : Bytes) (ok : (decode bs metadata).any accepts = true)
    (role : Nat) (tag : symbol role) :
    ∃ i, decode bs metadata = some i ∧ Valid i.helper ∧
      Terminates (fun _ _ _ => True) (trace i role) := by
  cases dec : decode bs metadata with
  | none => simp [dec] at ok
  | some i =>
    rw [dec,Option.any_some] at ok
    obtain ⟨valid,eq⟩ := sound i ok role tag
    refine ⟨i,rfl,valid,?_⟩
    rw [eq]
    exact finishes _ _ _ _
end IndexedImage
