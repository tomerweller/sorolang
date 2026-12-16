import CheckedRank

namespace RankImage
open WasmDecode WasmExecution RankFrames CheckedRank WasmStorage
open WasmKeyMemory (Memory)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

structure Image where
  code : Body
  slots : List Import
  helper : Option CheckedRole.Helper
  links : Links

def decode (bs metadata : Bytes) : Option Image := do
  let dir ← ExportSlice.directory metadata bs
  let main ← dir.lookup (← dir.exports.lookup "has_role".toUTF8.toList)
  guard (main.arity == 2)
  let is := dir.imports
  guard (!(is.contains triple))
  let links := fun b => Links.mk b (is.idxOf hasKey) (is.idxOf fetch) (is.idxOf IndexedFrames.ttl)
  -- Choose a candidate at the end of the argument guards. The entire
  -- caller, including all three key constructions, is checked below.
  let first : Instruction ← main.code.2[21]?
  if first.1 == 16 then
    return ⟨main.code,is,none,links (.pushes first.2 (is.idxOf CheckedView.push))⟩
  let call : Instruction ← main.code.2[24]?
  let (16,j) := call | none
  let aux ← dir.lookup j
  guard (aux.arity == 3 && is.length ≤ j)
  let ptr ← WasmKeyMemory.check is 3 aux.code
  let slots := is ++ (List.replicate (j-is.length) ([],[],0) ++ [triple])
  return ⟨main.code,slots,some ⟨is,aux.code,ptr⟩,links (.localKey j)⟩

def helperOK : Builder → Option CheckedRole.Helper → Bool
  | .pushes ..,none => true
  | .localKey _,some d => WasmKeyMemory.check d.imports 3 d.body == some d.ptr
  | _,_ => false

def accepts (i : Image) : Bool :=
  let p := i.links
  linked i.slots p.build && i.slots[p.has]? == some hasKey &&
  i.slots[p.get]? == some fetch && i.slots[p.extend]? == some IndexedFrames.ttl &&
  helperOK p.build i.helper && i.code == (3,ops p ++ [(11,0)])

def trace (i : Image) (a r : Nat) : Trace := Id.run do
  let (11,0)::rev := i.code.2.reverse | return .invalid
  return run i.slots (fuel i.links) rev.reverse [] (CheckedRole.localArgs [a,r])

theorem sound (i : Image) (ok : accepts i = true) (a r : Nat)
    (ha : a &&& 255 = 77) (hr : IndexedFrames.symbol r) :
    Valid i.links.build i.helper ∧ trace i a r = requests i.links.build a r := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨build,has⟩,get⟩,extend⟩,valid⟩,code⟩ := ok
  constructor
  · generalize i.links.build = b, i.helper = d at valid ⊢
    cases b <;> cases d <;> simp_all [helperOK,Valid]
  · simp only [trace,code,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.reverse_reverse]
    exact runs (is := i.slots) (p := i.links) ⟨build,has,get,extend⟩
      (CheckedRole.localArgs [a,r]) ha hr

variable {m : Type → Type} [Monad m] [LawfulMonad m]
def execute (bs metadata : Bytes) (h : Host m) (a r : Nat) (mem : Memory) : m Nat :=
  match decode bs metadata with
  | none => h.invalid
  | some i => play (machine h i.helper) (trace i a r) (.probe,mem)

theorem composed (entry : Entry) (table : entry = reviewed)
    (bs metadata : Bytes) (ok : (decode bs metadata).any accepts = true)
    (s : Source m) (h : Host m) (o : Objects) (a r : String) (bad : m (Option WasmExpr.U))
    (c : Laws s h o a r bad) (mem : Memory) :
    (do s.enter "has_role" (a,r); execute bs metadata h (o.addr a) (o.sym r) mem) =
      (do let v ← checked bad (← CheckedRole.eval s entry (a,r)); pure (encode v)) := by
  cases dec : decode bs metadata with
  | none => simp [dec] at ok
  | some i =>
    rw [dec,Option.any_some] at ok
    obtain ⟨valid,eq⟩ := sound i ok _ _ c.address.1 c.symbol.1
    simp [execute,dec,eq,agreement c valid,table,CheckedRole.eval,reviewed]
    iterate 2 (congr 1; funext hit)
    cases hit <;> simp

theorem terminates (bs metadata : Bytes) (ok : (decode bs metadata).any accepts = true)
    (a r : Nat) (ha : a &&& 255 = 77) (hr : IndexedFrames.symbol r) :
    ∃ i, decode bs metadata = some i ∧ Valid i.links.build i.helper ∧ Ends (trace i a r) := by
  cases dec : decode bs metadata with
  | none => simp [dec] at ok
  | some i =>
    rw [dec,Option.any_some] at ok
    obtain ⟨valid,eq⟩ := sound i ok a r ha hr
    refine ⟨i,rfl,valid,?_⟩
    rw [eq]
    exact finishes _ _ _
end RankImage
