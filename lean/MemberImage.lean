import CheckedMember
import CountImage
namespace MemberImage
open WasmExecution MemberFrames CheckedMember
open CountImage (Image initial)
open WasmExpr (U pack)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def decode := CountImage.decodeAt "get_role_member" 2 28 32

def links (i : Image) : Links :=
  let is := i.helper.imports
  ⟨i.links,i.idx,is.idxOf newMap,is.idxOf insert,is.idxOf MemberFrames.fail⟩

def accepts (i : Image) : Bool :=
  let p := links i
  let is := IndexedImage.slots i.toImage
  CountImage.checks i 12 text &&
  is[p.empty]? == some newMap && is[p.put]? == some insert &&
  is[p.abort]? == some MemberFrames.fail && i.code == (5,ops p i.ptr ++ [(11,0)])

def trace (i : Image) (r n : Nat) : Trace := Id.run do
  let (11,0)::rev := i.code.2.reverse | return .invalid
  return run (IndexedImage.slots i.toImage) 60 rev.reverse [] (CheckedRole.localArgs [r,n])

theorem sound (i : Image) (ok : accepts i = true) (r : Nat) (n : U) (tag : IndexedFrames.symbol r) :
    Ready i.helper i.ptr (initial i) ∧
    trace i r (pack n.val) = requests i.ptr r (pack n.val) := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨good,empty⟩,put⟩,abort⟩,code⟩ := ok
  obtain ⟨ready,base,sym⟩ := CountImage.checked _ _ _ good
  refine ⟨ready,?_⟩
  simp only [trace,code,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,List.reverse_reverse]
  have word : pack n.val % 2^32 = 4 := by unfold pack; omega
  exact runs (is := IndexedImage.slots i.toImage) (p := links i)
    ⟨base,sym,empty,put,abort⟩ i.ptr (CheckedRole.localArgs [r,pack n.val]) tag word

variable {m : Type → Type} [Monad m] [LawfulMonad m]
def execute (bs metadata : WasmDecode.Bytes) (h : Host m) (r n : Nat) : m Nat :=
  match decode bs metadata with
  | none => h.invalid
  | some i => play (CheckedRole.dispatch IndexedFrames.pair h i.helper) (trace i r n) (none,initial i)

theorem composed (entry : Entry) (table : entry = reviewed)
    (bs metadata : WasmDecode.Bytes) (ok : (decode bs metadata).any accepts = true)
    (s : Source m) (h : Host m) (o : Objects) (r : String) (n : U)
    (c : Laws s h o ⟨r,n⟩)
    (stop : ∀ k l : String → m Nat, (s.missing 2002 >>= k) = (s.missing 2002 >>= l)) :
    (do s.enter "get_role_member" ⟨r,n⟩; execute bs metadata h o.role (pack n.val)) =
      (do return o.addr (← eval s entry r n)) := by
  cases dec : decode bs metadata with
  | none => simp [dec] at ok
  | some i =>
    rw [dec,Option.any_some] at ok
    obtain ⟨ready,eq⟩ := sound i ok _ n c.tag
    simp [execute,dec,eq,agreement c ready stop,table,eval,reviewed]
    iterate 2 (congr 1; funext hit)
    cases hit <;> simp

theorem terminates (bs metadata : WasmDecode.Bytes) (ok : (decode bs metadata).any accepts = true)
    (r : Nat) (n : U) (tag : IndexedFrames.symbol r) :
    ∃ i, decode bs metadata = some i ∧ Ready i.helper i.ptr (initial i) ∧
      RankFrames.Ends (trace i r (pack n.val)) := by
  cases dec : decode bs metadata with
  | none => simp [dec] at ok
  | some i =>
    rw [dec,Option.any_some] at ok
    obtain ⟨ready,eq⟩ := sound i ok r n tag
    refine ⟨i,rfl,ready,?_⟩
    rw [eq]
    exact done _ _ _
end MemberImage
