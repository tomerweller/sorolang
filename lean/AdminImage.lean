import AdminFrames
namespace AdminImage
open WasmDecode WasmExecution WasmStorage CheckedAdmin AdminFrames
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Image where
  helper : ExportSlice.Leaf
  index : Nat
  links : Links
  slots : List Import
  code : Ops
  tail : Ops

-- Preserve local indices and arities for the caller continuation. Only the
-- selected private function is interpreted here; other locals need proofs
-- of their own before a suffix can be certified.
def decode (c : Caller) (bs metadata : Bytes) : Option Image := do
  let dir ← ExportSlice.directory metadata bs
  let main ← dir.lookup (← dir.exports.lookup (expected c).name.toUTF8.toList)
  guard (main.arity == (expected c).params.length && dest c < main.arity + main.code.1)
  let (11,0)::rev := main.code.2.reverse | none
  let code := rev.reverse
  let op : Instruction ← code[(guards c).length]?
  let (16,j) := op | none
  let aux ← dir.lookup j
  guard (aux.arity == 0 && !(dir.imports.any fun x => x.1.isEmpty))
  let locals := dir.arities.zipIdx.map fun (arity,k) =>
    if dir.imports.length+k == j then marker else ([],(toString k).toUTF8.toList,arity)
  let links := Links.mk (CheckedView.resolve aux) (dir.imports.idxOf MemberFrames.fail)
    (dir.imports.idxOf auth)
  return ⟨aux,j,links,dir.imports ++ locals,code,code.drop ((guards c).length+2)⟩

def accepts (c : Caller) (i : Image) : Bool :=
  let p := i.links
  let is := i.helper.imports
  is[p.newVec]? == some CheckedView.vector && is[p.append]? == some CheckedView.push &&
  is[p.has]? == some hasKey && is[p.get]? == some fetch &&
  is[p.abort]? == some MemberFrames.fail && is[p.authorize]? == some auth &&
  i.helper.code == (3,ops p ++ [(11,0)]) &&
  i.slots[i.index]? == some marker && i.code == callerOps c i.index i.tail

def helperTrace (i : Image) : Trace := Id.run do
  let (11,0)::rev := i.helper.code.2.reverse | return .invalid
  return run i.helper.imports 23 rev.reverse [] (fun _ => 0)

def callerTrace (c : Caller) (i : Image) (l : Locals) (f : Nat) :=
  run i.slots (f+2+steps c) i.code [] l
def rest (c : Caller) (i : Image) (l : Locals) (f a : Nat) :=
  run i.slots f i.tail [] (update (locals c l) (dest c) a)

theorem sound (c : Caller) (i : Image) (ok : accepts c i = true) (l : Locals)
    (args : valid c l) (f : Nat) :
    helperTrace i = requests ∧
    callerTrace c i l f = .request marker [] (rest c i l f) := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨v,p⟩,b⟩,g⟩,fail⟩,authorize⟩,body⟩,link⟩,code⟩ := ok
  constructor
  · simp only [helperTrace,body,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.reverse_reverse]
    exact runs (is := i.helper.imports) (p := i.links) ⟨⟨v,p,b,g⟩,fail,authorize⟩ _
  · rw [callerTrace,code]
    exact caller_run link c f l i.tail args

variable {m : Type → Type} [Monad m] [LawfulMonad m]

-- Execute the private frame with fresh locals, then resume the actual
-- caller continuation. The suffix interpreter is an explicit parameter.
def invoke (h : Host m) (i : Image) (resume : Trace → m Nat) : Trace → m Nat
  | .request fn [] k => if fn = marker then do
      let a ← play h (helperTrace i) none
      resume (k a)
    else h.invalid
  | _ => h.invalid

theorem throughCall (c : Caller) (entry : Prefix) (table : entry = expected c)
    (i : Image) (ok : accepts c i = true) (l : Locals) (args : valid c l)
    (s : Source m) (h : Host m) (addr : String → Nat) (laws : Laws s h addr)
    (stop : ∀ k t : String → m Nat, (s.missing 2001 >>= k) = (s.missing 2001 >>= t))
    (f : Nat) (resume : Trace → m Nat) :
    invoke h i resume (callerTrace c i l f) =
      (do let a ← eval s entry.helper; resume (rest c i l f (addr a))) := by
  obtain ⟨helper,caller⟩ := sound c i ok l args f
  have e : entry.helper = reviewed := by rw [table]; cases c <;> rfl
  simp only [caller,invoke,↓reduceIte,helper,agreement s h addr laws stop,e,bind_assoc,pure_bind]

theorem finishes (c : Caller) (i : Image) (ok : accepts c i = true) (l : Locals)
    (args : valid c l) (f : Nat) :
    RankFrames.Ends (helperTrace i) ∧
    callerTrace c i l f = .request marker [] (rest c i l f) := by
  obtain ⟨eq,caller⟩ := sound c i ok l args f
  rw [eq]
  exact ⟨done,caller⟩
end AdminImage
