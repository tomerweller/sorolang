import RelationPayload
namespace RelationCases
open WasmExecution WasmDecode RelationPayload
open WasmExpr (shortSymbol)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

inductive Label where
  | direct (name : String)
  | literal (ptr : Nat) (name : String)
structure Arm where
  label : Label
  tmp : Nat
  out : Nat
  custom : Bool
def test (a : Arm) (w : Nat) (hit miss : Trace) := match a.label with
  | .direct name => UnionTag.test w (shortSymbol name) hit miss
  | .literal ptr name => LongUnionTag.test ptr name.length w hit miss
def compareOps (p : Slots) (a : Arm) := match a.label with
  | .direct name => UnionTag.ops a.tmp (shortSymbol name) p.cmp
  | .literal ptr name => LongUnionTag.ops ptr name.length p.sym a.tmp p.cmp
def rest (yes no : Ops) : Ops := yes ++ (5,0)::(no ++ [(11,0)])
def casesOps (p : Slots) (v : Nat) : List Arm → Ops
  | [] => [(0,0)]
  | a::as =>
    let no := if as.isEmpty then [(0,0)] else (32,v-1)::casesOps p v as
    compareOps p a ++ (4,126)::rest (payload p v a.out a.custom) no
def trace (v w : Nat) : List Arm → Trace
  | [] => .trap
  | a::as => test a w (requests v a.custom) (trace v w as)

-- Check all nested splits once on the actual instruction lists. The
-- induction below does not assume an arbitrary concatenation is balanced.
def valid (p : Slots) (v : Nat) : List Arm → Bool
  | [] => true
  | a::as =>
    let yes := payload p v a.out a.custom
    let no := if as.isEmpty then [(0,0)] else (32,v-1)::casesOps p v as
    decide (v < a.tmp) && decide (v < a.out) &&
      arms 0 [] none (rest yes no) == some (yes,no,[]) && valid p v as

theorem runs {is : List Import} {p : Slots} (h : Links is p) (v : Nat)
    (as : List Arm) (ok : valid p v as = true) (l : Locals) (f : Nat) :
    run is (f+29+18*as.length) (casesOps p v as) [l (v-1)] l = trace (l v) (l (v-1)) as := by
  induction as generalizing f l with
  | nil => rfl
  | cons a as ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨⟨lt,out⟩,cut⟩,tail⟩ := ok
    let no : Ops := if as.isEmpty then [(0,0)] else (32,v-1)::casesOps p v as
    let n := f+29+18*as.length
    have hit (u : Locals) (eq : u v = l v) (k : Nat) :
        run is (n+1+k) (payload p v a.out a.custom ++ []) [] u = requests (l v) a.custom := by
      rw [List.append_nil,show n+1+k = f+18*as.length+1+k+29 by unfold n; omega,
        RelationPayload.runs h _ _ _ out,eq]
    have miss (u : Locals) (eq : u v = l v) (tag : u (v-1) = l (v-1)) (k : Nat) :
        run is (n+1+k) (no ++ []) [] u = trace (l v) (l (v-1)) as := by
      rw [List.append_nil,show n+1+k = f+k+29+18*as.length+1 by unfold n; omega]
      cases as with
      | nil => rfl
      | cons b bs =>
        simp only [no,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte]
        rw [RankFrames.load _ (f+k+29+18*(b::bs).length),ih tail u (f+k),eq,tag]
    rw [casesOps,trace,show f+29+18*(a::as).length = n+18 by simp [n]; omega]
    cases label : a.label with
    | direct name =>
      simp only [compareOps,test,label]
      apply UnionTag.cases_run h.cmp (n+7) _ _ _ _ _ _ _ _ cut
      · intro k
        rw [show n+7+k = n+1+(6+k) by omega]
        exact hit _ (by simp [update,show v ≠ a.tmp by omega]) _
      · intro k
        rw [show n+7+k = n+1+(6+k) by omega]
        exact miss _ (by simp [update,show v ≠ a.tmp by omega])
          (by simp [update,show v-1 ≠ a.tmp by omega]) _
    | literal ptr name =>
      simp only [compareOps,test,label]
      apply LongUnionTag.cases_run h.cmp h.sym _ _ (n+1) _ _ _ _ _ _ _ cut
      · intro b k
        exact hit _ (by simp [WideCompare.saved,update,show v ≠ a.tmp by omega,
          show v ≠ a.tmp+1 by omega]) k
      · intro b k
        exact miss _ (by simp [WideCompare.saved,update,show v ≠ a.tmp by omega,
          show v ≠ a.tmp+1 by omega]) (by simp [WideCompare.saved,update,
          show v-1 ≠ a.tmp by omega,show v-1 ≠ a.tmp+1 by omega]) k
end RelationCases
