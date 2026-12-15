import TransferFields
namespace TransferKind
open WasmExecution WasmDecode
open WasmExpr (shortSymbol pack)
open EmptySeeds (itemFn lengthFn)
open RankFrames (load)
open CheckedView (call const_run)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
variable {i : Image}
theorem payload_run (h : Links i) (f : Nat) (tail : Ops) (l : Locals) :
    run i.shared.slots (f+9) (payload i ++ tail) [] l = .request itemFn [l 7,pack 1] fun w =>
      if w &&& 255 = 77 then run i.shared.slots (f+1) tail [] l else .trap := by
  simp only [payload,List.cons_append,List.nil_append]
  rw [load _ (f+8),const_run _ (f+7),call h.get (f+6) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  refine Eq.trans (b := if (if w &&& 255 = 77 then 0 else 1 : Nat) = 0 then
    run i.shared.slots (f+1) tail [] l else .trap) ?_ ?_
  · rfl
  by_cases tag : w &&& 255 = 77 <;> simp [tag]
theorem length_run (h : Links i) (f n : Nat) (tail : Ops) (l : Locals) :
    run i.shared.slots (f+6)
      ([(32,7),(16,i.len),(66,n),(82,0),(4,64),(0,0),(11,0)] ++ tail) [] l =
    .request lengthFn [l 7] fun w => if w = n then run i.shared.slots (f+1) tail [] l else .trap := by
  simp only [List.cons_append,List.nil_append]
  rw [load _ (f+5),call h.len (f+4) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  refine Eq.trans (b := if (if w = n then 0 else 1 : Nat) = 0 then
    run i.shared.slots (f+1) tail [] l else .trap) ?_ ?_
  · rfl
  by_cases eq : w = n <;> simp [eq]
def outcome (l : Locals) (w : Nat) :=
  if w%2^32 = 0 then fields (l 0) (l 1) (l 4) else Trace.result 2
theorem hit_run (h : Links i) (f w : Nat) (del : Bool) (l : Locals) :
    run i.shared.slots (f+44) (hit i del w ++ finish i) [] l =
      sized (l 7) del (outcome l w) := by
  rw [hit,List.append_assoc,List.append_assoc,length_run h (f+38),sized]
  apply congrArg (Trace.request _ _)
  funext n
  cases del <;> simp only [Bool.false_eq_true,↓reduceIte,List.nil_append,List.cons_append]
  · rw [const_run _ (f+38),finish_run h (f+8)]
    rfl
  · rw [payload_run h (f+30)]
    simp only [const_run _ (f+30),finish_run h f,outcome]
theorem arm_run (h : Links i) (f j w z : Nat) (name : String) (del : Bool)
    (miss : Ops) (l : Locals) (next : Trace)
    (splitEq : arms 0 [] none (rest i del z miss ++ finish i) =
      some (hit i del z,miss,finish i))
    (cont : ∀ k, run i.shared.slots (f+44+k) (miss ++ finish i) [] (update l j w) = next) :
    run i.shared.slots (f+55) (arm i j name del z miss ++ finish i) [w] l =
    UnionTag.test w (shortSymbol name)
      (sized (update l j w 7) del (outcome (update l j w) z)) next := by
  rw [arm,List.append_assoc,List.cons_append]
  apply UnionTag.cases_run h.cmp (f+44) _ _ _ _ _ _ _ _ splitEq
  · intro k
    rw [show f+44+k = f+k+44 by omega]
    exact hit_run h _ _ _ _
  · exact cont
end TransferKind
