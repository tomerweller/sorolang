import TransferMatch
namespace TransferKind
open WasmExecution WasmDecode
open WasmExpr (shortSymbol pack)
open EmptySeeds (itemFn lengthFn)
open RankFrames (load)
open CheckedView (call const_run)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
structure Links (i : Image) : Prop where
  permit : i.shared.slots[i.j]? = some TransferKind.permit
  len : i.shared.slots[i.len]? = some lengthFn
  get : i.shared.slots[i.get]? = some itemFn
  cmp : i.shared.slots[i.cmp]? = some WideCompare.cmp
  field : i.shared.slots[i.field]? = some fieldFn
  fail : i.shared.slots[i.fail]? = some MemberFrames.fail
variable {i : Image}
theorem check_run (h : Links i) (f w : Nat) (l : Locals) :
    run i.shared.slots (f+5) (checkOps i) [w] l = checked w := by
  refine Eq.trans (b := if (if w = 0 then 1 else 0 : Nat) = 0 then Trace.result 2
    else run i.shared.slots (f+2) [(16,i.fail),(0,0),(66,2)] [MemberFrames.errorWord 388] l) ?_ ?_
  · rfl
  rw [call h.fail (f+1) _ _ _ rfl,checked]
  by_cases hw : w = 0
  · simp only [hw,↓reduceIte,show (1:Nat) ≠ 0 by decide]
    rfl
  simp [hw]
theorem project_run (h : Links i) (f arg tmp : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    run i.shared.slots (f+10) (project i arg tmp ++ tail) s l =
      .request fieldFn [l arg,shortSymbol "address"] fun w =>
        if w &&& 255 = 77 then run i.shared.slots f tail (w::s) (update l tmp w) else .trap := by
  simp only [project,List.cons_append,List.nil_append]
  rw [load _ (f+9),const_run _ (f+8)]
  refine Eq.trans (SetterFrames.keep h.field (f+7) _ [shortSymbol "address",l arg] s l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext w
  let u := update l tmp w
  refine Eq.trans (b := if (if w &&& 255 = 77 then 0 else 1 : Nat) = 0 then
    run i.shared.slots f tail (u tmp::s) u else .trap) ?_ ?_
  · rfl
  rw [show u tmp = w by simp [u,update]]
  by_cases tag : w &&& 255 = 77 <;> simp [tag,u]
theorem ordinary_run (h : Links i) (f : Nat) (l : Locals) :
    run i.shared.slots (f+27) (ordinary i ++ checkOps i) [] l = fields (l 0) (l 1) (l 4) := by
  simp only [ordinary,List.cons_append,List.append_assoc,List.nil_append]
  rw [load _ (f+26),project_run h (f+16),fields]
  apply congrArg (Trace.request _ _)
  funext x
  split
  · rw [project_run h (f+6)]
    apply congrArg (Trace.request _ _)
    funext y
    split
    · rw [call h.permit (f+5) _ _ _ rfl]
      apply congrArg (Trace.request _ _)
      funext w
      exact check_run h f w _
    · rfl
  · rfl
theorem finish_split (i : Image) (f w : Nat) (l : Locals) :
    run i.shared.slots (f+3) (finish i) [w] l =
      if w%2^32 = 0 then run i.shared.slots f (ordinary i ++ checkOps i) [] (update l 12 w)
      else run i.shared.slots f ((66,1)::checkOps i) [] (update l 12 w) := rfl
theorem finish_run (h : Links i) (f w : Nat) (l : Locals) :
    run i.shared.slots (f+30) (finish i) [w] l =
      if w%2^32 = 0 then fields (l 0) (l 1) (l 4) else .result 2 := by
  rw [finish_split i (f+27),ordinary_run h f,const_run _ (f+26),check_run h (f+21)]
  rfl
end TransferKind
