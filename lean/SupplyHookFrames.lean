import SupplyHook
namespace SupplyHook
open WasmDecode WasmExecution
open WideCompare (saved cmp)
open Nonnegative (denied)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
section Compare
variable {slots : List Import}
theorem branch (f j x y code : Nat) (tail : Ops) (l : Locals) :
    run slots (f+10) (leOps j code tail) [y,x] l =
      if (if (x ||| y) &&& 64 = 0 then 1 else 0 : Nat) = 0 then
        run slots f ((16,8)::(66,0)::(87,0)::(Nonnegative.guardOps 1 code ++ tail)) [y,x] (saved l j x y)
      else run slots f ((87,0)::(Nonnegative.guardOps 1 code ++ tail)) [y,x] (saved l j x y) := by
  let u := saved l j x y
  refine Eq.trans (b := if (if (x ||| u (j+1)) &&& 64 = 0 then 1 else 0 : Nat) = 0 then
    run slots f ((16,8)::(66,0)::(87,0)::(Nonnegative.guardOps 1 code ++ tail)) [u (j+1),u j] u
    else run slots f ((87,0)::(Nonnegative.guardOps 1 code ++ tail)) [u (j+1),u j] u) ?_ ?_
  · rfl
  rw [show u (j+1) = y by simp [u,saved,update],show u j = x by simp [u,saved,update]]
theorem signedStep (x y : Nat) (l : Locals) :
    next Outcome.ok (87,0) [y,x] l = .ok [if signed64 x ≤ signed64 y then 1 else 0] l := rfl
theorem selectArm (fail : slots[1]? = some MemberFrames.fail) (f x y code : Nat) (tail : Ops) (l : Locals) :
    run slots (f+6) ((87,0)::(Nonnegative.guardOps 1 code ++ tail)) [y,x] l =
      if signed64 x ≤ signed64 y then run slots (f+3) tail [] l else denied code := by
  rw [run_succ,transition,signedStep]
  exact Nonnegative.decision fail f code tail l (signed64 x ≤ signed64 y)
  all_goals simp
theorem le_run (fail : slots[1]? = some MemberFrames.fail) (compare : slots[8]? = some cmp)
    (f j x y code : Nat) (tail : Ops) (l : Locals) (next : Trace)
    (done : ∀ k, run slots (f+3+k) tail [] (saved l j x y) = next) :
    run slots (f+18) (leOps j code tail) [y,x] l = le x y code next := by
  rw [branch (f+8),selectArm fail (f+2),WideCompare.call_run compare (f+7),le,done 2]
  by_cases small : (x ||| y) &&& 64 = 0
  · simp [small]
  simp only [small,↓reduceIte]
  apply congrArg (Trace.request _ _)
  funext r
  rw [WideCompare.constant slots (f+6),selectArm fail f,show signed64 0 = 0 by decide,done 0]
theorem one {j : Nat} {fn : Import} (link : slots[j]? = some fn) (arity : fn.2.2 = 1)
    (f x : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    run slots (f+1) ((16,j)::tail) (x::s) l =
      .request fn [x] fun r => run slots f tail (r::s) l := by
  rw [run_succ,transition,link]
  simp [arity]
theorem two {j : Nat} {fn : Import} (link : slots[j]? = some fn) (arity : fn.2.2 = 2)
    (f x y : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    run slots (f+1) ((16,j)::tail) (y::x::s) l =
      .request fn [x,y] fun r => run slots f tail (r::s) l := by
  rw [run_succ,transition,link]
  simp [arity]
theorem arithmetic_run {up down j : Nat} {fn : Import}
    (w : slots[up]? = some wide) (n : slots[down]? = some thin)
    (link : slots[j]? = some fn) (arity : fn.2.2 = 2)
    (f x y : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    run slots (f+5) ((16,up)::(32,y)::(16,up)::(16,j)::(16,down)::tail) (x::s) l =
      arithmetic fn x (l y) fun r => run slots f tail (r::s) l := by
  simp only [one w rfl (f+4),RankFrames.load slots (f+3),one w rfl (f+2),
    two link arity (f+1),one n rfl f,arithmetic]
end Compare
theorem math_run {j : Nat} {fn : Import} (link : slots[j]? = some fn) (arity : fn.2.2 = 2)
    (f x y : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    run slots (f+5) ((16,76)::(32,y)::(16,76)::(16,j)::(16,77)::tail) (x::s) l =
      arithmetic fn x (l y) fun r => run slots f tail (r::s) l :=
  arithmetic_run (up := 76) (down := 77) rfl rfl link arity f x y tail s l
theorem store_run (f x y : Nat) (l : Locals) :
    run slots (f+4) store [y,x] l = write x y := by
  rw [store,two (slots := slots) (j := 40) (fn := SupplyPreset.save) rfl rfl (f+3)]
  rfl
theorem destroy_run (f : Nat) (l : Locals) :
    run slots (f+30) destroyOps [] l = destroy (l 2) (l 1) (l 5) := by
  rw [destroyOps,RankFrames.load _ (f+29),RankFrames.load _ (f+28),destroy]
  apply le_run (slots := slots) rfl rfl (f+10)
  intro k
  rw [show f+10+3+k = f+k+13 by omega]
  simp only [List.cons_append,List.nil_append,RankFrames.load slots (f+k+12),
    RankFrames.load slots (f+k+11),math_run (j := 15) (fn := sub) rfl rfl (f+k+6),
    store_run (f+k+2)]
  rfl
theorem check_run (f z : Nat) (l : Locals) :
    run slots (f+26) checkOps [z] l =
      .request limit [l 2] fun v => le z v 394 (write (l 2) z) := by
  refine Eq.trans (b := Trace.request limit [l 2] fun v =>
    run slots (f+23) (leOps 9 394 ((32,2)::(32,8)::store)) [v,z] (update l 8 z)) ?_ ?_
  · rw [checkOps,SetterFrames.tee slots (f+25),RankFrames.load slots (f+24),
      one (slots := slots) (j := 36) (fn := limit) rfl rfl (f+23)]
    rfl
  apply congrArg (Trace.request _ _)
  funext v
  apply le_run (slots := slots) rfl rfl (f+5)
  intro k
  rw [show f+5+3+k = f+k+8 by omega,RankFrames.load slots (f+k+7),
    RankFrames.load slots (f+k+6),store_run (f+k+2)]
  rfl
theorem plus_run (f : Nat) (l : Locals) :
    run slots (f+32) plusOps [] l = increase (l 2) (l 1) (l 5) := by
  simp only [plusOps,List.cons_append,List.nil_append,RankFrames.load slots (f+31),
    math_run (j := 16) (fn := add) rfl rfl (f+26)]
  rw [increase]
  apply congrArg (arithmetic _ _ _)
  funext z
  exact check_run f z l
theorem create_run (f : Nat) (l : Locals) :
    run slots (f+59) createOps [] l = createTrace (l 2) (l 1) (l 5) := by
  refine Eq.trans (b := Trace.request join2 [2^63-1,2^64-1] fun max =>
    arithmetic sub max (l 5) fun room =>
      run slots (f+50) (leOps 6 391 plusOps) [room,l 1] l) ?_ ?_
  · simp only [createOps,List.cons_append,List.nil_append,RankFrames.load slots (f+58),
      WideCompare.constant slots (f+57),WideCompare.constant slots (f+56),
      two (slots := slots) (j := 14) (fn := join2) rfl rfl (f+55),math_run (j := 15) (fn := sub) rfl rfl (f+50)]
  unfold createTrace
  apply congrArg (Trace.request _ _)
  funext max
  apply congrArg (arithmetic _ _ _)
  funext room
  apply le_run (slots := slots) rfl rfl (f+32)
  intro k
  rw [show f+32+3+k = f+k+3+32 by omega,plus_run (f+k+3)]
  rfl
theorem record_run (tail : Ops) (l : Locals) (tag : l 0 &&& 255 = 76) :
    run slots 120 (EmptyHook.record ++ tail) [] l = run slots 114 tail [] l := by
  refine Eq.trans (b := if (if l 0 &&& 255 = 76 then 0 else 1 : Nat) = 0 then
    run slots 114 tail [] l else .trap) ?_ ?_
  · rfl
  rw [tag]; rfl
theorem sound {i : Image} {create : Bool} (ok : accepts create i = true)
    (a w t : Nat) (ha : a &&& 255 = 76) (hw : EmptyHook.tagged w) (ht : t &&& 255 = 77) :
    trace i a w t = requests create w t ∧
    (∀ x, helper i.widenBody x = widen x) ∧ (∀ x, helper i.narrowBody x = narrow x) := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨main,up⟩,down⟩ := ok
  refine ⟨?_,up.symm ▸ wide_run,down.symm ▸ narrow_run⟩
  let l := CheckedRole.localArgs [a,w,t]
  let u := update l 3 (l 1 &&& 255)
  have start : trace i a w t = run slots 120 (ops create) [] l := by simp [trace,main,l]
  rw [start,ops,record_run _ l ha,EmptyHook.number_run _ l _ hw 102,
    RemovalCallers.addr_run _ 96 2 u _ ht,RankFrames.load _ 96,
    CheckedView.call (is := slots) (i := 35) (fn := controller) rfl 95 _ _ _ rfl,requests]
  apply congrArg (Trace.request _ _)
  funext c
  rw [CheckedView.call (is := slots) (i := 2) (fn := CheckedAdmin.auth) rfl 94 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext _
  rw [SetterFrames.drop_run _ 93,RankFrames.load _ 92]
  apply Nonnegative.guard_run (is := slots) (fn := 8) (err := 1) rfl rfl 77 4 w 390
  intro k
  rw [show 77+3+k = k+80 by omega,RankFrames.load _ (k+79),
    CheckedView.call (is := slots) (i := 37) (fn := count) rfl (k+78) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext b
  rw [MemberFrames.setLocal slots (k+77)]
  cases create <;> simp only [Bool.false_eq_true,↓reduceIte]
  · rw [destroy_run (k+47)]
    rfl
  · rw [create_run (k+18)]
    rfl
end SupplyHook
