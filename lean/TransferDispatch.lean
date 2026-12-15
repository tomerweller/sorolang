import TransferCases
namespace TransferKind
open WasmExecution WasmDecode
open WasmExpr (shortSymbol pack)
open RankFrames (load)
open CheckedView (call const_run)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
variable {i : Image}

def lastTrace (v w : Nat) :=
  UnionTag.test w (shortSymbol "Recovery") (sized v false (.result 2)) .trap
def forcedTrace (v w : Nat) :=
  UnionTag.test w (shortSymbol "Forced") (sized v false (.result 2)) (lastTrace v w)
def delegateTrace (v w : Nat) (next : Trace) :=
  UnionTag.test w (shortSymbol "Delegated") (sized v true next) (forcedTrace v w)

theorem recovery_run (h : Links i) (f : Nat) (l : Locals) :
    run i.shared.slots (f+56) (recovery i ++ finish i) [] l = lastTrace (l 7) (l 6) := by
  rw [recovery,List.cons_append,load _ (f+55)]
  exact arm_run h f 11 (l 6) 1 "Recovery" false [(0,0)] l .trap rfl (fun k => by
    rw [show f+44+k = f+k+43+1 by omega]
    rfl)
theorem forced_run (h : Links i) (f : Nat) (l : Locals) :
    run i.shared.slots (f+68) (forced i ++ finish i) [] l = forcedTrace (l 7) (l 6) := by
  rw [forced,List.cons_append,load _ (f+67)]
  exact arm_run h (f+12) 10 (l 6) 1 "Forced" false (recovery i) l (lastTrace (l 7) (l 6))
    rfl (fun k => by
      rw [show f+12+44+k = f+k+56 by omega]
      exact recovery_run h (f+k) (update l 10 (l 6)))
theorem delegated_run (h : Links i) (f : Nat) (l : Locals) :
    run i.shared.slots (f+80) (delegated i ++ finish i) [] l =
      delegateTrace (l 7) (l 6) (fields (l 0) (l 1) (l 4)) := by
  rw [delegated,List.cons_append,load _ (f+79)]
  exact arm_run h (f+24) 9 (l 6) 0 "Delegated" true (forced i) l (forcedTrace (l 7) (l 6))
    rfl (fun k => by
      rw [show f+24+44+k = f+k+68 by omega]
      exact forced_run h (f+k) (update l 9 (l 6)))
theorem standard_run (h : Links i) (f : Nat) (l : Locals) :
    run i.shared.slots (f+91) (standard i ++ finish i) [l 6] l =
      choose (l 7) (l 6) (fields (l 0) (l 1) (l 4)) := by
  exact arm_run h (f+36) 8 (l 6) 0 "Standard" false (delegated i) l
    (delegateTrace (l 7) (l 6) (fields (l 0) (l 1) (l 4))) rfl (fun k => by
      rw [show f+36+44+k = f+k+80 by omega]
      exact delegated_run h (f+k) (update l 8 (l 6)))
theorem dispatch_run (h : Links i) (f : Nat) (l : Locals) :
    run i.shared.slots (f+96) (dispatch i) [] l = requests (l 0) (l 1) (l 3) (l 4) := by
  simp only [dispatch,List.cons_append,List.nil_append]
  rw [load _ (f+95),SetterFrames.tee _ (f+94),const_run _ (f+93),call h.get (f+92) _ _ _ rfl,requests]
  apply congrArg (Trace.request _ _)
  funext w
  rw [SetterFrames.tee _ (f+91)]
  exact standard_run h f (update (update l 7 (l 3)) 6 w)
theorem tag_run (is : List Import) (f j t : Nat) (tail : Ops) (l : Locals) (ok : l j &&& 255 = t) :
    run is (f+7) (tag j t ++ tail) [] l = run is (f+1) tail [] l := by
  refine Eq.trans (b := if (if l j &&& 255 = t then 0 else 1 : Nat) = 0 then
    run is (f+1) tail [] l else .trap) ?_ ?_
  · rfl
  rw [ite_eq_left ok,ite_eq_left rfl]
theorem number_run (is : List Import) (f : Nat) (tail : Ops) (l : Locals)
    (ok : EmptyHook.tagged (l 2)) :
    run is (f+12) (number ++ tail) [] l = run is (f+1) tail [] (update l 5 (l 2 &&& 255)) := by
  let u := update l 5 (l 2 &&& 255)
  refine Eq.trans (b := if ((if l 2 &&& 255 = 11 then 0 else 1 : Nat) &&&
    (if u 5 = 69 then 0 else 1 : Nat)) = 0 then run is (f+1) tail [] u else .trap) ?_ ?_
  · rfl
  rw [show u 5 = l 2 &&& 255 by simp [u,update]]
  unfold u
  rcases ok with h|h <;> rw [h] <;> rfl
theorem sound (ok : accepts i = true) {a b n v t : Nat}
    (ha : a &&& 255 = 76) (hb : b &&& 255 = 76) (hn : EmptyHook.tagged n)
    (hv : v &&& 255 = 75) (ht : t &&& 255 = 77) :
    privateOK i = true ∧ RemovalImage.frame i.shared i.main 131 [a,b,n,v,t] = requests a b v t := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨aux,j⟩,len⟩,get⟩,cmp⟩,field⟩,fail⟩,code⟩ := ok
  refine ⟨aux,?_⟩
  let l := CheckedRole.localArgs [a,b,n,v,t]
  let u := update l 5 (l 2 &&& 255)
  rw [RemovalImage.frame_run _ _ _ _ _ _ code,ops,tag_run _ 124 0 76 _ l ha,
    tag_run _ 118 1 76 _ l hb,number_run _ 107 _ l hn,
    tag_run _ 101 3 75 _ u hv,tag_run _ 95 4 77 _ u ht]
  exact dispatch_run (i := i) ⟨j,len,get,cmp,field,fail⟩ 0 u
end TransferKind
