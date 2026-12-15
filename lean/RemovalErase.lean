import RemovalEffects
namespace RemovalErase
open WasmDecode WasmExecution RemovalEffects
open CheckedView (call const_run)
open RankFrames (load)
open SetterFrames (tee keep write)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def edit (p : Links) (d : Data) := RenounceFrames.make p.base d.groups 13 ++
  [(32,1),(32,2),(34,3),(66,2),(81,0),(4,64),(0,0),(11,0),(32,3),
   (16,p.removeAt),(66,1),(16,p.put),(26,0)]
def ops (p : Links) (d : Data) :=
  [(16,p.roles),(34,1),(32,0),(16,p.find),(34,2),(66,2),(82,0),(4,64)] ++
  (edit p d ++ [(11,0),(66,2)])
def requests (d : Data) (r : Nat) := Trace.request roles [] fun xs =>
  .request find [xs,r] fun i => if i = 2 then .result 2 else
    RenounceFrames.vec d.groups 13 fun k => .request removeAt [xs,i] fun ys =>
      .request write [k,ys,1] fun _ => .result 2

theorem branch (is : List Import) (p : Links) (d : Data) (f i : Nat) (l : Locals) :
    run is (f+4) ([(34,2),(66,2),(82,0),(4,64)] ++
      (edit p d ++ [(11,0),(66,2)])) [i] l =
      if (if i = 2 then 0 else 1 : Nat) = 0 then run is f [(66,2)] [] (update l 2 i)
      else run is f (edit p d ++ [(66,2)]) [] (update l 2 i) := rfl

theorem unwrap (is : List Import) (f k : Nat) (tail : Ops) (l : Locals) (ne : l 2 ≠ 2) :
    run is (f+7) ([(32,1),(32,2),(34,3),(66,2),(81,0),(4,64),(0,0),(11,0),(32,3)] ++ tail) [k] l =
      run is f tail [l 2,l 1,k] (update l 3 (l 2)) := by
  refine Eq.trans (b := if (if l 2 = 2 then 1 else 0 : Nat) = 0 then
    run is f tail [l 2,l 1,k] (update l 3 (l 2)) else .trap) ?_ ?_
  · rfl
  rw [ite_eq_right ne]
  rfl

theorem runs {is : List Import} {p : Links} (h : Linked is p) (d : Data) (l : Locals) :
    run is 26 (ops p d) [] l = requests d (l 0) := by
  change run is 26 ((16,p.roles)::(34,1)::(32,0)::(16,p.find)::
    ([(34,2),(66,2),(82,0),(4,64)] ++ (edit p d ++ [(11,0),(66,2)]))) [] l = _
  rw [call h.roles 25 _ _ _ rfl,requests]
  apply congrArg (Trace.request _ _)
  funext xs
  rw [tee is 24,load is 23,call h.find 22 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext i
  rw [branch is p d 18]
  by_cases eq : i = 2
  · simp only [eq,↓reduceIte]
    rfl
  simp only [eq,↓reduceIte,show ¬(1:Nat) = 0 by decide,edit,List.append_assoc]
  rw [RenounceFrames.make_run h.base 13]
  apply congrArg (RenounceFrames.vec _ _)
  funext k
  have u := unwrap is 6 k [(16,p.removeAt),(66,1),(16,p.put),(26,0),(66,2)]
    (update (update l 1 xs) 2 i) eq
  refine Eq.trans u ?_
  refine Eq.trans (keep h.removeAt 5 _ [i,xs] [k] _ rfl) ?_
  apply congrArg (Trace.request _ _)
  funext ys
  exact call h.put 3 [(26,0),(66,2)] [1,ys,k] _ rfl

theorem done (d : Data) (r : Nat) : RankFrames.Ends (requests d r) := by
  unfold requests
  iterate 2 (apply Terminates.request; intro _ _)
  split
  · exact .result
  · unfold RenounceFrames.vec
    iterate 5 (apply Terminates.request; intro _ _)
    exact .result
end RemovalErase
