import RemovalEffects
namespace RemovalFrames
open WasmDecode WasmExecution WasmStorage RemovalEffects
open WasmExpr (pack)
open CheckedView (call const_run)
open RankFrames (load)
open MemberFrames (errorWord setLocal)
open SetterFrames (tee drop_run)
open TransferBranches (abort)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def unwrapOps (j : Nat) : Ops := [(34,j),(66,2),(81,0),(4,64),(0,0),(11,0),(32,j)]
def moveOps (p : Links) := (32,1)::(32,3)::(unwrapOps 9 ++ [(32,7),(16,p.move),(26,0)])
def swapOps (p : Links) (d : Data) := (33,7)::(32,3)::(unwrapOps 8 ++
  ([(32,7),(82,0),(4,64)] ++ (moveOps p ++ ((11,0)::deleteOps p d))))
def guardOps (p : Links) (n : Nat) (tail : Ops) :=
  [(69,0),(4,64),(66,errorWord n),(16,p.abort),(0,0),(11,0)] ++ tail
def reduceOps (p : Links) (d : Data) := (34,6)::(66,4)::(86,0)::guardOps p 2008
  ((32,6)::(66,pack 1)::(16,p.sub)::swapOps p d)
def number : Ops := [(34,5),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0),(32,5)]
def choice (p : Links) (tail : Ops) := [(167,0),(4,126),(32,4),(66,1),(16,p.get)] ++
  (number ++ ([(5,0),(66,4),(11,0)] ++ tail))
def countOps (p : Links) (d : Data) := sizeKey p d.members ++
  ((34,4)::(66,1)::(16,p.has)::choice p (reduceOps p d))
def ops (p : Links) (d : Data) :=
  (32,0)::(32,1)::(16,p.rank)::(34,3)::(66,2)::(82,0)::guardOps p 2007 (countOps p d)

def swap (b : RankFrames.Builder) (d : Data) (a r c i last : Nat) : Trace :=
  if i = 2 then .trap else if i = last then deleted b d a r c last else
    .request move [r,i,last] fun _ => deleted b d a r c last
def reduce (b : RankFrames.Builder) (d : Data) (a r c i n : Nat) :=
  if n > 4 then Trace.request subtract [n,pack 1] (swap b d a r c i) else abort 2008
def count (b : RankFrames.Builder) (d : Data) (a r c i : Nat) :=
  CountFrames.longKey d.members 17 r fun k => .request hasKey [k,1] fun hit =>
  if hit%2^32 = 0 then abort 2008 else .request fetch [k,1] fun n =>
    if n%2^32 = 4 then reduce b d a r c i n else .trap
def requests (b : RankFrames.Builder) (d : Data) (a r c : Nat) :=
  Trace.request rank [a,r] fun i => if i = 2 then abort 2007 else count b d a r c i

variable {is : List Import} {p : Links}
theorem unwrap_run (is : List Import) (j f w : Nat) (s : List Nat) (tail : Ops) (l : Locals) :
    run is (f+5) (unwrapOps j ++ tail) (w::s) l =
      if w = 2 then .trap else run is f tail (w::s) (update l j w) := by
  refine Eq.trans (b := if (if w = 2 then 1 else 0 : Nat) = 0 then
    run is f tail (update l j w j::s) (update l j w) else .trap) ?_ ?_
  · rfl
  rw [show update l j w j = w by simp [update]]
  by_cases eq : w = 2 <;> simp [eq]

theorem moving (h : Linked is p) (d : Data) (l : Locals) (ne : l 3 ≠ 2) :
    run is (cost p 0+24) (moveOps p ++ deleteOps p d) [] l =
      .request move [l 1,l 3,l 7] fun _ => deleted p.build d (l 0) (l 1) (l 2) (l 7) := by
  let f := cost p 0
  simp only [moveOps,List.cons_append,List.append_assoc,List.nil_append]
  rw [load is (f+23),load is (f+22),unwrap_run is 9 (f+17),ite_eq_right ne,
    load is (f+16),call h.move (f+15) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  rw [drop_run is (f+14),delete_run h 0]
  rfl

theorem choose_move (is : List Import) (p : Links) (tail : Ops) (f i : Nat) (l : Locals) :
    run is (f+3) ([(32,7),(82,0),(4,64)] ++ (moveOps p ++ ((11,0)::tail))) [i] l =
      if (if i = l 7 then 0 else 1 : Nat) = 0 then run is f tail [] l
      else run is f (moveOps p ++ tail) [] l := rfl

theorem swap_run (h : Linked is p) (d : Data) (l : Locals) (last : Nat) :
    run is (cost p 0+34) (swapOps p d) [last] l =
      swap p.build d (l 0) (l 1) (l 2) (l 3) last := by
  let f := cost p 0
  rw [swapOps,setLocal is (f+33),load is (f+32),unwrap_run is 8 (f+27),choose_move is p _ (f+24),
    swap]
  change (if l 3 = 2 then _ else _) = _
  split
  · rfl
  next ne =>
    rw [show f+24 = cost p 10+14 by unfold f cost; omega,delete_run h 10]
    rw [show cost p 10+14 = cost p 0+24 by unfold cost; omega,
      moving h d (update (update l 7 last) 8 (update l 7 last 3)) ne]
    by_cases eq : l 3 = last <;> simp [update,eq]

theorem guard_run (h : Linked is p) (f n b : Nat) (tail : Ops) (l : Locals) :
    run is (f+5) (guardOps p n tail) [b] l =
      if b = 0 then abort n else run is (f+3) tail [] l := by
  refine Eq.trans (b := if (if b = 0 then 1 else 0 : Nat) = 0 then run is (f+3) tail [] l
    else run is (f+2) ((16,p.abort)::(0,0)::tail) [errorWord n] l) ?_ ?_
  · rfl
  rw [call h.base.abort (f+1) _ _ _ rfl]
  by_cases eq : b = 0 <;> simp [eq] <;> rfl

theorem positive (is : List Import) (f n : Nat) (l : Locals) (tail : Ops) :
    run is (f+3) ((34,6)::(66,4)::(86,0)::tail) [n] l =
      run is f tail [if n > 4 then 1 else 0] (update l 6 n) := rfl

theorem reduce_run (h : Linked is p) (d : Data) (l : Locals) (n : Nat) :
    run is (cost p 0+42) (reduceOps p d) [n] l =
      reduce p.build d (l 0) (l 1) (l 2) (l 3) n := by
  let f := cost p 0
  rw [reduceOps,positive is (f+39),guard_run h (f+34),load is (f+36),const_run is (f+35),call h.sub (f+34) _ _ _ rfl]
  by_cases pos : n > 4
  · simp only [reduce,pos,↓reduceIte,show ¬(1:Nat) = 0 by decide]
    apply congrArg (Trace.request _ _)
    funext last
    rw [swap_run h]
    rfl
  · simp [reduce,pos]

theorem choice_run (is : List Import) (p : Links) (f b : Nat) (tail : Ops) (l : Locals) :
    run is (f+4) (choice p tail) [b] l =
      if b%2^32 = 0 then run is (f+1) tail [4] l
      else run is f ((16,p.get)::(number ++ tail)) [1,l 4] l := rfl

theorem number_run (is : List Import) (f n : Nat) (tail : Ops) (l : Locals) :
    run is (f+6) (number ++ tail) [n] l =
      if n%2^32 = 4 then run is f tail [n] (update l 5 n) else .trap := by
  refine Eq.trans (b := if (if n%2^32 = 4 then 0 else 1 : Nat) = 0 then
    run is f tail [n] (update l 5 n) else .trap) ?_ ?_
  · rfl
  by_cases eq : n%2^32 = 4 <;> simp [eq]

theorem count_run (h : Linked is p) (d : Data) (l : Locals) :
    run is (cost p 0+61) (countOps p d) [] l =
      count p.build d (l 0) (l 1) (l 2) (l 3) := by
  let f := cost p 0
  rw [countOps,size_run h (f+56),count]
  apply congrArg (CountFrames.longKey _ _ _)
  funext k
  rw [tee is (f+55),const_run is (f+54),call h.base.base.2.2.1 (f+53) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext b
  rw [choice_run is p (f+49),call h.base.base.2.2.2 (f+48) _ _ _ rfl]
  split
  · rw [reduceOps,positive is (f+47),guard_run h (f+42)]
    rfl
  apply congrArg (Trace.request _ _)
  funext n
  rw [number_run is (f+42),reduce_run h]
  rfl

theorem present (is : List Import) (f i : Nat) (l : Locals) (tail : Ops) :
    run is (f+3) ((34,3)::(66,2)::(82,0)::tail) [i] l =
      run is f tail [if i = 2 then 0 else 1] (update l 3 i) := rfl

def fuel (p : Links) := cost p 0+69
theorem runs (h : Linked is p) (d : Data) (l : Locals) :
    run is (fuel p) (ops p d) [] l = requests p.build d (l 0) (l 1) (l 2) := by
  let f := cost p 0
  rw [fuel,ops,load is (f+68),load is (f+67),call h.rank (f+66) _ _ _ rfl,requests]
  apply congrArg (Trace.request _ _)
  funext i
  rw [present is (f+63),guard_run h (f+58),count_run h]
  by_cases eq : i = 2 <;> simp [eq,update]

theorem deleted_done (b : RankFrames.Builder) (d : Data) (a r c last : Nat) :
    RankFrames.Ends (deleted b d a r c last) := by
  have event : RankFrames.Ends (sent d a r c) := by
    unfold sent RenounceFrames.vec
    iterate 8 (apply Terminates.request; intro _ _)
    exact .result
  unfold deleted memberKey MemberFrames.withRecord IndexedFrames.withKey
  iterate 6 (apply Terminates.request; intro _ _)
  apply RankFrames.key_done
  intro _
  unfold resized CountFrames.longKey IndexedFrames.withKey
  iterate 4 (apply Terminates.request; intro _ _)
  unfold cleaned
  split
  · exact .request fun _ _ => event
  · exact event

theorem done (b : RankFrames.Builder) (d : Data) (a r c : Nat) :
    RankFrames.Ends (requests b d a r c) := by
  unfold requests
  apply Terminates.request
  intro i _
  split
  · exact .request fun _ _ => .trap
  unfold count CountFrames.longKey IndexedFrames.withKey
  iterate 3 (apply Terminates.request; intro _ _)
  split
  · exact .request fun _ _ => .trap
  apply Terminates.request
  intro n _
  split
  · unfold reduce
    split
    · apply Terminates.request
      intro last _
      unfold swap
      split
      · exact .trap
      split
      · exact deleted_done _ _ _ _ _ _
      · exact .request fun _ _ => deleted_done _ _ _ _ _ _
    · exact .request fun _ _ => .trap
  · exact .trap
end RemovalFrames
