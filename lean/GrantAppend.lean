import GrantFrames
namespace GrantAppend
open WasmDecode WasmExecution WasmStorage RemovalEffects GrantFrames
open WasmExpr (pack)
open CheckedView (call const_run)
open RankFrames (load withKey Builder)
open SetterFrames (tee keep write drop_run)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- Four combinations occur: inline or local checked addition, independently
-- of whether the reverse-rank vector is pushed or built from memory.
def bump : Option Nat → Ops
  | some j => [(32,5),(66,pack 1),(16,j)]
  | none => [(32,5),(66,32),(136,0),(66,pack 1),(66,32),(136,0)] ++
      WasmExpr.arithmeticOps .add 6
def store (p : Links) (d : Data) := (66,1)::(16,p.put)::(26,0)::send p d
def grow (p : Links) (q : Slots) (d : Data) :=
  sizeKey p d.members ++ (bump q.add ++ store p d)
def insertOps (p : Links) (q : Slots) (d : Data) := memberOps p d.members 1 5 ++
  ((32,0)::(66,1)::(16,p.put)::(26,0)::(rankOps 0 1 p.build ++
    ((32,5)::(66,1)::(16,p.put)::(26,0)::grow p q d)))
def start (q : Slots) (tail : Ops) :=
  [(34,5),(66,4),(81,0),(4,64),(32,1),(16,q.group),(26,0),(11,0)] ++ tail
def number : Ops := [(34,4),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0),(32,4)]
def choice (p : Links) (tail : Ops) := [(167,0),(4,126),(32,3),(66,1),(16,p.get)] ++
  (number ++ ([(5,0),(66,4),(11,0)] ++ tail))
def ops (p : Links) (q : Slots) (d : Data) := sizeKey p d.members ++
  ((34,3)::(66,1)::(16,p.has)::choice p (start q (insertOps p q d)))

def increased (j : Option Nat) (n : Nat) (k : Nat → Trace) : Trace :=
  match j with
  | some _ => .request plus [n,pack 1] k
  | none => match WasmExpr.checkedWord .add (n >>> 32) 1 with
    | some w => k w
    | none => .trap
def grown (j : Option Nat) (d : Data) (a r c n : Nat) :=
  CountFrames.longKey d.members 17 r fun k => increased j n fun w =>
    .request write [k,w,1] fun _ => sent d a r c
def inserted (b : Builder) (j : Option Nat) (d : Data) (a r c n : Nat) :=
  memberKey d.members r n fun k => .request write [k,a,1] fun _ =>
    withKey b a r fun key => .request write [key,n,1] fun _ => grown j d a r c n
def started (b : Builder) (j : Option Nat) (d : Data) (a r c n : Nat) :=
  if n = 4 then Trace.request newGroup [r] fun _ => inserted b j d a r c n
  else inserted b j d a r c n
def requests (b : Builder) (j : Option Nat) (d : Data) (a r c : Nat) :=
  CountFrames.longKey d.members 17 r fun k => .request hasKey [k,1] fun hit =>
    if hit%2^32 = 0 then started b j d a r c 4 else
    .request fetch [k,1] fun n => if n%2^32 = 4 then started b j d a r c n else .trap

variable {is : List Import} {p : Links} {q : Slots}
theorem store_run (h : Linked is p) (f : Nat) (d : Data) (k w : Nat) (l : Locals) :
    run is (f+20) (store p d) [w,k] l =
      .request write [k,w,1] fun _ => sent d (l 0) (l 1) (l 2) := by
  rw [store,const_run is (f+19),call h.put (f+18) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext _
  rw [drop_run is (f+17),send_run h f]

theorem inline_step (is : List Import) (f k : Nat) (tail : Ops) (l : Locals) :
    run is (f+16) (bump none ++ tail) [k] l =
      let x := ((l 5 >>> 32)+1)%2^64
      if (if x > 4294967295 then 1 else 0 : Nat) = 0 then
        run is f tail [((x <<< 32)%2^64 ||| 4),k] (update l 6 x)
      else .trap := rfl

theorem grow_run (h : Linked is p) (b : Bound is q) (f : Nat) (d : Data) (l : Locals) :
    run is (f+41) (grow p q d) [] l = grown q.add d (l 0) (l 1) (l 2) (l 5) := by
  rw [grow,size_run h (f+36),grown]
  apply congrArg (CountFrames.longKey _ _ _)
  funext k
  cases eq : q.add with
  | none =>
    rw [inline_step is (f+20),increased]
    let x := ((l 5 >>> 32)+1)%2^64
    change (if (if x > 4294967295 then 1 else 0 : Nat) = 0 then _ else _) =
      match WasmExpr.box x with
      | some w => Trace.request write [k,w,1] fun _ => sent d (l 0) (l 1) (l 2)
      | none => .trap
    rw [WasmExpr.box]
    split
    · rfl
    · rw [store_run h f]; rfl
  | some j =>
    simp only [bump,List.cons_append,List.nil_append]
    have step := keep (b.add j eq) (f+33) (store p d) [pack 1,l 5] [k] l rfl
    simp only [List.cons_append,List.nil_append] at step
    rw [load is (f+35),const_run is (f+34),step,increased]
    apply congrArg (Trace.request _ _)
    funext w
    exact store_run h (f+13) d k w l

def cost (p : Links) (f : Nat) := f+45+(RankFrames.make p.build).length
theorem insert_run (h : Linked is p) (b : Bound is q) (f : Nat) (d : Data) (l : Locals) :
    run is (cost p f+15) (insertOps p q d) [] l =
      inserted p.build q.add d (l 0) (l 1) (l 2) (l 5) := by
  rw [insertOps,member_run h (cost p f+4),inserted]
  apply congrArg (memberKey _ _ _)
  funext k
  rw [load is (cost p f+3),const_run is (cost p f+2),call h.put (cost p f+1) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext _
  rw [drop_run is (cost p f),cost,rank_run h.build (f+45)]
  apply congrArg (withKey _ _ _)
  funext j
  rw [load is (f+44),const_run is (f+43),call h.put (f+42) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext _
  rw [drop_run is (f+41),grow_run h b f]

theorem start_step (is : List Import) (q : Slots) (f n : Nat) (tail : Ops) (l : Locals) :
    run is (f+5) (start q tail) [n] l =
      if (if n = 4 then 1 else 0 : Nat) = 0 then run is (f+1) tail [] (update l 5 n)
      else run is f ((16,q.group)::(26,0)::tail) [l 1] (update l 5 n) := rfl

theorem start_run (h : Linked is p) (b : Bound is q) (f n : Nat) (d : Data) (l : Locals) :
    run is (cost p f+22) (start q (insertOps p q d)) [n] l =
      started p.build q.add d (l 0) (l 1) (l 2) n := by
  rw [start_step is q (cost p f+17),call b.group (cost p f+16) _ _ _ rfl,started]
  by_cases eq : n = 4
  · simp only [eq,↓reduceIte,show ¬(1:Nat) = 0 by decide]
    apply congrArg (Trace.request _ _)
    funext _
    rw [drop_run is (cost p f+15),insert_run h b f]; rfl
  · simp only [eq,↓reduceIte]
    rw [show cost p f+18 = cost p (f+3)+15 by unfold cost; omega,insert_run h b (f+3)]
    rfl

theorem choice_run (is : List Import) (p : Links) (f b : Nat) (tail : Ops) (l : Locals) :
    run is (f+4) (choice p tail) [b] l =
      if b%2^32 = 0 then run is (f+1) tail [4] l
      else run is f ((16,p.get)::(number ++ tail)) [1,l 3] l := rfl

theorem number_run (is : List Import) (f n : Nat) (tail : Ops) (l : Locals) :
    run is (f+6) (number ++ tail) [n] l =
      if n%2^32 = 4 then run is f tail [n] (update l 4 n) else .trap := by
  refine Eq.trans (b := if (if n%2^32 = 4 then 0 else 1 : Nat) = 0 then
    run is f tail [n] (update l 4 n) else .trap) ?_ ?_
  · rfl
  by_cases eq : n%2^32 = 4 <;> simp [eq]

def fuel (p : Links) := cost p 0+41
theorem runs (h : Linked is p) (b : Bound is q) (d : Data) (l : Locals) :
    run is (fuel p) (ops p q d) [] l =
      requests p.build q.add d (l 0) (l 1) (l 2) := by
  let f := cost p 0
  rw [fuel,ops,size_run h (f+36),requests]
  apply congrArg (CountFrames.longKey _ _ _)
  funext k
  rw [tee is (f+35),const_run is (f+34),call h.base.base.2.2.1 (f+33) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext hit
  rw [choice_run is p (f+29),call h.base.base.2.2.2 (f+28) _ _ _ rfl]
  split
  · rw [show f+30 = cost p 8+22 by unfold f cost; omega,start_run h b 8]; rfl
  apply congrArg (Trace.request _ _)
  funext n
  rw [number_run is (f+22),start_run h b 0]
  rfl
theorem done (b : Builder) (j : Option Nat) (d : Data) (a r c : Nat) :
    RankFrames.Ends (requests b j d a r c) := by
  have put (w k : Nat) : RankFrames.Ends (.request write [k,w,1] fun _ => sent d a r c) := by
    unfold sent RenounceFrames.vec
    iterate 9 (apply Terminates.request; intro _ _)
    exact .result
  have insert (n : Nat) : RankFrames.Ends (inserted b j d a r c n) := by
    unfold inserted memberKey MemberFrames.withRecord IndexedFrames.withKey
    iterate 6 (apply Terminates.request; intro _ _)
    apply RankFrames.key_done
    intro _
    unfold grown CountFrames.longKey IndexedFrames.withKey
    iterate 3 (apply Terminates.request; intro _ _)
    unfold increased
    split
    · exact .request fun _ _ => put _ _
    · split
      · exact put _ _
      · exact .trap
  have init (n : Nat) : RankFrames.Ends (started b j d a r c n) := by
    unfold started
    split
    · exact .request fun _ _ => insert _
    · exact insert _
  unfold requests CountFrames.longKey IndexedFrames.withKey
  iterate 3 (apply Terminates.request; intro _ _)
  split
  · exact init _
  apply Terminates.request
  intro n _
  split
  · exact init _
  · exact .trap
end GrantAppend
