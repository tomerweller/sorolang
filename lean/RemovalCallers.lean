import RemovalFrames
namespace RemovalCallers
open WasmDecode WasmExecution WasmStorage RemovalEffects
open CheckedView (call const_run)
open RankFrames (load)
open SetterFrames (tee drop_run keep)
open CheckedAdmin (auth key)
open TransferBranches (abort cmp guardOps)
open MemberFrames (errorWord)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Slots where
  auth : Nat
  authorize : Nat
  manager : Nat
  revoke : Nat
  cmp : Nat
structure Bound (is : List Import) (q : Slots) : Prop where
  auth : is[q.auth]? = some CheckedAdmin.auth
  authorize : is[q.authorize]? = some RemovalEffects.authorize
  manager : is[q.manager]? = some RemovalEffects.manager
  revoke : is[q.revoke]? = some RemovalEffects.revoke
  cmp : is[q.cmp]? = some TransferBranches.cmp

def addr (i : Nat) : Ops := [(32,i),(66,255),(131,0),(66,77),(82,0),(4,64),(0,0),(11,0)]
def renounce (q : Slots) := (32,0)::(IndexedFrames.guardOps 2 ++ (addr 1 ++
  [(32,1),(16,q.auth),(26,0),(32,1),(32,0),(32,1),(16,q.revoke),(26,0),(66,2)]))
def withdraw (q : Slots) := addr 0 ++ ((32,1)::(IndexedFrames.guardOps 3 ++ (addr 2 ++
  [(32,2),(32,1),(16,q.authorize),(26,0),(32,0),(32,1),(32,2),(16,q.revoke),(26,0),(66,2)])))
def tail (a r c : Nat) := Trace.request revoke [a,r,c] fun _ => .result 2
def self (r c : Nat) := Trace.request auth [c] fun _ => tail c r c
def other (a r c : Nat) := Trace.request authorize [c,r] fun _ => tail a r c

theorem addr_run (is : List Import) (f i : Nat) (l : Locals) (t : Ops) (tag : l i &&& 255 = 77) :
    run is (f+7) (addr i ++ t) [] l = run is (f+1) t [] l := by
  refine Eq.trans (b := if (if l i &&& 255 = 77 then 0 else 1 : Nat) = 0 then
    run is (f+1) t [] l else .trap) ?_ ?_
  · rfl
  rw [tag]; rfl

variable {is : List Import} {q : Slots} {p : Links}
theorem self_run (h : Bound is q) (l : Locals) (r : IndexedFrames.symbol (l 0))
    (a : l 1 &&& 255 = 77) : run is 27 (renounce q) [] l = self (l 0) (l 1) := by
  let u := update l 2 (l 0 &&& 255)
  rw [renounce,AdminFrames.sym_run is 15 _ _ _ _ r,addr_run is 9 1 u _ a,self,
    load is 9,call h.auth 8 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  exact call h.revoke 3 [(26,0),(66,2)] [l 1,l 0,l 1] u rfl

theorem other_run (h : Bound is q) (l : Locals) (r : IndexedFrames.symbol (l 1))
    (a : l 0 &&& 255 = 77) (c : l 2 &&& 255 = 77) :
    run is 34 (withdraw q) [] l = other (l 0) (l 1) (l 2) := by
  let u := update l 3 (l 1 &&& 255)
  rw [withdraw,addr_run is 27 _ _ _ a,AdminFrames.sym_run is 16 _ _ _ _ r,
    addr_run is 10 2 u _ c,other,load is 10,load is 9,call h.authorize 8 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  exact call h.revoke 3 [(26,0),(66,2)] [l 2,l 1,l 0] u rfl

def keyOps (p : Links) (j : Nat) : Ops :=
  [(16,p.newVec),(66,key),(16,p.append),(34,j),(66,2),(16,p.has)]
def compareOps (p : Links) (q : Slots) := (32,0)::(keyOps p 6 ++
  ([(167,0),(4,126),(32,6),(66,2),(16,p.get)] ++ (guardOps 7 77 ++
    [(5,0),(0,0),(11,0),(16,q.cmp),(66,0),(81,0),(173,0)])))
def fallback (p : Links) (q : Slots) := keyOps p 5 ++
  ([(167,0),(4,126)] ++ (compareOps p q ++ [(5,0),(66,0),(11,0)]))
def finish (p : Links) : Ops :=
  [(80,0),(4,64),(66,errorWord 2000),(16,p.abort),(0,0),(11,0),(66,2)]
def decision (p : Links) (q : Slots) := [(34,4),(167,0),(4,126),(66,1),(5,0)] ++
  (fallback p q ++ ((11,0)::finish p))
def delegated (p : Links) (q : Slots) := [(34,2),(66,2),(82,0),(4,126),(32,0),(32,2)] ++
  (RemovalFrames.unwrapOps 3 ++ ([(16,p.rank),(66,2),(82,0),(173,0),(5,0),(66,0),(11,0)] ++
    decision p q))
def ops (p : Links) (q : Slots) := [(32,0),(16,q.auth),(26,0),(32,1),(16,q.manager)] ++ delegated p q

def denied := abort 2000
def probe (k : Nat → Trace) := AcceptFrames.chief fun j => .request hasKey [j,2] k
def admin (c : Nat) := probe fun hit => if hit%2^32 = 0 then denied else
  AcceptFrames.chief fun j => .request hasKey [j,2] fun b => if b%2^32 = 0 then .trap else
  .request fetch [j,2] fun a => if a &&& 255 = 77 then
    .request cmp [c,a] fun x => if x = 0 then .result 2 else denied
  else .trap
def requests (c r : Nat) := Trace.request auth [c] fun _ => .request manager [r] fun m =>
  if m = 2 then admin c else .request rank [c,m] fun i => if i = 2 then admin c else .result 2

theorem key_run (h : Linked is p) (j f : Nat) (s : List Nat) (l : Locals) (t : Ops) :
    run is (f+6) (keyOps p j ++ t) s l = AcceptFrames.chief fun k =>
      .request hasKey [k,2] fun b => run is f t (b::s) (update l j k) := by
  simp only [keyOps,List.cons_append,List.nil_append,AcceptFrames.chief]
  refine Eq.trans (keep h.base.base.1 (f+5) _ [] s l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext v
  rw [const_run is (f+4)]
  refine Eq.trans (keep h.base.base.2.1 (f+3) _ [key,v] s l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext k
  exact keep h.base.base.2.2.1 f t [2,k] s (update l j k) rfl

theorem finish_run (h : Linked is p) (f b : Nat) (l : Locals) :
    run is (f+5) (finish p) [b] l = if b = 0 then denied else .result 2 := by
  refine Eq.trans (b := if (if b = 0 then 1 else 0 : Nat) = 0 then Trace.result 2
    else run is (f+2) [(16,p.abort),(0,0),(66,2)] [errorWord 2000] l) ?_ ?_
  · rfl
  rw [call h.base.abort (f+1) _ _ _ rfl]
  by_cases e : b = 0 <;> simp [e] <;> rfl

theorem fetch_step (is : List Import) (p : Links) (f c b : Nat) (t : Ops) (l : Locals) :
    run is (f+4) ([(167,0),(4,126),(32,6),(66,2),(16,p.get)] ++
      (guardOps 7 77 ++ ([(5,0),(0,0),(11,0)] ++ t))) [b,c] l =
      if b%2^32 = 0 then .trap else run is f ((16,p.get)::(guardOps 7 77 ++ t)) [2,l 6,c] l := rfl
theorem addr_step (is : List Import) (f a c : Nat) (t : Ops) (l : Locals) :
    run is (f+7) (guardOps 7 77 ++ t) [a,c] l =
      if a &&& 255 = 77 then run is f t [a,c] (update l 7 a) else .trap := by
  refine Eq.trans (b := if (if a &&& 255 = 77 then 0 else 1 : Nat) = 0 then
    run is f t [a,c] (update l 7 a) else .trap) ?_ ?_
  · rfl
  by_cases e : a &&& 255 = 77 <;> simp [e]

theorem admin_run (h : Linked is p) (b : Bound is q) (f : Nat) (l : Locals) :
    run is (f+36) (fallback p q ++ finish p) [] l = admin (l 0) := by
  rw [fallback,List.append_assoc,key_run h 5 (f+30),admin,probe]
  apply congrArg AcceptFrames.chief
  funext k
  apply congrArg (Trace.request _ _)
  funext hit
  have branch (f : Nat) (u : Locals) : run is (f+3)
      (([(167,0),(4,126)] ++ (compareOps p q ++ [(5,0),(66,0),(11,0)])) ++ finish p) [hit] u =
      if hit%2^32 = 0 then run is f (finish p) [0] u else
        run is (f+1) (compareOps p q ++ finish p) [] u := rfl
  rw [branch (f+27),finish_run h (f+22)]
  split
  · rfl
  rw [compareOps,List.cons_append,List.append_assoc,load is (f+27),key_run h 6 (f+21)]
  apply congrArg AcceptFrames.chief
  funext j
  apply congrArg (Trace.request _ _)
  funext y
  let u := update (update l 5 k) 6 j
  let t := (16,q.cmp)::(66,0)::(81,0)::(173,0)::finish p
  refine Eq.trans (fetch_step is p (f+17) (l 0) y t u) ?_
  split
  · rfl
  refine Eq.trans (keep h.base.base.2.2.2 (f+16) _ [2,j] [l 0] u rfl) ?_
  apply congrArg (Trace.request _ _)
  funext a
  rw [addr_step is (f+9)]
  split
  · unfold t
    rw [call b.cmp (f+8) _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext x
    have step (f : Nat) (v : Locals) :
        run is (f+3) ((66,0)::(81,0)::(173,0)::finish p) [x] v =
        run is f (finish p) [(if x = 0 then 1 else 0)%2^32] v := rfl
    rw [step (f+5),finish_run h f]
    by_cases eq : x = 0 <;> simp [eq]
  · rfl

theorem decision_run (h : Linked is p) (b : Bound is q) (f : Nat) (l : Locals) (w : Nat) :
    run is (f+39) (decision p q) [w] l = if w%2^32 = 0 then admin (l 0) else .result 2 := by
  have step (f : Nat) : run is (f+4) (decision p q) [w] l =
      if w%2^32 = 0 then run is (f+1) (fallback p q ++ finish p) [] (update l 4 w)
      else run is f (finish p) [1] (update l 4 w) := rfl
  rw [step (f+35),admin_run h b f,finish_run h (f+30)]
  rfl

theorem delegated_run (h : Linked is p) (b : Bound is q) (l : Locals) (m : Nat) :
    run is 54 (delegated p q) [m] l =
      if m = 2 then admin (l 0) else .request rank [l 0,m] fun i =>
        if i = 2 then admin (l 0) else .result 2 := by
  let t : Ops := (16,p.rank)::(66,2)::(82,0)::(173,0)::decision p q
  have step (f : Nat) : run is (f+6) (delegated p q) [m] l =
      if (if m = 2 then 0 else 1 : Nat) = 0 then run is (f+1) (decision p q) [0] (update l 2 m)
      else run is f (RemovalFrames.unwrapOps 3 ++ t) [m,l 0] (update l 2 m) := rfl
  rw [step 48]
  by_cases eq : m = 2
  · simp only [eq,↓reduceIte]
    rw [decision_run h b 10]
    rfl
  simp only [eq,↓reduceIte,show ¬(1:Nat) = 0 by decide]
  rw [RemovalFrames.unwrap_run is 3 43,ite_eq_right eq]
  unfold t
  rw [call h.rank 42 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext i
  have test (f : Nat) (u : Locals) :
      run is (f+3) ((66,2)::(82,0)::(173,0)::decision p q) [i] u =
      run is f (decision p q) [(if i = 2 then 0 else 1)%2^32] u := rfl
  rw [test 39,decision_run h b 0]
  by_cases hit : i = 2 <;> simp [hit,update]

theorem runs (h : Linked is p) (b : Bound is q) (l : Locals) :
    run is 59 (ops p q) [] l = requests (l 0) (l 1) := by
  simp only [ops,List.cons_append,List.nil_append,requests]
  rw [load is 58,call b.auth 57 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext v
  rw [drop_run is 56,load is 55,call b.manager 54 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext m
  exact delegated_run h b l m
end RemovalCallers
