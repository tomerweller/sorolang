import SetterFrames
namespace RenounceFrames
open WasmDecode WasmExecution WasmStorage
open CheckedView (call const_run push)
open WasmExpr (pack)
open CountFrames (fromBytes)
open SetterFrames (keep event drop_run)
open MemberFrames (newMap fail errorWord)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def ledger : Import := ([120],[51],0)
def lookup : Import := ([109],[49],2)
def remove : Import := ([108],[50],2)
structure Data where
  pending : Nat
  deadline : Nat
  topic : Nat
structure Links extends CheckedView.Links where
  sym : Nat
  now : Nat
  field : Nat
  abort : Nat
  del : Nat
  map : Nat
  log : Nat
structure Linked (is : List Import) (p : Links) : Prop where
  base : CheckedView.Linked is p.toLinks
  sym : is[p.sym]? = some fromBytes
  now : is[p.now]? = some ledger
  field : is[p.field]? = some lookup
  abort : is[p.abort]? = some MemberFrames.fail
  del : is[p.del]? = some remove
  map : is[p.map]? = some newMap
  log : is[p.log]? = some event

def make (p : Links) (ptr len : Nat) : Ops :=
  [(16,p.newVec),(66,pack ptr),(66,pack len),(16,p.sym),(16,p.append)]
def effects (p : Links) (d : Data) := make p d.pending 12 ++
  ([(66,0),(16,p.del),(26,0),(16,p.newVec),(66,CheckedAdmin.key),(16,p.append),
    (66,2),(16,p.del),(26,0)] ++ (make p d.topic 15 ++
    [(32,0),(16,p.append),(16,p.map),(16,p.log),(26,0),(66,2)]))
def checkOps (p : Links) (d : Data) :=
  [(80,0),(4,64),(66,errorWord 2009),(16,p.abort),(0,0),(11,0)] ++ effects p d
def compareOps : Ops :=
  [(34,4),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0),(32,4),(86,0),(173,0)]
def fieldOps (p : Links) (d : Data) : Ops :=
  [(66,pack d.deadline),(66,pack 17),(16,p.sym),(16,p.field)]
def recordGuard : Ops := [(34,3),(66,255),(131,0),(66,76),(82,0),(4,64),(0,0),(11,0),(32,3)]
def test (p : Links) (d : Data) :=
  make p d.pending 12 ++ ([(34,2),(66,0),(16,p.has),(167,0),(4,126),(32,2),(66,0),(16,p.get)] ++
  (recordGuard ++ ([(5,0),(0,0),(11,0)] ++ (fieldOps p d ++ compareOps))))
def ops (p : Links) (d : Data) :=
  make p d.pending 12 ++ ([(34,1),(66,0),(16,p.has),(80,0),(4,126),(66,1),(5,0),(16,p.now)] ++
    (test p d ++ ((11,0)::checkOps p d)))

def vec (ptr len : Nat) (k : Nat → Trace) :=
  Trace.request CheckedView.vector [] fun v => .request fromBytes [pack ptr,pack len] fun t =>
    .request push [v,t] k
def cleared (d : Data) (a : Nat) := vec d.pending 12 fun k =>
  .request remove [k,0] fun _ => .request CheckedView.vector [] fun v =>
  .request push [v,CheckedAdmin.key] fun chief => .request remove [chief,2] fun _ =>
  vec d.topic 15 fun t => .request push [t,a] fun topics =>
  .request newMap [] fun m => .request event [topics,m] fun _ => .result 2
def denied := Trace.request MemberFrames.fail [errorWord 2009] fun _ => .trap
def decideTime (d : Data) (a now w : Nat) : Trace :=
  if w%2^32 = 4 then if now > w then cleared d a else denied else .trap
def pending (d : Data) (a now : Nat) := vec d.pending 12 fun k =>
  .request hasKey [k,0] fun b => if b%2^32 = 0 then .trap else
    .request fetch [k,0] fun m => if m &&& 255 = 76 then
      .request fromBytes [pack d.deadline,pack 17] fun t =>
        .request lookup [m,t] (decideTime d a now)
    else .trap
def requests (d : Data) (a : Nat) := vec d.pending 12 fun k =>
  .request hasKey [k,0] fun b => if b = 0 then cleared d a else .request ledger [] (pending d a)

variable {is : List Import} {p : Links}
theorem make_run (h : Linked is p) (f ptr len : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    run is (f+5) (make p ptr len ++ tail) s l =
      vec ptr len fun k => run is f tail (k::s) l := by
  simp only [make,List.cons_append,List.nil_append,vec]
  refine Eq.trans (keep h.base.1 (f+4) _ [] s l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext v
  rw [const_run is (f+3),const_run is (f+2),GroupFrames.symbol_call h.sym (f+1)]
  apply congrArg (Trace.request _ _)
  funext t
  exact keep h.base.2.1 f tail [t,v] s l rfl

theorem effects_run (h : Linked is p) (f : Nat) (d : Data) (l : Locals) :
    run is (f+27) (effects p d) [] l = cleared d (l 0) := by
  rw [effects,make_run h (f+22),cleared]
  apply congrArg (vec _ _)
  funext k
  simp only [List.cons_append,List.nil_append]
  rw [const_run is (f+21),call h.del (f+20) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  rw [drop_run is (f+19),call h.base.1 (f+18) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext v
  rw [const_run is (f+17),call h.base.2.1 (f+16) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext chief
  rw [const_run is (f+15),call h.del (f+14) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext z
  rw [drop_run is (f+13),make_run h (f+8)]
  apply congrArg (vec _ _)
  funext t
  rw [RankFrames.load is (f+7),call h.base.2.1 (f+6) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext topics
  refine Eq.trans (keep h.map (f+5) _ [] [topics] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext m
  exact call h.log (f+4) [(26,0),(66,2)] [m,topics] l rfl

theorem check_step (is : List Import) (p : Links) (f b : Nat) (l : Locals) (tail : Ops) :
    run is (f+3) ([(80,0),(4,64),(66,errorWord 2009),(16,p.abort),(0,0),(11,0)] ++ tail) [b] l =
      if (if b = 0 then 1 else 0 : Nat) = 0 then run is (f+1) tail [] l else
      run is f ((16,p.abort)::(0,0)::tail) [errorWord 2009] l := rfl

theorem check_run (h : Linked is p) (f : Nat) (d : Data) (l : Locals) (b : Nat) :
    run is (f+29) (checkOps p d) [b] l = if b = 0 then denied else cleared d (l 0) := by
  rw [checkOps,check_step is p (f+26),effects_run h f,call h.abort (f+25) _ _ _ rfl]
  by_cases e : b = 0 <;> simp only [e,↓reduceIte] <;> rfl

theorem compare_step (is : List Import) (f now w : Nat) (l : Locals) (tail : Ops) :
    run is (f+8) (compareOps ++ tail) [w,now] l =
      if (if w%2^32 = 4 then 0 else 1 : Nat) = 0 then
      run is f tail [(if now > w then 1 else 0)%2^32] (update l 4 w) else .trap := rfl

theorem compare_run (h : Linked is p) (d : Data) (l : Locals) (now w : Nat) :
    run is 37 (compareOps ++ checkOps p d) [w,now] l = decideTime d (l 0) now w := by
  rw [compare_step is 29,check_run h 0]
  by_cases t : w%2^32 = 4 <;> by_cases b : now > w <;> simp [decideTime,t,b,update]

theorem field_run (h : Linked is p) (d : Data) (l : Locals) (now m : Nat) :
    run is 41 (fieldOps p d ++ (compareOps ++ checkOps p d)) [m,now] l =
      .request fromBytes [pack d.deadline,pack 17] fun t =>
        .request lookup [m,t] (decideTime d (l 0) now) := by
  simp only [fieldOps,List.cons_append,List.nil_append]
  rw [const_run is 40,const_run is 39,GroupFrames.symbol_call h.sym 38]
  apply congrArg (Trace.request _ _)
  funext t
  refine Eq.trans (keep h.field 37 _ [t,m] [now] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext w
  exact compare_run h d l now w

theorem record_run (is : List Import) (f m now : Nat) (l : Locals) (tail : Ops) :
    run is (f+7) (recordGuard ++ tail) [m,now] l =
      if m &&& 255 = 76 then run is f tail [m,now] (update l 3 m) else .trap := by
  refine Eq.trans (b := if (if m &&& 255 = 76 then 0 else 1 : Nat) = 0 then
    run is f tail [m,now] (update l 3 m) else .trap) ?_ ?_
  · rfl
  by_cases t : m &&& 255 = 76 <;> simp [t]

def readOps (p : Links) (tail : Ops) := [(167,0),(4,126),(32,2),(66,0),(16,p.get)] ++
  (recordGuard ++ ([(5,0),(0,0),(11,0)] ++ tail))
theorem read_run (is : List Import) (p : Links) (f : Nat) (tail : Ops) (l : Locals) (b now : Nat) :
    run is (f+4) (readOps p tail) [b,now] l = if b%2^32 = 0 then .trap else
      run is f ((16,p.get)::(recordGuard ++ tail)) [0,l 2,now] l := rfl

theorem probe_run (h : Linked is p) (f j k : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    run is (f+3) ((34,j)::(66,0)::(16,p.has)::tail) (k::s) l =
      .request hasKey [k,0] fun b => run is f tail (b::s) (update l j k) :=
  keep h.base.2.2.1 f tail [0,k] s (update l j k) rfl

theorem test_run (h : Linked is p) (d : Data) (l : Locals) (now : Nat) :
    run is 61 (test p d ++ checkOps p d) [now] l = pending d (l 0) now := by
  rw [test,List.append_assoc,make_run h 56,pending]
  apply congrArg (vec _ _)
  funext k
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [probe_run h 53]
  apply congrArg (Trace.request _ _)
  funext b
  have read := read_run is p 49 (fieldOps p d ++ (compareOps ++ checkOps p d)) (update l 2 k) b now
  simp only [readOps,List.cons_append,List.nil_append] at read
  rw [read]
  split
  · rfl
  refine Eq.trans (keep h.base.2.2.2 48 _ [0,k] [now] (update l 2 k) rfl) ?_
  apply congrArg (Trace.request _ _)
  funext m
  rw [record_run is 41,field_run h]
  rfl

theorem choose (is : List Import) (p : Links) (d : Data) (f b : Nat) (l : Locals) (tail : Ops) :
    run is (f+3) ([(80,0),(4,126),(66,1),(5,0),(16,p.now)] ++
      (test p d ++ ((11,0)::tail))) [b] l =
      if (if b = 0 then 1 else 0 : Nat) = 0 then
        run is (f+1) ((16,p.now)::(test p d ++ tail)) [] l else run is f tail [1] l := rfl

theorem runs (h : Linked is p) (d : Data) (l : Locals) :
    run is 72 (ops p d) [] l = requests d (l 0) := by
  rw [ops,make_run h 67,requests]
  apply congrArg (vec _ _)
  funext k
  simp only [List.cons_append,List.nil_append]
  rw [probe_run h 64]
  apply congrArg (Trace.request _ _)
  funext b
  have sel := choose is p d 61 b (update l 1 k) (checkOps p d)
  simp only [List.cons_append,List.nil_append] at sel
  rw [sel]
  rw [call h.now 61 _ _ _ rfl,check_run h 32]
  simp only [test_run h]
  by_cases e : b = 0 <;> simp [e,update]

theorem done (d : Data) (a : Nat) : RankFrames.Ends (requests d a) := by
  have endOk : RankFrames.Ends (cleared d a) := by
    unfold cleared vec
    iterate 13 (apply Terminates.request; intro x _)
    exact .result
  unfold requests vec
  iterate 4 (apply Terminates.request; intro x _)
  split
  · exact endOk
  apply Terminates.request
  intro now _
  unfold pending vec
  iterate 4 (apply Terminates.request; intro x _)
  split
  · exact .trap
  apply Terminates.request
  intro m _
  split
  · iterate 2 (apply Terminates.request; intro x _)
    unfold decideTime
    split
    · split
      · exact endOk
      · exact .request fun _ _ => .trap
    · exact .trap
  · exact .trap
end RenounceFrames
