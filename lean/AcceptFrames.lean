import RequiredRead
namespace AcceptFrames
open WasmExecution WasmDecode WasmStorage
open WasmExpr (pack)
open CheckedView (vector push call const_run)
open CheckedAdmin (key auth)
open RenounceFrames (vec make make_run ledger lookup remove)
open TransferBranches (guardOps guard_run address abort)
open MemberFrames (errorWord newMap insert)
open SetterFrames (drop_run keep write event)
open RankFrames (load)
open CountFrames (fromBytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Data where
  pending : Nat
  deadline : Nat
  topic : Nat
  previous : Nat

structure Links extends base : RenounceFrames.Links where
  authorize : Nat
  put : Nat
  add : Nat

structure Linked (is : List Import) (p : Links) : Prop where
  base : RenounceFrames.Linked is p.base
  authorize : is[p.authorize]? = some auth
  put : is[p.put]? = some write
  add : is[p.add]? = some insert

def admin : RequiredRead.Read := ⟨0,1,2,2,77,2001⟩
def pending : RequiredRead.Read := ⟨3,4,5,0,76,2200⟩
def adminKey (p : Links) (tail : Ops) :=
  (16,p.newVec)::(66,key)::(16,p.append)::tail
def send (p : Links) (d : Data) := make p.base d.topic 24 ++
  [(32,7),(16,p.append),(16,p.map),(66,pack d.previous),(66,pack 14),(16,p.sym),
   (32,2),(16,p.add),(16,p.log),(26,0),(66,2)]
def effects (p : Links) (d : Data) := make p.base d.pending 12 ++
  ((66,0)::(16,p.del)::(26,0)::adminKey p
    ((32,7)::(66,2)::(16,p.put)::(26,0)::send p d))
def grant (p : Links) (d : Data) :=
  (32,5)::(66,address)::(16,p.field)::(guardOps 7 77 ++
    ((16,p.authorize)::(26,0)::effects p d))
def compareOps : Ops :=
  [(34,6),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0),(32,6),(88,0)]
def checkOps (p : Links) (d : Data) := compareOps ++
  ([(69,0),(4,64),(66,errorWord 2203),(16,p.abort),(0,0),(11,0)] ++ grant p d)
def deadlineOps (p : Links) (d : Data) :=
  [(16,p.now),(32,5),(66,pack d.deadline),(66,pack 17),(16,p.sym),(16,p.field)] ++ checkOps p d
def ops (p : Links) (d : Data) := adminKey p (RequiredRead.ops p.base admin
  (make p.base d.pending 12 ++ RequiredRead.ops p.base pending (deadlineOps p d)))

def chief (next : Nat → Trace) := Trace.request vector [] fun v => .request push [v,key] next
def sent (d : Data) (old a : Nat) := vec d.topic 24 fun t =>
  .request push [t,a] fun topics => .request newMap [] fun m =>
  .request fromBytes [pack d.previous,pack 14] fun k => .request insert [m,k,old] fun data =>
  .request event [topics,data] fun _ => .result 2
def changed (d : Data) (old a : Nat) := vec d.pending 12 fun k =>
  .request remove [k,0] fun _ => chief fun j => .request write [j,a,2] fun _ => sent d old a
def authorize (d : Data) (old m : Nat) := Trace.request lookup [m,address] fun a =>
  if a &&& 255 = 77 then .request auth [a] fun _ => changed d old a else .trap
def check (d : Data) (old m now w : Nat) : Trace :=
  if w%2^32 = 4 then if now ≤ w then authorize d old m else abort 2203 else .trap
def deadline (d : Data) (old m : Nat) := Trace.request ledger [] fun now =>
  .request fromBytes [pack d.deadline,pack 17] fun k => .request lookup [m,k] (check d old m now)
def requests (d : Data) := chief fun k => RequiredRead.requests admin k fun old =>
  vec d.pending 12 fun j => RequiredRead.requests pending j (deadline d old)

variable {is : List Import} {p : Links}
theorem key_run (h : Linked is p) (f : Nat) (tail : Ops) (l : Locals) :
    run is (f+3) (adminKey p tail) [] l = chief fun k => run is f tail [k] l := by
  rw [adminKey,call h.base.base.1 (f+2) _ _ _ rfl,chief]
  apply congrArg (Trace.request _ _)
  funext v
  rw [const_run is (f+1),call h.base.base.2.1 f _ _ _ rfl]
  rfl

theorem send_run (h : Linked is p) (d : Data) (l : Locals) :
    run is 17 (send p d) [] l = sent d (l 2) (l 7) := by
  rw [send,make_run h.base 12,sent]
  apply congrArg (vec _ _)
  funext t
  rw [load is 11,call h.base.base.2.1 10 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext topics
  refine Eq.trans (keep h.base.map 9 _ [] [topics] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext m
  rw [const_run is 8,const_run is 7,GroupFrames.symbol_call h.base.sym 6]
  apply congrArg (Trace.request _ _)
  funext k
  rw [load is 5]
  refine Eq.trans (keep h.add 4 _ [l 2,k,m] [topics] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext data
  exact call h.base.log 3 [(26,0),(66,2)] [data,topics] l rfl

theorem effects_run (h : Linked is p) (d : Data) (l : Locals) :
    run is 32 (effects p d) [] l = changed d (l 2) (l 7) := by
  rw [effects,make_run h.base 27,changed]
  apply congrArg (vec _ _)
  funext k
  rw [const_run is 26,call h.base.del 25 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext v
  rw [drop_run is 24,key_run h 21]
  apply congrArg chief
  funext j
  rw [load is 20,const_run is 19,call h.put 18 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  rw [drop_run is 17,send_run h]

theorem grant_run (h : Linked is p) (d : Data) (l : Locals) :
    run is 44 (grant p d) [] l = authorize d (l 2) (l 5) := by
  rw [grant,load is 43,const_run is 42,call h.base.field 41 _ _ _ rfl,authorize]
  apply congrArg (Trace.request _ _)
  funext a
  rw [guard_run is 34,call h.authorize 33 _ _ _ rfl]
  split
  · apply congrArg (Trace.request _ _)
    funext w
    rw [drop_run is 32,effects_run h]
    rfl
  · rfl

theorem compare_step (is : List Import) (f now w : Nat) (l : Locals) (tail : Ops) :
    run is (f+7) (compareOps ++ tail) [w,now] l =
    if (if w%2^32 = 4 then 0 else 1 : Nat) = 0 then
      run is f tail [if now ≤ w then 1 else 0] (update l 6 w)
    else .trap := rfl

theorem expiry_step (is : List Import) (p : Links) (f b : Nat) (l : Locals) (tail : Ops) :
    run is (f+3) ([(69,0),(4,64),(66,errorWord 2203),(16,p.abort),(0,0),(11,0)] ++ tail) [b] l =
      if (if b = 0 then 1 else 0 : Nat) = 0 then
        run is (f+1) tail [] l
      else run is f ((16,p.abort)::(0,0)::tail) [errorWord 2203] l := rfl

theorem check_run (h : Linked is p) (d : Data) (l : Locals) (now w : Nat) :
    run is 53 (checkOps p d) [w,now] l = check d (l 2) (l 5) now w := by
  rw [checkOps,compare_step is 46,expiry_step is p 43,grant_run h,call h.base.abort 42 _ _ _ rfl]
  by_cases tag : w%2^32 = 4 <;> by_cases live : now ≤ w <;>
    simp [check,tag,live,update] <;> rfl

theorem deadline_run (h : Linked is p) (d : Data) (l : Locals) :
    run is 59 (deadlineOps p d) [] l = deadline d (l 2) (l 5) := by
  simp only [deadlineOps,List.cons_append,List.nil_append,deadline]
  rw [call h.base.now 58 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext now
  rw [load is 57,const_run is 56,const_run is 55,GroupFrames.symbol_call h.base.sym 54]
  apply congrArg (Trace.request _ _)
  funext k
  refine Eq.trans (keep h.base.field 53 _ [k,l 5] [now] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext w
  exact check_run h d l now w

theorem runs (h : Linked is p) (d : Data) (l : Locals) :
    run is 99 (ops p d) [] l = requests d := by
  rw [ops,key_run h 96,requests]
  apply congrArg chief
  funext k
  rw [RequiredRead.runs h.base _ _ _ _ 80]
  apply congrArg (RequiredRead.requests _ _)
  funext old
  rw [make_run h.base 75]
  apply congrArg (vec _ _)
  funext j
  rw [RequiredRead.runs h.base _ _ _ _ 59]
  apply congrArg (RequiredRead.requests _ _)
  funext m
  rw [deadline_run h]
  rfl

theorem done (d : Data) : RankFrames.Ends (requests d) := by
  unfold requests chief
  iterate 2 (apply Terminates.request; intro _ _)
  apply RequiredRead.ends
  intro old
  unfold vec
  iterate 3 (apply Terminates.request; intro _ _)
  apply RequiredRead.ends
  intro m
  unfold deadline check
  iterate 3 (apply Terminates.request; intro _ _)
  split
  · split
    · unfold authorize
      apply Terminates.request
      intro a _
      split
      · unfold changed chief sent vec
        iterate 16 (apply Terminates.request; intro _ _)
        exact .result
      · exact .trap
    · exact .request fun _ _ => .trap
  · exact .trap
end AcceptFrames
