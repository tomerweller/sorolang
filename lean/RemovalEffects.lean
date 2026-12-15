import CheckedAccept
namespace RemovalEffects
open WasmDecode WasmExecution WasmStorage
open WasmExpr (pack shortSymbol)
open CheckedView (call const_run push vector)
open RankFrames (load withKey Builder)
open SetterFrames (keep drop_run write event)
open MemberFrames (newMap insert withRecord)
open CountFrames (literal literal_run fromBytes longKey)
open RenounceFrames (remove)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

structure Data where
  members : Nat
  groups : Nat
  topic : Nat

-- Private slots are distinct from host imports and from each other.
def rank : Import := ([],[1],2)
def subtract : Import := ([],[2],2)
def move : Import := ([],[3],3)
def erase : Import := ([],[4],1)
def roles : Import := ([],[5],0)
def revoke : Import := ([],[6],3)
def authorize : Import := ([],[7],2)
def manager : Import := ([],[8],1)
def find : Import := ([118],[100],2)
def removeAt : Import := ([118],[50],2)

structure Links extends base : RenounceFrames.Links where
  pair : Nat
  build : Builder
  add : Nat
  put : Nat
  rank : Nat
  sub : Nat
  move : Nat
  erase : Nat
  roles : Nat
  find : Nat
  removeAt : Nat

structure Linked (is : List Import) (p : Links) : Prop where
  base : RenounceFrames.Linked is p.base
  pair : is[p.pair]? = some IndexedFrames.pair
  build : RankFrames.linked is p.build = true
  add : is[p.add]? = some insert
  put : is[p.put]? = some write
  rank : is[p.rank]? = some rank
  sub : is[p.sub]? = some subtract
  move : is[p.move]? = some move
  erase : is[p.erase]? = some erase
  roles : is[p.roles]? = some roles
  find : is[p.find]? = some find
  removeAt : is[p.removeAt]? = some removeAt

def memberOps (p : Links) (ptr r n : Nat) := literal ptr 12 p.sym ++
  [(16,p.map),(66,shortSymbol "role"),(32,r),(16,p.add),
   (66,shortSymbol "index"),(32,n),(16,p.add),(16,p.pair)]
def memberKey (ptr r n : Nat) (k : Nat → Trace) :=
  Trace.request fromBytes [pack ptr,pack 12] fun t =>
    withRecord r n fun m => IndexedFrames.withKey t m k

def rankOps (a r : Nat) : Builder → Ops
  | .pushes v p => [(16,v),(66,RankFrames.key),(16,p),(32,a),(16,p),(32,r),(16,p)]
  | .localKey j => [(66,RankFrames.key),(32,a),(32,r),(16,j)]

def send (p : Links) (d : Data) := RenounceFrames.make p.base d.topic 12 ++
  [(32,1),(16,p.append),(32,0),(16,p.append),(16,p.map),(66,shortSymbol "caller"),
   (32,2),(16,p.add),(16,p.log),(26,0),(66,2)]
def sent (d : Data) (a r c : Nat) := RenounceFrames.vec d.topic 12 fun t =>
  .request push [t,r] fun u => .request push [u,a] fun topics =>
  .request newMap [] fun m => .request insert [m,shortSymbol "caller",c] fun record =>
  .request event [topics,record] fun _ => .result 2

def cleanup (p : Links) (d : Data) :=
  [(32,7),(66,4),(81,0),(4,64),(32,1),(16,p.erase),(26,0),(11,0)] ++ send p d
def cleaned (d : Data) (a r c last : Nat) :=
  if last = 4 then Trace.request erase [r] fun _ => sent d a r c else sent d a r c
def sizeKey (p : Links) (ptr : Nat) := literal ptr 17 p.sym ++ [(32,1),(16,p.pair)]
def resize (p : Links) (d : Data) := sizeKey p d.members ++
  ((32,7)::(66,1)::(16,p.put)::(26,0)::cleanup p d)
def resized (d : Data) (a r c last : Nat) := longKey d.members 17 r fun k =>
  .request write [k,last,1] fun _ => cleaned d a r c last
def deleteOps (p : Links) (d : Data) := memberOps p d.members 1 7 ++
  ((66,1)::(16,p.del)::(26,0)::(rankOps 0 1 p.build ++
    ((66,1)::(16,p.del)::(26,0)::resize p d)))
def deleted (b : Builder) (d : Data) (a r c last : Nat) :=
  memberKey d.members r last fun k => .request remove [k,1] fun _ =>
    withKey b a r fun j => .request remove [j,1] fun _ => resized d a r c last

variable {is : List Import} {p : Links}
theorem member_run (h : Linked is p) (f ptr r n : Nat) (tail : Ops) (l : Locals) :
    run is (f+11) (memberOps p ptr r n ++ tail) [] l =
      memberKey ptr (l r) (l n) fun k => run is f tail [k] l := by
  rw [memberOps,List.append_assoc,literal_run h.base.sym (f+8),memberKey]
  apply congrArg (Trace.request _ _)
  funext t
  simp only [List.cons_append,List.nil_append,withRecord,IndexedFrames.withKey]
  refine Eq.trans (keep h.base.map (f+7) _ [] [t] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext m
  rw [const_run is (f+6),load is (f+5)]
  refine Eq.trans (keep h.add (f+4) _ [l r,shortSymbol "role",m] [t] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext u
  rw [const_run is (f+3),load is (f+2)]
  refine Eq.trans (keep h.add (f+1) _ [l n,shortSymbol "index",u] [t] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext v
  exact call h.pair f tail [v,t] l rfl

theorem rank_run {b : Builder} (h : RankFrames.linked is b = true) (f a r : Nat)
    (tail : Ops) (l : Locals) :
    run is (f+(RankFrames.make b).length) (rankOps a r b ++ tail) [] l =
      withKey b (l a) (l r) fun k => run is f tail [k] l := by
  cases b with
  | localKey j =>
    simp only [RankFrames.linked,beq_iff_eq] at h
    exact call h f tail [l r,l a,RankFrames.key] l rfl
  | pushes v j =>
    simp only [RankFrames.linked,Bool.and_eq_true,beq_iff_eq] at h
    simp only [rankOps,RankFrames.make,List.length_cons,List.length_nil,List.nil_append,
      List.cons_append,withKey]
    rw [call h.1 (f+6) _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext x
    rw [const_run is (f+5),call h.2 (f+4) _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext t
    rw [load is (f+3),call h.2 (f+2) _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext u
    exact call h.2 f tail [l r,u] l rfl

theorem send_run (h : Linked is p) (f : Nat) (d : Data) (l : Locals) :
    run is (f+17) (send p d) [] l = sent d (l 0) (l 1) (l 2) := by
  rw [send,RenounceFrames.make_run h.base (f+12),sent]
  apply congrArg (RenounceFrames.vec _ _)
  funext t
  rw [load is (f+11),call h.base.base.2.1 (f+10) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext u
  rw [load is (f+9),call h.base.base.2.1 (f+8) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext topics
  refine Eq.trans (keep h.base.map (f+7) _ [] [topics] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext m
  rw [const_run is (f+6),load is (f+5)]
  refine Eq.trans (keep h.add (f+4) _ [l 2,shortSymbol "caller",m] [topics] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext record
  exact call h.base.log (f+3) [(26,0),(66,2)] [record,topics] l rfl

theorem clean_step (is : List Import) (p : Links) (f : Nat) (tail : Ops) (l : Locals) :
    run is (f+5) ([(32,7),(66,4),(81,0),(4,64),(32,1),(16,p.erase),(26,0),(11,0)] ++ tail)
      [] l = if (if l 7 = 4 then 1 else 0 : Nat) = 0 then run is (f+1) tail [] l else
      run is f ((16,p.erase)::(26,0)::tail) [l 1] l := rfl

theorem cleanup_run (h : Linked is p) (f : Nat) (d : Data) (l : Locals) :
    run is (f+24) (cleanup p d) [] l = cleaned d (l 0) (l 1) (l 2) (l 7) := by
  rw [cleanup,clean_step is p (f+19),send_run h (f+3),call h.erase (f+18) _ _ _ rfl,cleaned]
  by_cases e : l 7 = 4
  · simp only [e,↓reduceIte,show ¬(1:Nat) = 0 by decide]
    apply congrArg (Trace.request _ _)
    funext w
    rw [drop_run is (f+17),send_run h f]
  · simp [e]

theorem size_run (h : Linked is p) (f ptr : Nat) (tail : Ops) (l : Locals) :
    run is (f+5) (sizeKey p ptr ++ tail) [] l =
      longKey ptr 17 (l 1) fun k => run is f tail [k] l := by
  rw [sizeKey,List.append_assoc,literal_run h.base.sym (f+2),longKey]
  apply congrArg (Trace.request _ _)
  funext t
  exact call h.pair f tail [l 1,t] l rfl

theorem resize_run (h : Linked is p) (f : Nat) (d : Data) (l : Locals) :
    run is (f+33) (resize p d) [] l = resized d (l 0) (l 1) (l 2) (l 7) := by
  rw [resize,size_run h (f+28),resized]
  apply congrArg (longKey _ _ _)
  funext k
  rw [load is (f+27),const_run is (f+26),call h.put (f+25) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  rw [drop_run is (f+24),cleanup_run h f]

def cost (p : Links) (f : Nat) := f+36+(RankFrames.make p.build).length
theorem delete_run (h : Linked is p) (f : Nat) (d : Data) (l : Locals) :
    run is (cost p f+14) (deleteOps p d) [] l = deleted p.build d (l 0) (l 1) (l 2) (l 7) := by
  rw [deleteOps,member_run h (cost p f+3),deleted]
  apply congrArg (memberKey _ _ _)
  funext k
  rw [const_run is (cost p f+2),call h.base.del (cost p f+1) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  rw [drop_run is (cost p f),cost,rank_run h.build (f+36)]
  apply congrArg (withKey _ _ _)
  funext j
  rw [const_run is (f+35),call h.base.del (f+34) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext v
  rw [drop_run is (f+33),resize_run h f]
end RemovalEffects
