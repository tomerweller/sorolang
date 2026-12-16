import CountFrames
namespace MemberFrames
open WasmExecution WasmStorage WasmDecode
open IndexedFrames (pair ttl symbol)
open CountFrames (fromBytes literal longKey literal_run)
open CheckedView (call const_run)
open WasmExpr (pack shortSymbol u32Guard)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def newMap : Import := ([109],[95],0)
def insert : Import := ([109],[48],3)
def fail : Import := ([120],[53],1)
def errorWord (n : Nat) := n * 2^32 + 3
structure Links extends IndexedFrames.Links where
  sym : Nat
  empty : Nat
  put : Nat
  abort : Nat
structure Linked (is : List Import) (p : Links) : Prop where
  base : IndexedFrames.Linked is p.toLinks
  sym : is[p.sym]? = some fromBytes
  empty : is[p.empty]? = some newMap
  put : is[p.put]? = some insert
  abort : is[p.abort]? = some fail

def record (p : Links) : Ops :=
  [(16,p.empty),(66,shortSymbol "role"),(32,0),(16,p.put),
   (66,shortSymbol "index"),(32,1),(16,p.put),(33,3)]
def make (p : Links) (ptr : Nat) := literal ptr 12 p.sym ++ [(32,3),(16,p.helper)]
def probe (p : Links) (ptr : Nat) := make p ptr ++ [(34,4),(66,1),(16,p.has),(167,0)]
def address : Ops := [(34,5),(66,255),(131,0),(66,77),(82,0),(4,64),(0,0),(11,0),(32,5)]
def renew (p : Links) (ptr : Nat) := (33,6)::(make p ptr ++
  [(66,1),(66,pack 1537920),(66,pack 1555200),(16,p.extend),(26,0),(32,6)])
def required (p : Links) (ptr : Nat) :=
  [(4,126),(32,4),(66,1),(16,p.get)] ++ address ++
  ([(5,0),(66,errorWord 2002),(16,p.abort),(0,0),(11,0)] ++ renew p ptr)
def body (p : Links) (ptr : Nat) := probe p ptr ++ required p ptr
def ops (p : Links) (ptr : Nat) :=
  (32,0)::(IndexedFrames.guardOps 2 ++ (u32Guard 1 ++ (record p ++ body p ptr)))

def withRecord (r n : Nat) (k : Nat → Trace) :=
  Trace.request newMap [] fun m => .request insert [m,shortSymbol "role",r] fun t =>
    .request insert [t,shortSymbol "index",n] k
def after (ptr recKey a : Nat) := longKey ptr 12 recKey fun k =>
  .request ttl [k,1,pack 1537920,pack 1555200] fun _ => .result a
def lookup (ptr recKey : Nat) := longKey ptr 12 recKey fun k =>
  .request hasKey [k,1] fun b => if b%2^32 = 0 then
    .request fail [errorWord 2002] fun _ => .trap
  else .request fetch [k,1] fun a => if a &&& 255 = 77 then after ptr recKey a else .trap
def requests (ptr r n : Nat) := withRecord r n (lookup ptr)

variable {is : List Import} {p : Links}
theorem record_run (h : Linked is p) (f : Nat) (tail : Ops) (l : Locals) :
    run is (f+8) (record p ++ tail) [] l =
      withRecord (l 0) (l 1) fun m => run is f tail [] (update l 3 m) := by
  simp only [record,List.cons_append,List.nil_append,withRecord]
  rw [call h.empty (f+7) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext m
  rw [const_run is (f+6),RankFrames.load is (f+5),call h.put (f+4) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext t
  rw [const_run is (f+3),RankFrames.load is (f+2),call h.put (f+1) _ _ _ rfl]
  rfl

theorem make_run (h : Linked is p) (f ptr : Nat) (tail : Ops) (l : Locals) :
    run is (f+5) (make p ptr ++ tail) [] l =
      longKey ptr 12 (l 3) fun k => run is f tail [k] l := by
  rw [make,List.append_assoc,literal_run h.sym (f+2)]
  unfold longKey
  apply congrArg (Trace.request _ _)
  funext w
  exact call h.base.1 f tail [l 3,w] l rfl

theorem probe_run (h : Linked is p) (f ptr : Nat) (tail : Ops) (l : Locals) :
    run is (f+9) (probe p ptr ++ tail) [] l =
      longKey ptr 12 (l 3) fun k => .request hasKey [k,1] fun b =>
        run is f tail [b%2^32] (update l 4 k) := by
  rw [probe,List.append_assoc,make_run h (f+4)]
  apply congrArg (longKey _ _ _)
  funext k
  exact call h.base.2.1 (f+1) ((167,0)::tail) [1,k] (update l 4 k) rfl

theorem setLocal (is : List Import) (f j w : Nat) (tail : Ops) (l : Locals) :
    run is (f+1) ((33,j)::tail) [w] l = run is f tail [] (update l j w) := rfl

theorem renew_run (h : Linked is p) (f ptr a : Nat) (l : Locals) :
    run is (f+13) (renew p ptr) [a] l = after ptr (l 3) a := by
  rw [renew,setLocal is (f+12),make_run h (f+7)]
  unfold after
  apply congrArg (longKey _ _ _)
  funext k
  exact call h.base.2.2.2 (f+3) [(26,0),(32,6)] [pack 1555200,pack 1537920,1,k] (update l 6 a) rfl

theorem addr_run (is : List Import) (f w : Nat) (tail : Ops) (l : Locals) :
    run is (f+7) (address ++ tail) [w] l =
      if w &&& 255 = 77 then run is f tail [w] (update l 5 w) else .trap := by
  refine Eq.trans (b := if (if w &&& 255 = 77 then 0 else 1 : Nat) = 0 then
    run is f tail [w] (update l 5 w) else .trap) ?_ ?_
  · rfl
  by_cases tag : w &&& 255 = 77 <;> simp [tag]

theorem branch (is : List Import) (p : Links) (f ptr b : Nat) (l : Locals) :
    run is (f+3) (required p ptr) [b] l = if b = 0 then
      run is (f+1) ((16,p.abort)::(0,0)::renew p ptr) [errorWord 2002] l else
      run is f ((16,p.get)::(address ++ renew p ptr)) [1,l 4] l := rfl

theorem body_run (h : Linked is p) (ptr : Nat) (l : Locals) :
    run is 36 (body p ptr) [] l = lookup ptr (l 3) := by
  rw [body,probe_run h 27]
  unfold lookup
  apply congrArg (longKey _ _ _)
  funext k
  apply congrArg (Trace.request _ _)
  funext b
  rw [branch is p 24,call h.abort 24 _ _ _ rfl,call h.base.2.2.1 23 _ _ _ rfl]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext w
  rw [addr_run is 16,renew_run h 3]
  rfl

theorem index_run (is : List Import) (tail : Ops) (l : Locals) (ok : l 1 % 2^32 = 4) :
    run is 49 (u32Guard 1 ++ tail) [] l = run is 44 tail [] l := by
  refine Eq.trans (b := if (if l 1 % 2^32 = 4 then 0 else 1 : Nat) = 0 then
    run is 44 tail [] l else .trap) ?_ ?_
  · rfl
  rw [ok]; rfl

theorem runs (h : Linked is p) (ptr : Nat) (l : Locals) (hr : symbol (l 0))
    (hi : l 1 % 2^32 = 4) : run is 60 (ops p ptr) [] l = requests ptr (l 0) (l 1) := by
  have tag : ((if l 0 &&& 255 = 14 then 0 else 1 : Nat) &&&
      (if l 0 &&& 255 = 74 then 0 else 1 : Nat)) = 0 := by
    rcases hr with a|a <;> rw [a] <;> rfl
  rw [ops,RankFrames.load is 59,IndexedFrames.guard_run is 48,ite_eq_left tag,
      index_run is _ (update l 2 (l 0 &&& 255)) hi,record_run h 36]
  unfold requests
  simp only [body_run h]
  rfl

theorem done (ptr r n : Nat) : RankFrames.Ends (requests ptr r n) := by
  unfold requests withRecord lookup longKey IndexedFrames.withKey
  iterate 6 (apply Terminates.request; intro w _)
  split
  · exact .request fun _ _ => .trap
  apply Terminates.request
  intro a _
  split
  · exact .request fun _ _ => .request fun _ _ => .request fun _ _ => .result
  · exact .trap
end MemberFrames
