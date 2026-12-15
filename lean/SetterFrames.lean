import AdminImage
import GroupFrames
namespace SetterFrames
open WasmDecode WasmExecution WasmStorage
open WasmExpr (pack)
open CheckedView (vector push call const_run)
open MemberFrames (newMap insert)
open CountFrames (fromBytes)
open RankFrames (load)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def write : Import := ([108],[95],3)
def event : Import := ([120],[49],2)
structure Data where
  topic : Nat
  previous : Nat
  next : Nat
structure Links where
  helper : Nat
  has : Nat
  get : Nat
  put : Nat
  empty : Nat
  append : Nat
  sym : Nat
  map : Nat
  add : Nat
  log : Nat
structure Linked (is : List Import) (p : Links) (localFn : Import) : Prop where
  helper : is[p.helper]? = some localFn
  arity : localFn.2.2 = 2
  has : is[p.has]? = some hasKey
  get : is[p.get]? = some fetch
  put : is[p.put]? = some write
  empty : is[p.empty]? = some CheckedView.vector
  append : is[p.append]? = some push
  sym : is[p.sym]? = some fromBytes
  map : is[p.map]? = some newMap
  add : is[p.add]? = some MemberFrames.insert
  log : is[p.log]? = some event

def key := WasmExpr.shortSymbol "RoleAdmin"
def send (p : Links) (d : Data) : Ops :=
  [(16,p.empty),(66,pack d.topic),(66,pack 18),(16,p.sym),(16,p.append),(32,0),(16,p.append),
   (16,p.map),(66,pack d.previous),(66,pack 19),(16,p.sym),(32,8),(16,p.add),
   (66,pack d.next),(66,pack 14),(16,p.sym),(32,1),(16,p.add),(16,p.log),(26,0),(66,2)]
def effects (p : Links) (d : Data) : Ops :=
  [(33,8),(66,key),(32,0),(16,p.helper),(32,1),(66,1),(16,p.put),(26,0)] ++ send p d
def branch (p : Links) (d : Data) :=
  [(4,126),(32,5),(66,1),(16,p.get),(34,6)] ++ IndexedFrames.guardOps 7 ++
  ([(32,6),(5,0),(66,14),(11,0)] ++ effects p d)
def ops (p : Links) (d : Data) :=
  [(66,key),(32,0),(16,p.helper),(34,5),(66,1),(16,p.has),(167,0)] ++ branch p d

def emitTrace (d : Data) (r a old : Nat) : Trace :=
  .request vector [] fun v => .request fromBytes [pack d.topic,pack 18] fun t =>
  .request push [v,t] fun u => .request push [u,r] fun topics =>
  .request newMap [] fun m => .request fromBytes [pack d.previous,pack 19] fun prev =>
  .request insert [m,prev,old] fun half => .request fromBytes [pack d.next,pack 14] fun next =>
  .request insert [half,next,a] fun data => .request event [topics,data] fun _ => .result 2
def save (fn : Import) (d : Data) (r a old : Nat) : Trace :=
  .request fn [key,r] fun k => .request write [k,a,1] fun _ => emitTrace d r a old
def requests (fn : Import) (d : Data) (r a : Nat) : Trace :=
  .request fn [key,r] fun k => .request hasKey [k,1] fun b =>
    if b%2^32 = 0 then save fn d r a 14 else .request fetch [k,1] fun w =>
      if ((if w &&& 255 = 14 then 0 else 1 : Nat) &&&
          (if w &&& 255 = 74 then 0 else 1 : Nat)) = 0 then save fn d r a w else .trap

theorem keep {is : List Import} {i : Nat} {fn : Import} (link : is[i]? = some fn)
    (f : Nat) (tail : Ops) (args s : List Nat) (l : Locals) (arity : fn.2.2 = args.length) :
    run is (f+1) ((16,i)::tail) (args ++ s) l =
      .request fn args.reverse fun w => run is f tail (w::s) l := by
  rw [run_succ,transition,link]
  simp [arity]

variable {is : List Import} {p : Links} {fn : Import}
theorem emit_run (h : Linked is p fn) (f : Nat) (d : Data) (l : Locals) :
    run is (f+22) (send p d) [] l = emitTrace d (l 0) (l 1) (l 8) := by
  unfold send emitTrace
  rw [call h.empty (f+21) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext v
  rw [const_run is (f+20),const_run is (f+19),GroupFrames.symbol_call h.sym (f+18)]
  apply congrArg (Trace.request _ _)
  funext t
  rw [call h.append (f+17) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext u
  rw [load is (f+16),call h.append (f+15) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext topics
  have start := keep h.map (f+14) ([(66,pack d.previous),(66,pack 19),(16,p.sym),(32,8),
    (16,p.add),(66,pack d.next),(66,pack 14),(16,p.sym),(32,1),(16,p.add),(16,p.log),
    (26,0),(66,2)]) [] [topics] l rfl
  simp only [List.nil_append,List.reverse_nil] at start
  rw [start]
  apply congrArg (Trace.request _ _)
  funext m
  rw [const_run is (f+13),const_run is (f+12),GroupFrames.symbol_call h.sym (f+11)]
  apply congrArg (Trace.request _ _)
  funext prev
  rw [load is (f+10)]
  refine Eq.trans (keep h.add (f+9) [(66,pack d.next),(66,pack 14),(16,p.sym),(32,1),
    (16,p.add),(16,p.log),(26,0),(66,2)] [l 8,prev,m] [topics] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext half
  rw [const_run is (f+8),const_run is (f+7),GroupFrames.symbol_call h.sym (f+6)]
  apply congrArg (Trace.request _ _)
  funext next
  rw [load is (f+5)]
  refine Eq.trans (keep h.add (f+4) [(16,p.log),(26,0),(66,2)] [l 1,next,half] [topics] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext data
  exact call h.log (f+3) [(26,0),(66,2)] [data,topics] l rfl

theorem drop_run (is : List Import) (f w : Nat) (tail : Ops) (l : Locals) :
    run is (f+1) ((26,0)::tail) [w] l = run is f tail [] l := rfl

theorem wrap_run (is : List Import) (f w : Nat) (tail : Ops) (l : Locals) :
    run is (f+1) ((167,0)::tail) [w] l = run is f tail [w%2^32] l := rfl

theorem effect_run (h : Linked is p fn) (f : Nat) (d : Data) (l : Locals) (old : Nat) :
    run is (f+30) (effects p d) [old] l = save fn d (l 0) (l 1) old := by
  simp only [effects,List.cons_append,List.nil_append,save]
  rw [MemberFrames.setLocal is (f+29),const_run is (f+28),load is (f+27),
      call h.helper (f+26) _ [_,key] _ h.arity]
  apply congrArg (Trace.request _ _)
  funext k
  rw [load is (f+25),const_run is (f+24),call h.put (f+23) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  rw [drop_run is (f+22),emit_run h f]
  rfl

theorem choose (is : List Import) (p : Links) (d : Data) (f b : Nat) (l : Locals) :
    run is (f+3) (branch p d) [b] l =
      if b = 0 then run is (f+1) (effects p d) [14] l else
        run is f ((16,p.get)::(34,6)::(IndexedFrames.guardOps 7 ++ ((32,6)::effects p d))) [1,l 5] l := rfl

theorem tee (is : List Import) (f i w : Nat) (tail : Ops) (l : Locals) :
    run is (f+1) ((34,i)::tail) [w] l = run is f tail [w] (update l i w) := rfl

theorem runs (h : Linked is p fn) (d : Data) (l : Locals) :
    run is 53 (ops p d) [] l = requests fn d (l 0) (l 1) := by
  simp only [ops,List.cons_append,List.nil_append,requests]
  rw [const_run is 52,load is 51,call h.helper 50 _ [_,key] _ h.arity]
  apply congrArg (Trace.request _ _)
  funext k
  rw [tee is 49,const_run is 48,call h.has 47 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext b
  rw [wrap_run is 46,choose is p d 43,effect_run h 14,call h.get 42 _ _ _ rfl]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext w
  rw [tee is 41,IndexedFrames.guard_run is 30,load is 30,effect_run h 0]
  rfl

theorem done (fn : Import) (d : Data) (r a : Nat) : RankFrames.Ends (requests fn d r a) := by
  have last (w : Nat) : RankFrames.Ends (save fn d r a w) := by
    unfold save emitTrace
    iterate 12 (apply Terminates.request; intro x _)
    exact .result
  unfold requests
  iterate 2 (apply Terminates.request; intro x _)
  split
  · exact last _
  apply Terminates.request
  intro w _
  repeat' first | split | exact last _ | exact .trap
end SetterFrames
