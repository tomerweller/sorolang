import CheckedRole
namespace RankFrames
open WasmExecution WasmDecode WasmStorage
open IndexedFrames (symbol guardOps guard_run ttl)
open WasmExpr (pack)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def key := WasmExpr.shortSymbol "HasRole"
def triple : Import := ([],[],3)
inductive Builder where
  | pushes (newVec push : Nat)
  | localKey (idx : Nat)

structure Links where
  build : Builder
  has : Nat
  get : Nat
  extend : Nat

def linked (is : List Import) : Builder → Bool
  | .pushes v p => is[v]? == some CheckedView.vector && is[p]? == some CheckedView.push
  | .localKey j => is[j]? == some triple

def make : Builder → Ops
  | .pushes v p => [(16,v),(66,key),(16,p),(32,0),(16,p),(32,1),(16,p)]
  | .localKey j => [(66,key),(32,0),(32,1),(16,j)]

def withKey (b : Builder) (a r : Nat) (k : Nat → Trace) : Trace :=
  match b with
  | .pushes .. => .request CheckedView.vector [] fun v =>
    .request CheckedView.push [v,key] fun t => .request CheckedView.push [t,a] fun u =>
    .request CheckedView.push [u,r] k
  | .localKey .. => .request triple [key,a,r] k

def probe (p : Links) (j : Nat) := make p.build ++ [(34,j),(66,1),(16,p.has),(167,0)]
def renew (p : Links) := make p.build ++
  [(66,1),(66,pack 1537920),(66,pack 1555200),(16,p.extend),(26,0)]
def word : Ops := [(34,4),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0),(32,4)]
def read (p : Links) := probe p 4 ++ ([(4,126),(32,4),(66,1),(16,p.get)] ++
  word ++ [(5,0),(66,2),(11,0)])
def body (p : Links) := probe p 3 ++ ((4,64)::(renew p ++ ((11,0)::read p)))
def args : Ops := [(32,0),(66,255),(131,0),(66,77),(82,0),(4,64),(0,0),(11,0),(32,1)]
def ops (p : Links) := args ++ (guardOps 2 ++ body p)

def readTrace (b : Builder) (a r : Nat) := withKey b a r fun k =>
  .request hasKey [k,1] fun hit => if hit % 2^32 = 0 then .result 2 else
    .request fetch [k,1] fun w => if w % 2^32 = 4 then .result w else .trap
def requests (b : Builder) (a r : Nat) := withKey b a r fun k =>
  .request hasKey [k,1] fun hit =>
    if hit % 2^32 = 0 then readTrace b a r else withKey b a r fun v =>
      .request ttl [v,1,pack 1537920,pack 1555200] fun _ => readTrace b a r

variable {is : List Import} {p : Links}
theorem load (is : List Import) (f i : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    run is (f+1) ((32,i)::tail) s l = run is f tail (l i::s) l := rfl

theorem make_run {b : Builder} (h : linked is b = true) (f : Nat) (tail : Ops) (l : Locals) :
    run is (f+(make b).length) (make b ++ tail) [] l =
      withKey b (l 0) (l 1) fun k => run is f tail [k] l := by
  cases b with
  | localKey idx =>
    simp only [linked,beq_iff_eq] at h
    exact CheckedView.call h f tail [l 1,l 0,key] l rfl
  | pushes v j =>
    simp only [linked,Bool.and_eq_true,beq_iff_eq] at h
    simp only [make,List.length_cons,List.length_nil,List.cons_append,List.nil_append,withKey]
    rw [CheckedView.call h.1 (f+6) _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext x
    rw [CheckedView.const_run is (f+5),CheckedView.call h.2 (f+4) _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext y
    rw [load is (f+3),CheckedView.call h.2 (f+2) _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext z
    rw [load is (f+1),CheckedView.call h.2 f _ _ _ rfl]
    rfl

structure Linked (is : List Import) (p : Links) : Prop where
  build : linked is p.build = true
  has : is[p.has]? = some hasKey
  get : is[p.get]? = some fetch
  extend : is[p.extend]? = some ttl

theorem probe_run (h : Linked is p) (f j : Nat) (tail : Ops) (l : Locals) :
    run is (f+4+(make p.build).length) (probe p j ++ tail) [] l =
      withKey p.build (l 0) (l 1) fun k => .request hasKey [k,1] fun b =>
        run is f tail [b%2^32] (update l j k) := by
  rw [probe,List.append_assoc,make_run h.build]
  apply congrArg (withKey _ _ _)
  funext k
  exact CheckedView.call h.has (f+1) ((167,0)::tail) [1,k] (update l j k) rfl

theorem renew_run (h : Linked is p) (f : Nat) (tail : Ops) (l : Locals) :
    run is (f+5+(make p.build).length) (renew p ++ tail) [] l =
      withKey p.build (l 0) (l 1) fun k =>
        .request ttl [k,1,pack 1537920,pack 1555200] fun _ => run is f tail [] l := by
  rw [renew,List.append_assoc,make_run h.build]
  apply congrArg (withKey _ _ _)
  funext k
  exact CheckedView.call h.extend (f+1) ((26,0)::tail) [pack 1555200,pack 1537920,1,k] l rfl

theorem branch (is : List Import) (f i b : Nat) (l : Locals) :
    run is (f+3) ([(4,126),(32,4),(66,1),(16,i)] ++ word ++ [(5,0),(66,2),(11,0)]) [b] l =
      if b = 0 then Trace.result 2 else run is f ((16,i)::word) [1,l 4] l := rfl

theorem word_run (is : List Import) (f w : Nat) (l : Locals) :
    run is (f+8) word [w] l = if w%2^32 = 4 then .result w else .trap := by
  refine Eq.trans (b := if (if w%2^32 = 4 then 0 else 1 : Nat) = 0 then
    Trace.result w else .trap) ?_ ?_
  · rfl
  by_cases tag : w%2^32 = 4 <;> simp [tag]

theorem read_run (h : Linked is p) (f : Nat) (l : Locals) :
    run is (f+16+(make p.build).length) (read p) [] l = readTrace p.build (l 0) (l 1) := by
  rw [read,probe_run h (f+12)]
  unfold readTrace
  apply congrArg (withKey _ _ _)
  funext k
  apply congrArg (Trace.request _ _)
  funext b
  rw [branch is (f+9),CheckedView.call h.get (f+8) _ _ _ rfl]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext w
  exact word_run is f w _

theorem conditional (is : List Import) (p : Links) (f b : Nat) (l : Locals) :
    run is (f+1) ((4,64)::(renew p ++ ((11,0)::read p))) [b] l =
      if b = 0 then run is f (read p) [] l else run is f (renew p ++ read p) [] l := by
  obtain ⟨bld,_,_,_⟩ := p
  cases bld <;> rfl

def fuel (p : Links) :=
  let n := (make p.build).length
  16+n+5+n+1+4+n+17

theorem args_run (is : List Import) (f : Nat) (tail : Ops) (l : Locals)
    (ha : l 0 &&& 255 = 77) :
    run is (f+8) (args ++ tail) [] l = run is (f+1) tail [l 1] l := by
  refine Eq.trans (b := if (if l 0 &&& 255 = 77 then 0 else 1 : Nat) = 0 then
    run is (f+1) tail [l 1] l else .trap) ?_ ?_
  · rfl
  rw [ha]; rfl

theorem runs (h : Linked is p) (l : Locals) (ha : l 0 &&& 255 = 77) (hr : symbol (l 1)) :
    run is (fuel p) (ops p) [] l = requests p.build (l 0) (l 1) := by
  let n := (make p.build).length
  let f := 16+n+5+n
  have test : ((if l 1 &&& 255 = 14 then 0 else 1 : Nat) &&&
      (if l 1 &&& 255 = 74 then 0 else 1 : Nat)) = 0 := by
    rcases hr with a|a <;> rw [a] <;> rfl
  change run is (f+1+4+n+17) _ _ _ = _
  rw [ops,args_run is (f+1+4+n+9) _ _ ha]
  have eq : f+1+4+n+9+1 = (f+1+4+n-1)+11 := by omega
  have size : f+1+4+n-1+1 = f+1+4+(make p.build).length := by unfold n; omega
  rw [eq,guard_run,ite_eq_left test,size,body,probe_run h (f+1)]
  unfold requests
  apply congrArg (withKey _ _ _)
  funext k
  apply congrArg (Trace.request _ _)
  funext b
  rw [conditional is p f]
  have extra : f = (n+5)+16+(make p.build).length := by unfold f n; omega
  rw [extra,read_run h (n+5),← extra]
  unfold f n
  rw [renew_run h (16+(make p.build).length)]
  simp only [read_run h 0]
  <;> rfl

abbrev Ends := Terminates (fun _ _ _ => True)
theorem key_done (b : Builder) (a r : Nat) (k : Nat → Trace) (done : ∀ w, Ends (k w)) :
    Ends (withKey b a r k) := by
  cases b
  · exact .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ => done _
  · exact .request fun _ _ => done _

theorem finishes (b : Builder) (a r : Nat) : Ends (requests b a r) := by
  have final : Ends (readTrace b a r) := by
    apply key_done
    intro k
    apply Terminates.request
    intro hit _
    split
    · exact .result
    · apply Terminates.request
      intro w _
      split
      · exact .result
      · exact .trap
  apply key_done
  intro k
  apply Terminates.request
  intro hit _
  split
  · exact final
  · apply key_done
    intro v
    exact .request fun _ _ => final
end RankFrames
