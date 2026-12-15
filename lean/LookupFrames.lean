import RelationSource
namespace LookupFrames
open WasmDecode WasmExecution
open RankFrames (load)
open WasmExpr (shortSymbol)
open CheckedView (call const_run)
open RenounceFrames (lookup)
open MemberFrames (newMap insert)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def code : Import := ([],[74],1)
def allowed : Import := ([],[75],2)
def restricted : Import := ([],[76],2)
structure Slots where
  get : Nat
  empty : Nat
  add : Nat
  decode : Nat
  allow : Nat
  restrict : Nat
structure Links (is : List Import) (p : Slots) : Prop where
  get : is[p.get]? = some lookup
  empty : is[p.empty]? = some newMap
  add : is[p.add]? = some insert
  decode : is[p.decode]? = some code
  allow : is[p.allow]? = some allowed
  restrict : is[p.restrict]? = some restricted

def token := shortSymbol "token"
def mode := shortSymbol "restrict"
def found := shortSymbol "found"
def country := shortSymbol "country"
def project (idx arg key j tag : Nat) : Ops :=
  [(32,arg),(66,key),(16,idx),(34,j),(66,255),(131,0),(66,tag),(82,0),(4,64),(0,0),(11,0),(32,j)]
def field (p : Slots) := project p.get
def flag (p : Slots) (key j : Nat) : Ops :=
  [(32,0),(66,key),(16,p.get),(34,j),(66,1),(86,0),(4,64),(0,0),(11,0),(32,j)]
def rebuild (p : Slots) :=
  [(33,9),(16,p.empty),(66,token)] ++ (field p 0 token 10 77 ++
    (16,p.add)::(66,mode)::(flag p mode 11 ++ [(16,p.add),(66,found),(32,9),(16,p.add)]))
def rebuilt (a b : Nat) :=
  Trace.request newMap [] fun m => .request lookup [a,token] fun t =>
    if t &&& 255 = 77 then .request insert [m,token,t] fun u =>
      .request lookup [a,mode] fun r => if r > 1 then .trap else
        .request insert [u,mode,r] fun v => .request insert [v,found,b] Trace.result
    else .trap

variable {p : Slots} {is : List Import}
theorem project_run {idx : Nat} (h : is[idx]? = some lookup) (arg key j tag f : Nat)
    (rest : Ops) (s : List Nat) (l : Locals) :
    run is (f+10) (project idx arg key j tag ++ rest) s l =
      .request lookup [l arg,key] fun w => if w &&& 255 = tag then
        run is f rest (w::s) (update l j w) else .trap := by
  simp only [project,List.cons_append,List.nil_append]
  rw [load _ (f+9),const_run _ (f+8)]
  refine Eq.trans (SetterFrames.keep h (f+7) _ [key,l arg] s l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext w
  let u := update l j w
  refine Eq.trans (b := if (if w &&& 255 = tag then 0 else 1 : Nat) = 0 then
    run is f rest (u j::s) u else .trap) ?_ ?_
  · rfl
  rw [show u j = w by simp [u,update]]
  by_cases ok : w &&& 255 = tag <;> simp [ok,u]
theorem field_run (h : Links is p) (arg key j tag f : Nat) (rest : Ops) (s : List Nat) (l : Locals) :
    run is (f+10) (field p arg key j tag ++ rest) s l =
      .request lookup [l arg,key] fun w => if w &&& 255 = tag then
        run is f rest (w::s) (update l j w) else .trap :=
  project_run h.get arg key j tag f rest s l
theorem flag_run (h : Links is p) (key j f : Nat) (rest : Ops) (s : List Nat) (l : Locals) :
    run is (f+8) (flag p key j ++ rest) s l =
      .request lookup [l 0,key] fun w => if w > 1 then .trap else
        run is f rest (w::s) (update l j w) := by
  simp only [flag,List.cons_append,List.nil_append]
  rw [load _ (f+7),const_run _ (f+6)]
  refine Eq.trans (SetterFrames.keep h.get (f+5) _ [key,l 0] s l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext w
  let u := update l j w
  refine Eq.trans (b := if (if w > 1 then 1 else 0 : Nat) = 0 then
    run is f rest (u j::s) u else .trap) ?_ ?_
  · rfl
  rw [show u j = w by simp [u,update]]
  by_cases ok : w > 1 <;> simp [ok,u]
theorem save (is : List Import) (f j w : Nat) (rest : Ops) (l : Locals) :
    run is (f+1) ((33,j)::rest) [w] l = run is f rest [] (update l j w) := rfl
theorem rebuild_run (h : Links is p) (f b : Nat) (l : Locals) :
    run is (f+28) (rebuild p) [b] l = rebuilt (l 0) b := by
  simp only [rebuild,List.cons_append,List.nil_append]
  rw [save _ (f+27),call h.empty (f+26) _ _ _ rfl,rebuilt]
  apply congrArg (Trace.request _ _)
  funext m
  rw [const_run _ (f+25),field_run h _ _ _ _ (f+15)]
  apply congrArg (Trace.request _ _)
  funext t
  split
  · rw [call h.add (f+14) _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext u
    rw [const_run _ (f+13),flag_run h _ _ (f+5)]
    apply congrArg (Trace.request _ _)
    funext r
    split
    · rfl
    · rw [call h.add (f+4) _ _ _ rfl]
      apply congrArg (Trace.request _ _)
      funext v
      rw [const_run _ (f+3),load _ (f+2),call h.add (f+1) _ _ _ rfl]
      rfl
  · rfl
def branch (p : Slots) (j fn : Nat) :=
  field p 0 token j 77 ++ [(32,4),(16,fn)]
def choose (p : Slots) : Ops :=
  (167,0)::(4,126)::(branch p 7 p.restrict ++ (5,0)::(branch p 8 p.allow ++ [(11,0)]))
def checkMode (p : Slots) := flag p mode 6 ++ choose p
def short (p : Slots) : Ops :=
  [(167,0),(4,126),(66,1),(5,0)] ++ (checkMode p ++ [(11,0)]) ++ rebuild p
def ops (p : Slots) :=
  field p 1 country 3 75 ++ (16,p.decode)::(33,4)::(flag p found 5 ++ short p)

def probe (fn : Import) (a n : Nat) := Trace.request lookup [a,token] fun t =>
  if t &&& 255 = 77 then .request fn [t,n] (rebuilt a) else .trap
def query (a n : Nat) := Trace.request lookup [a,mode] fun r =>
  if r > 1 then .trap else probe (if r%2^32 = 0 then allowed else restricted) a n
def after (a n : Nat) := Trace.request lookup [a,found] fun b =>
  if b > 1 then .trap else if b%2^32 = 0 then query a n else rebuilt a 1
def requests (a x : Nat) := Trace.request lookup [x,country] fun v =>
  if v &&& 255 = 75 then .request code [v] (after a) else .trap
theorem branch_run (h : Links is p) {fn : Import} {idx : Nat} (link : is[idx]? = some fn)
    (arity : fn.2.2 = 2) (j : Nat) (hi : 4 < j) (l : Locals) :
    run is 40 (branch p j idx ++ rebuild p) [] l = probe fn (l 0) (l 4) := by
  rw [branch,List.append_assoc,field_run h _ _ _ _ 30,probe]
  apply congrArg (Trace.request _ _)
  funext t
  split
  · simp only [List.cons_append,List.nil_append]
    rw [load _ 29,call link 28 _ [update l j t 4,t] _ arity]
    simp only [rebuild_run h 0,update,show 4 ≠ j by omega,show 0 ≠ j by omega,↓reduceIte]
    rfl
  · rfl
theorem choose_run (h : Links is p) (r : Nat) (l : Locals) :
    run is 42 (choose p ++ rebuild p) [r] l =
      probe (if r%2^32 = 0 then allowed else restricted) (l 0) (l 4) := by
  refine Eq.trans (b := if r%2^32 = 0 then run is 40 (branch p 8 p.allow ++ rebuild p) [] l
    else run is 40 (branch p 7 p.restrict ++ rebuild p) [] l) ?_ ?_
  · rfl
  rw [branch_run h h.allow rfl _ (by decide),branch_run h h.restrict rfl _ (by decide)]
  split <;> rfl
theorem mode_run (h : Links is p) (l : Locals) :
    run is 50 (checkMode p ++ rebuild p) [] l = query (l 0) (l 4) := by
  rw [checkMode,List.append_assoc,flag_run h _ _ 42,query]
  apply congrArg (Trace.request _ _)
  funext r
  rw [choose_run h]
  rfl
theorem short_run (h : Links is p) (l : Locals) (b : Nat) :
    run is 52 (short p) [b] l =
      if b%2^32 = 0 then query (l 0) (l 4) else rebuilt (l 0) 1 := by
  refine Eq.trans (b := if b%2^32 = 0 then run is 50 (checkMode p ++ rebuild p) [] l
    else run is 50 ((66,1)::rebuild p) [] l) ?_ ?_
  · rfl
  rw [mode_run h,const_run _ 49,rebuild_run h 21]
theorem runs (h : Links is p) (l : Locals) :
    run is 72 (ops p) [] l = requests (l 0) (l 1) := by
  rw [ops,field_run h _ _ _ _ 62,requests]
  apply congrArg (Trace.request _ _)
  funext v
  split
  · rw [call h.decode 61 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext n
    rw [save _ 60,flag_run h _ _ 52,after]
    apply congrArg (Trace.request _ _)
    funext b
    rw [short_run h]
    rfl
  · rfl
end LookupFrames
