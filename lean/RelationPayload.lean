import LongUnionTag
import EmptySeeds
namespace RelationPayload
open WasmDecode WasmExecution
open EmptySeeds (itemFn lengthFn)
open WasmExpr (pack)
open RankFrames (load)
open CheckedView (call const_run)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Slots where
  len : Nat
  get : Nat
  sym : Nat
  cmp : Nat
structure Links (is : List Import) (p : Slots) : Prop where
  len : is[p.len]? = some lengthFn
  get : is[p.get]? = some itemFn
  sym : is[p.sym]? = some CountFrames.fromBytes
  cmp : is[p.cmp]? = some WideCompare.cmp
def size (p : Slots) (v n : Nat) : Ops :=
  [(32,v),(16,p.len),(66,pack n),(82,0),(4,64),(0,0),(11,0)]
def fetch (p : Slots) (v j k : Nat) : Ops := [(32,v),(66,pack k),(16,p.get),(34,j)]
def number (p : Slots) (v j k : Nat) := fetch p v j k ++
  [(167,0),(65,4),(71,0),(4,64),(0,0),(11,0),(32,j)]
def custom (p : Slots) (v j : Nat) := fetch p v j 1 ++
  [(66,255),(131,0),(34,j+1),(66,14),(82,0),(32,j+1),(66,74),(82,0),(113,0),
    (4,64),(0,0),(11,0)] ++ number p v (j+2) 2
def payload (p : Slots) (v j : Nat) (extra : Bool) :=
  size p v (if extra then 3 else 2) ++ if extra then custom p v j else number p v j 1
def code (v k : Nat) := Trace.request itemFn [v,pack k] fun w =>
  if w % 2^32 = 4 then .result w else .trap
def named (v : Nat) := Trace.request itemFn [v,pack 1] fun w =>
  if w &&& 255 = 14 ∨ w &&& 255 = 74 then code v 2 else .trap
def requests (v : Nat) (extra : Bool) := Trace.request lengthFn [v] fun n =>
  if n = pack (if extra then 3 else 2) then (if extra then named v else code v 1) else .trap
variable {is : List Import} {p : Slots}
theorem size_run (h : Links is p) (f v n : Nat) (tail : Ops) (l : Locals) :
    run is (f+6) (size p v n ++ tail) [] l =
      .request lengthFn [l v] fun w => if w = pack n then run is (f+1) tail [] l else .trap := by
  simp only [size,List.cons_append,List.nil_append]
  rw [load _ (f+5),call h.len (f+4) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  refine Eq.trans (b := if (if w = pack n then 0 else 1 : Nat) = 0 then
    run is (f+1) tail [] l else .trap) ?_ ?_
  · rfl
  by_cases tag : w = pack n <;> simp [tag]
theorem number_run (h : Links is p) (f v j k : Nat) (l : Locals) :
    run is (f+10) (number p v j k) [] l = code (l v) k := by
  simp only [number,fetch,List.cons_append,List.nil_append]
  rw [load _ (f+9),const_run _ (f+8),call h.get (f+7) _ _ _ rfl,code]
  apply congrArg (Trace.request _ _)
  funext w
  refine Eq.trans (b := if (if w % 2^32 = 4 then 0 else 1 : Nat) = 0 then
    Trace.result (update l j w j) else .trap) ?_ ?_
  · rfl
  by_cases tag : w % 2^32 = 4 <;> simp [tag,update]
theorem guard_run (is : List Import) (f j w : Nat) (tail : Ops) (l : Locals) :
    run is (f+12) ([(34,j),(66,255),(131,0),(34,j+1),(66,14),(82,0),(32,j+1),
        (66,74),(82,0),(113,0),(4,64),(0,0),(11,0)] ++ tail) [w] l =
    if w &&& 255 = 14 ∨ w &&& 255 = 74 then
      run is (f+1) tail [] (update (update l j w) (j+1) (w &&& 255)) else .trap := by
  let t := w &&& 255
  let u := update (update l j w) (j+1) t
  refine Eq.trans (b := if ((if t = 14 then 0 else 1 : Nat) &&&
      (if u (j+1) = 74 then 0 else 1 : Nat)) = 0 then run is (f+1) tail [] u else .trap) ?_ ?_
  · rfl
  rw [show u (j+1) = t by simp [u,update]]
  by_cases left : t = 14 <;> by_cases right : t = 74 <;>
    simp [← show t = w &&& 255 from rfl,left,right,u]
theorem custom_run (h : Links is p) (f v j : Nat) (lt : v < j) (l : Locals) :
    run is (f+24) (custom p v j) [] l = named (l v) := by
  simp only [custom,fetch,List.cons_append,List.nil_append]
  rw [load _ (f+23),const_run _ (f+22),call h.get (f+21) _ _ _ rfl,named]
  apply congrArg (Trace.request _ _)
  funext w
  exact (guard_run is (f+9) j w (number p v (j+2) 2) l).trans (by
    rw [number_run h f]
    simp [update,show v ≠ j by omega,show v ≠ j+1 by omega])
theorem runs (h : Links is p) (f v j : Nat) (lt : v < j) (l : Locals) (extra : Bool) :
    run is (f+29) (payload p v j extra) [] l = requests (l v) extra := by
  rw [payload,size_run h (f+23),requests]
  cases extra <;> simp only [Bool.false_eq_true,↓reduceIte,custom_run h f _ _ lt,number_run h (f+14)]
end RelationPayload
