import LookupRuntime
import SingletonSeeds
namespace RegistryFold
open WasmDecode WasmExecution
open SingletonSeeds (module labels call body loadTwo)
open EmptySeeds (lengthFn itemFn)
open LookupFrames (token mode found)
open WasmExpr (pack)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def step : Import := ([],[77],3)
structure Slots where
  len : Nat
  get : Nat
  cb : Nat
  field : Nat
  fail : Nat
  empty : Nat
  add : Nat
structure Links (is : List Import) (p : Slots) : Prop where
  len : is[p.len]? = some lengthFn
  get : is[p.get]? = some itemFn
  cb : is[p.cb]? = some step
  field : is[p.field]? = some RenounceFrames.lookup
  fail : is[p.fail]? = some MemberFrames.fail
  empty : is[p.empty]? = some MemberFrames.newMap
  add : is[p.add]? = some MemberFrames.insert
def check (p : Slots) (e : Nat) : Ops :=
  [(80,0),(4,64),(66,MemberFrames.errorWord e),(16,p.fail),(0,0),(11,0)]
def flag (p : Slots) (j : Nat) : Ops :=
  [(32,13),(66,found),(16,p.field),(34,j),(66,1),(86,0),(4,64),(0,0),(11,0),(32,j)]
def tail (p : Slots) : Ops :=
  [(32,9),(33,13),(32,2),(167,0),(4,126),(66,1),(5,0)] ++ flag p 14 ++ [(11,0)] ++
  check p 386 ++ [(32,2),(80,0),(4,126),(66,1),(5,0)] ++ flag p 15 ++
  [(80,0),(173,0),(11,0)] ++ check p 387 ++ [(66,2)]
def denied (r : Bool) := MemberFrames.errorWord (if r then 387 else 386)
def verdict (r : Bool) (a : Nat) := Trace.request RenounceFrames.lookup [a,found] fun b =>
  if b > 1 then .trap else if b = r.toNat then
    .request MemberFrames.fail [denied r] fun _ => .trap else .result 2
variable {is : List Import} {p : Slots}
theorem bit (m : Module) (f b j : Nat) (l : Locals) (rest : Ops) :
    frames m (f+5) [] ([(34,j),(66,1),(86,0),(4,64),(0,0),(11,0),(32,j)] ++ rest) [b] l =
      if b > 1 then .trap else frames m f [] rest [b] (update l j b) := by
  refine Eq.trans (b := if (if b > 1 then 1 else 0 : Nat) = 0 then
    frames m f [] rest [update l j b j] (update l j b) else .trap) ?_ ?_
  · rfl
  rw [show update l j b j = b by simp [update]]
  by_cases hb : b > 1 <;> simp [hb]
theorem passed (m : Module) (p : Slots) (f : Nat) (l : Locals) (rest : Ops) :
    frames m (f+4) [] (check p 386 ++ (32,2)::(80,0)::rest) [1] l =
      frames m f [] rest [if l 2 = 0 then 1 else 0] l := rfl
theorem one (m : Module) (f : Nat) (l : Locals) (rest : Ops) :
    frames m (f+1) [] ((66,1)::rest) [] l = frames m f [] rest [1] l := rfl
theorem chooseFlag (m : Module) (p : Slots) (f : Nat) (l : Locals) :
    frames m (f+3) [] ([(4,126),(66,1),(5,0)] ++ flag p 15 ++
        [(80,0),(173,0),(11,0)] ++ check p 387 ++ [(66,2)]) [if true.toNat = 0 then 1 else 0] l =
      frames m f [] ((16,p.field)::((flag p 15).drop 3 ++ [(80,0),(173,0)] ++
        check p 387 ++ [(66,2)])) [found,l 13] l := rfl
theorem finish (h : Links is p) (l : Locals) (r : Bool) (hr : l 2 = r.toNat) :
    frames (module is) 40 [] (tail p) [] l = verdict r (l 9) := by
  let t := update l 13 (l 9)
  have init : frames (module is) 40 [] (tail p) [] l =
      if r.toNat%2^32 = 0 then frames (module is) 35 [] (flag p 14 ++ [(80,0),(4,64),
        (66,MemberFrames.errorWord 386),(16,p.fail),(0,0),(11,0),(32,2),(80,0),(4,126),
        (66,1),(5,0)] ++ flag p 15 ++ [(80,0),(173,0),(11,0)] ++ check p 387 ++ [(66,2)]) [] t
      else frames (module is) 35 [] ([(66,1)] ++ check p 386 ++
        [(32,2),(80,0),(4,126),(66,1),(5,0)] ++ flag p 15 ++ [(80,0),(173,0),(11,0)] ++
        check p 387 ++ [(66,2)]) [] t := by
    rw [← hr]; rfl
  rw [init]
  have same : t 2 = r.toNat := hr
  cases r
  · let rest := (flag p 14).drop 3 ++ check p 386 ++
      [(32,2),(80,0),(4,126),(66,1),(5,0)] ++ flag p 15 ++ [(80,0),(173,0),(11,0)] ++
      check p 387 ++ [(66,2)]
    refine (call h.field 32 [] rest [found,l 9] [] t rfl).trans ?_
    apply congrArg (Trace.request _ _)
    funext b
    refine (bit (module is) 27 b 14 t (rest.drop 7)).trans ?_
    by_cases large : b > 1
    · simp only [large,↓reduceIte]
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · exact call h.fail 23 [] ((0,0)::rest.drop 13) [denied false] [] (update t 14 0) rfl
    · rw [ite_eq_right (by decide : ¬(1:Nat) > 1)]
      refine (passed (module is) p 23 (update t 14 1) (rest.drop 15)).trans ?_
      rw [show update t 14 1 2 = false.toNat from same]
      rfl
  · let rest := (flag p 15).drop 3 ++ [(80,0),(173,0)] ++ check p 387 ++ [(66,2)]
    rw [ite_eq_right (by decide : true.toNat % 2^32 ≠ 0)]
    simp only [List.cons_append,List.nil_append]
    rw [one _ 34]
    refine (passed (module is) p 30 t ([(4,126),(66,1),(5,0)] ++ flag p 15 ++
        [(80,0),(173,0),(11,0)] ++ check p 387 ++ [(66,2)])).trans ?_
    rw [same,chooseFlag _ p 27]
    refine (call h.field 26 [] rest [found,l 9] [] t rfl).trans ?_
    apply congrArg (Trace.request _ _)
    funext b
    refine (bit (module is) 21 b 15 t (rest.drop 7)).trans ?_
    by_cases large : b > 1
    · simp only [large,↓reduceIte]
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · rfl
    · exact call h.fail 15 [] [(0,0),(66,2)] [denied true] [] (update t 15 1) rfl
end RegistryFold
