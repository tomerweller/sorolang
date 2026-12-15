import WasmScale

namespace WasmParity
open WasmExecution WasmDecode
open WasmExpr (pack arithmeticOps)
open WasmScale (checked)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def operands (d : Nat) : Ops := [(32,0),(66,32),(136,0),(66,pack d),(66,32),(136,0)]
def divide := operands 2 ++ arithmeticOps .div 1 ++ [(33,2)]
def evenOps : Ops := [(32,2)] ++ operands 1 ++ arithmeticOps .sub 3 ++ [(16,1)]
def oddOps : Ops := [(32,2),(32,0),(16,1)]
def compareOps : Ops := [(32,0),(81,0),(4,126)] ++ evenOps ++ [(5,0)] ++ oddOps ++ [(11,0)]
def nonzero : Ops := [(32,2),(66,pack 2),(16,1)] ++ compareOps
def branch : Ops := [(32,0),(66,4),(81,0),(4,126),(66,4),(5,0)] ++ nonzero ++ [(11,0)]
def name : Bytes := [115,117,109]
def image : Module := ⟨[],[1,2],[(name,0)],
  [(3,WasmExpr.u32Guard 0 ++ divide ++ branch ++ [(11,0)]),WasmExpr.helperBody .mul]⟩

def product : Ops := [(32,0),(66,32),(136,0),(32,1),(66,32),(136,0)] ++ arithmeticOps .mul 2
def inputs (a b : Nat) : Locals := fun i => [pack a,pack b][i]?.getD 0
theorem factors (m : Module) (fuel : Nat) (l : Locals) (tail : Ops) :
    frames m (fuel+6) [] ([(32,0),(66,32),(136,0),(32,1),(66,32),(136,0)] ++ tail) [] l =
    frames m fuel [] tail [l 1 >>> 32,l 0 >>> 32] l := by rfl

theorem mul_step (m : Module) (fuel x y : Nat) (l : Locals) :
    frames m (fuel+11) [] (arithmeticOps .mul 2) [y,x] l = WasmScale.raw (x*y) := by rfl

theorem multiply (m : Module) (fuel a b : Nat) (ha : a < 2^32) (hb : b < 2^32) :
    frames m (fuel+17) [] product [] (inputs a b) = checked (a*b) := by
  rw [product,factors _ (fuel+11),mul_step]
  change WasmScale.raw ((pack a >>> 32)*(pack b >>> 32)) = _
  rw [WasmExpr.unpack,WasmExpr.unpack]
  have bound := Nat.mul_lt_mul_of_lt_of_lt ha hb
  exact WasmScale.narrow _ bound

theorem call (fuel a b : Nat) (l : Locals) (tail : Ops) (ha : a < 2^32) (hb : b < 2^32) :
    frames image (fuel+18) [] ((16,1)::tail) [pack b,pack a] l =
    (checked (a*b)).continueWith (fun w => frames image (fuel+17) [] tail [w] l) := by
  rw [← multiply image fuel a b ha hb]
  rfl

theorem lastCall (fuel a b : Nat) (l : Locals) (ha : a < 2^32) (hb : b < 2^32) :
    frames image (fuel+18) [] [(16,1)] [pack b,pack a] l = checked (a*b) := by
  rw [call _ _ _ _ _ ha hb,checked]
  split <;> rfl

theorem subtract (m : Module) (fuel x y w : Nat) (l : Locals) (tail : Ops)
    (h : y ≤ x) (bound : x < 2^32) :
    frames m (fuel+10) [] (arithmeticOps .sub 3 ++ tail) [y,x,w] l =
    frames m fuel [] tail [pack (x-y),w] (update l 3 (x-y)) := by
  let z := sub64 x y
  refine Eq.trans (b := if (if z > 4294967295 then 1 else 0 : Nat) = 0 then
    frames m fuel [] tail [((z <<< 32) % 2^64 ||| 4),w] (update l 3 z) else .trap) ?_ ?_
  · rfl
  have eq : z = x-y := by
    unfold z sub64
    rw [show 2^64+x-y = x-y+2^64 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  simp only [eq,show ¬ x-y > 4294967295 by omega,↓reduceIte,WasmExpr.retag _ (by omega : x-y ≤ 4294967295)]

theorem decrementArgs (m : Module) (fuel : Nat) (l : Locals) (tail : Ops) :
    frames m (fuel+7) [] ((32,2)::(operands 1 ++ tail)) [] l =
    frames m fuel [] tail [1,l 0 >>> 32,l 2] l := by rfl

theorem even_run (fuel x : Nat) (l : Locals) (hx : l 0 = pack x) (hh : l 2 = pack (x/2))
    (bound : x < 2^32) (pos : x ≠ 0) :
    frames image (fuel+35) [] evenOps [] l = checked (x/2*(x-1)) := by
  simp only [evenOps,List.append_assoc,List.nil_append,List.cons_append]
  rw [decrementArgs _ (fuel+28)]
  rw [hx,hh,WasmExpr.unpack,subtract _ (fuel+18) _ _ _ _ _ (by omega) bound]
  exact lastCall fuel _ _ _ (by omega) (by omega)

theorem compare_step (m : Module) (fuel w : Nat) (l : Locals) :
    frames m (fuel+3) [] compareOps [w] l =
    if (if w = l 0 then 1 else 0 : Nat) = 0 then frames m fuel [] oddOps [] l
    else frames m fuel [] evenOps [] l := by rfl

theorem odd_step (m : Module) (fuel : Nat) (l : Locals) :
    frames m (fuel+2) [] oddOps [] l = frames m fuel [] [(16,1)] [l 0,l 2] l := by rfl

theorem parity (fuel x : Nat) (l : Locals) (hx : l 0 = pack x) (hh : l 2 = pack (x/2))
    (bound : x < 2^32) (pos : x ≠ 0) :
    frames image (fuel+38) [] compareOps [pack (x/2*2)] l =
      if x/2*2 = x then checked (x/2*(x-1)) else checked (x/2*x) := by
  rw [compare_step _ (fuel+35),even_run fuel x l hx hh bound pos]
  rw [odd_step _ (fuel+33),hx,hh,lastCall (fuel+15) _ _ _ (by omega) bound]
  have eq : pack (x/2*2) = pack x ↔ x/2*2 = x := by unfold pack; omega
  by_cases h : x/2*2 = x <;> simp [eq,h]

def outcome (x : Nat) : Trace := if x = 0 then .result 4 else
  if x/2*2 = x then checked (x/2*(x-1)) else checked (x/2*x)

theorem zero_step (m : Module) (fuel : Nat) (l : Locals) :
    frames m (fuel+6) [] branch [] l =
    if (if l 0 = 4 then 1 else 0 : Nat) = 0 then
    frames m fuel [] ((16,1)::compareOps) [pack 2,l 2] l else .result 4 := by rfl

theorem branch_run (fuel x : Nat) (l : Locals) (hx : l 0 = pack x) (hh : l 2 = pack (x/2))
    (bound : x < 2^32) : frames image (fuel+45) [] branch [] l = outcome x := by
  rw [zero_step _ (fuel+39)]
  rw [hx,hh,call (fuel+21) _ _ _ _ (by omega) (by decide),checked,
    ite_eq_left (show x/2*2 < 2^32 by omega)]
  rw [Trace.continueWith,outcome]
  have eq : pack x = 4 ↔ x = 0 := by unfold pack; omega
  by_cases h : x = 0
  · simp only [h,↓reduceIte]; rfl
  · simp only [eq,h,↓reduceIte]
    exact parity fuel x l hx hh bound h

theorem div_step (m : Module) (fuel x d : Nat) (l : Locals) (tail : Ops) (hd : d ≠ 0) :
    frames m (fuel+1) [] ((128,0)::tail) [d,x] l = frames m fuel [] tail [x/d] l := by
  change (match WasmDecode.next Outcome.ok (128,0) [d,x] l with
    | .ok s ls => frames m fuel [] tail s ls
    | .trap => Trace.trap
    | .invalid => Trace.invalid) = _
  simp only [WasmDecode.next,hd,↓reduceIte]

theorem quotient (m : Module) (fuel x d : Nat) (l : Locals) (tail : Ops)
    (hd : d ≠ 0) (bound : x < 2^32) :
    frames m (fuel+11) [] (arithmeticOps .div 1 ++ ((33,2)::tail)) [d,x] l =
      frames m fuel [] tail [] (update (update l 1 (x/d)) 2 (pack (x/d))) := by
  let z := x/d
  have le : z ≤ 4294967295 := Nat.le_trans (Nat.div_le_self _ _) (by omega)
  have step : frames m (fuel+11) [] (arithmeticOps .div 1 ++ ((33,2)::tail)) [d,x] l =
      frames m (fuel+10) [] ((arithmeticOps .div 1).drop 1 ++ ((33,2)::tail)) [z] l := by
    exact div_step m (fuel+10) x d l ((arithmeticOps .div 1).drop 1 ++ ((33,2)::tail)) hd
  rw [step]
  refine Eq.trans (b := if (if z > 4294967295 then 1 else 0 : Nat) = 0 then
    frames m fuel [] tail [] (update (update l 1 z) 2 (((z <<< 32) % 2^64) ||| 4)) else .trap) ?_ ?_
  · rfl
  simp only [show ¬ z > 4294967295 by omega,↓reduceIte,WasmExpr.retag z le,z]

theorem start (fuel x : Nat) :
    enterExport image name [pack x] fuel = frames image fuel [] (WasmExpr.u32Guard 0 ++
      (operands 2 ++ (arithmeticOps .div 1 ++ ((33,2)::branch)))) []
      (fun i => [pack x][i]?.getD 0) := by rfl

theorem execution (fuel x : Nat) (bound : x < 2^32) :
    enterExport image name [pack x] (fuel+67) = outcome x := by
  let l : Locals := fun i => [pack x][i]?.getD 0
  have tag : l 0 % 2^32 = 4 := by change pack x % 2^32 = 4; unfold pack; omega
  rw [start,WasmScale.guard_run _ (fuel+62) _ l tag,operands,WasmScale.load _ (fuel+56),
    show l 0 = pack x by rfl,WasmExpr.unpack,WasmExpr.unpack,
    quotient _ (fuel+45) _ _ _ _ (by decide) bound]
  exact branch_run fuel x _ rfl rfl bound
end WasmParity
