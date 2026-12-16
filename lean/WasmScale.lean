import WasmFrames
import WasmExpr

namespace WasmScale
open WasmExecution WasmDecode
open WasmExpr (pack U arithmeticOps u32Guard)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def scale (factor : Nat) : Ops :=
  [(32,0),(66,32),(136,0),(66,pack factor),(66,32),(136,0)] ++ arithmeticOps .mul 1
def finish : Ops := [(66,32),(136,0)] ++ arithmeticOps .add 2 ++ [(34,3)]
def caller : Ops := [(32,0),(66,32),(136,0),(32,1),(16,0)] ++ finish
def image (name : Bytes) (factor : Nat) : Module :=
  ⟨[],[1,2],[(name,1)],[(1,scale factor ++ [(11,0)]),
    (2,u32Guard 0 ++ u32Guard 1 ++ caller ++ [(11,0)])]⟩

def checked (n : Nat) : Trace := if n < 2^32 then .result (pack n) else .trap
def sum (a b factor : Nat) : Trace :=
  if b*factor < 2^32 then checked (a+b*factor) else .trap

theorem narrow (n : Nat) (h : n < 2^64) :
    (if (if n % 2^64 > 4294967295 then 1 else 0 : Nat) = 0 then
       Trace.result (((n % 2^64) <<< 32) % 2^64 ||| 4) else .trap) = checked n := by
  rw [Nat.mod_eq_of_lt h,checked]
  by_cases ok : n < 2^32
  · simp [ok,show ¬ n > 4294967295 by omega,WasmExpr.retag _ (by omega : n ≤ 4294967295)]
  · simp [ok,show n > 4294967295 by omega]

variable (m : Module)
theorem guard_run (fuel i : Nat) (l : Locals) (ok : l i % 2^32 = 4) (tail : Ops) :
    frames m (fuel+5) [] (u32Guard i ++ tail) [] l = frames m fuel [] tail [] l := by
  refine Eq.trans (b := if (if l i % 2^32 = 4 then 0 else 1 : Nat) = 0 then
    frames m fuel [] tail [] l else frames m fuel [] ((0,0)::tail) [] l) ?_ ?_
  · rfl
  simp only [ok,↓reduceIte]

def raw (n : Nat) : Trace :=
  if (if n % 2^64 > 4294967295 then 1 else 0 : Nat) = 0 then
    .result (((n % 2^64) <<< 32) % 2^64 ||| 4) else .trap

theorem mul_run (fuel a b : Nat) (l : Locals) :
    frames m (fuel+11) [] (arithmeticOps .mul 1) [b,a] l = raw (a*b) := by rfl

theorem add_run (fuel a b : Nat) (l : Locals) :
    frames m (fuel+12) [] (arithmeticOps .add 2 ++ [(34,3)]) [b,a] l = raw (a+b) := by rfl

theorem add_store (fuel x y : Nat) (l : Locals) (tail : Ops) :
    frames m (fuel+11) [] (arithmeticOps .add 2 ++ ((33,3)::tail)) [y,x] l =
      let z := (x+y) % 2^64
      if (if z > 4294967295 then 1 else 0 : Nat) = 0 then
        frames m fuel [] tail [] (update (update l 2 z) 3 (((z <<< 32) % 2^64) ||| 4))
      else .trap := by rfl

theorem load (fuel f : Nat) (xs : Ops) (l : Locals) :
    frames m (fuel+6) [] ([(32,0),(66,32),(136,0),(66,f),(66,32),(136,0)] ++ xs) [] l =
      frames m fuel [] xs [f >>> 32,l 0 >>> 32] l := by rfl

theorem shift (fuel a b : Nat) (xs : Ops) (l : Locals) :
    frames m (fuel+2) [] ([(66,32),(136,0)] ++ xs) [b,a] l =
      frames m fuel [] xs [b >>> 32,a] l := by rfl

theorem scale_run (fuel : Nat) (b f : U) :
    frames m (fuel+17) [] (scale f.val) [] (fun i => [pack b.val][i]?.getD 0) =
      checked (b.val*f.val) := by
  have bound := Nat.mul_lt_mul_of_lt_of_lt b.isLt f.isLt
  rw [scale,load _ (fuel+11),mul_run]
  change raw ((pack b.val >>> 32)*(pack f.val >>> 32)) = _
  rw [WasmExpr.unpack,WasmExpr.unpack]
  exact narrow _ bound

theorem finish_run (fuel : Nat) (a b : Nat) (l : Locals) (bound : a+b < 2^64) :
    frames m (fuel+14) [] finish [pack b,a] l = checked (a+b) := by
  rw [finish,List.append_assoc,shift _ (fuel+12),add_run,WasmExpr.unpack]
  exact narrow _ bound

def args (a b : U) : Locals := fun i => [pack a.val,pack b.val][i]?.getD 0

theorem call_step (name : Bytes) (fuel : Nat) (a b f : U) :
    frames (image name f.val) (fuel+5) [] caller [] (args a b) =
    (frames (image name f.val) fuel [] (scale f.val) []
    (fun i => [pack b.val][i]?.getD 0)).continueWith (fun w =>
      frames (image name f.val) fuel [] finish [w,pack a.val >>> 32] (args a b)) := by rfl

theorem call_run (name : Bytes) (fuel : Nat) (a b f : U) :
    frames (image name f.val) (fuel+22) [] caller [] (args a b) = sum a.val b.val f.val := by
  rw [call_step name (fuel+17),scale_run _ fuel b f,checked,WasmExpr.unpack,sum]
  split
  · rw [Trace.continueWith]
    exact finish_run _ (fuel+3) a.val (b.val*f.val) (args a b) (by omega)
  · rfl

theorem start (name : Bytes) (fuel : Nat) (a b f : U) :
    enterExport (image name f.val) name [pack a.val,pack b.val] fuel =
      frames (image name f.val) fuel [] (u32Guard 0 ++ (u32Guard 1 ++ caller)) [] (args a b) := by
  have lookup : ([(name,1)] : List Export).lookup name = some 1 := by simp
  unfold enterExport image
  rw [lookup]
  rfl

theorem execution (name : Bytes) (fuel : Nat) (a b f : U) :
    enterExport (image name f.val) name [pack a.val,pack b.val] (fuel+32) =
      sum a.val b.val f.val := by
  have tag (x : U) : pack x.val % 2^32 = 4 := by unfold pack; omega
  rw [start name _ a b f,guard_run _ (fuel+27) 0 (args a b) (tag a),
      guard_run _ (fuel+22) 1 (args a b) (tag b),call_run name fuel a b f]
end WasmScale
