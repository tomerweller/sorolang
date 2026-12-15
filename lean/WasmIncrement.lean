import WasmExecution
import WasmExpr

namespace WasmStorage
open WasmDecode

def hasKey : Import := ([108],[48],2)
def fetch : Import := ([108],[49],2)
def put : Import := ([108],[95],3)

def yesOps : WasmExecution.Ops :=
  [(32,0),(66,2),(16,1),(34,1),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0),(32,1)]

def readOps (key : Nat) : WasmExecution.Ops :=
  [(66,key),(34,0),(66,2),(16,0),(167,0),(4,126)] ++ yesOps ++ [(5,0),(66,4),(11,0)]
end WasmStorage

namespace WasmIncrement
open WasmExecution WasmDecode WasmStorage
open WasmExpr (pack U)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

-- A read with a zero default and a checked increment before an arbitrary
-- effectful continuation. It can keep the tagged sum on the stack or
-- spill it to slot 3 before proceeding.
def reads (rest : List Import) := hasKey::fetch::rest
def links (rest : List Import) := reads (put::rest)
def compute : Ops := [(66,32),(136,0),(66,4294967300),(66,32),(136,0),(124,0),
  (34,2),(66,4294967295),(86,0),(4,64),(0,0),(11,0),
  (32,2),(66,32),(134,0),(66,4),(132,0)]
def bump := compute ++ [(33,3)]
def write (k : Nat) : Ops := [(66,k),(32,3),(66,2),(16,2),(26,0)]
def inc (next : Nat → Trace) (w : Nat) : Trace :=
  let x := ((w >>> 32) + 1) % 2^64
  if (if x > 4294967295 then 1 else 0 : Nat) = 0 then next ((x <<< 32) % 2^64 ||| 4)
  else .trap

def requests (k : Nat) (next : Nat → Trace) : Trace :=
  .request hasKey [k,2] fun b =>
    if b % 2^32 = 0 then inc next 4 else
      .request fetch [k,2] fun w =>
        if (if w % 2^32 = 4 then 0 else 1 : Nat) = 0 then inc next w else .trap

theorem inc_pack (next : Nat → Trace) (x : U) :
    inc next (pack x.val) =
      if x.val+1 < 2^32 then next (pack (x.val+1)) else .trap := by
  simp only [inc,WasmExpr.unpack,Nat.mod_eq_of_lt (show x.val+1 < 2^64 by omega)]
  by_cases ok : x.val+1 < 2^32
  · simp only [ok,show ¬ x.val+1 > 4294967295 by omega,↓reduceIte,
      WasmExpr.retag _ (by omega : x.val+1 ≤ 4294967295)]
  · simp [ok,show x.val+1 > 4294967295 by omega]

variable {rest : List Import} {fuel : Nat} {tail : Ops} {next : Nat → Trace}

theorem write_run (fuel k : Nat) (l : Locals) :
    run (links rest) (fuel+5) (write k ++ tail) [] l =
      .request put [k,l 3,2] fun _ => run (links rest) fuel tail [] l := by rfl

theorem bump_run (w : Nat) (l : Locals)
    (h : ∀ (l : Locals) (v : Nat), run (reads rest) fuel tail [v] l = next v) :
    run (reads rest) (fuel+15) (compute ++ tail) [w] l = inc next w := by
  let x := ((w >>> 32) + 1) % 2^64
  refine Eq.trans (b := if (if x > 4294967295 then 1 else 0 : Nat) = 0 then
    run (reads rest) fuel tail [((x <<< 32) % 2^64 ||| 4)] (update l 2 x)
    else .trap) ?_ ?_
  · rfl
  rw [h]
  rfl

theorem fetch_run (fuel k : Nat) (l : Locals) (xs : Ops) :
    run (reads rest) (fuel+10) (yesOps ++ xs) [] (update l 0 k) =
    Trace.request fetch [k,2] (fun w =>
      if (if w % 2^32 = 4 then 0 else 1 : Nat) = 0 then
        run (reads rest) (fuel+1) xs [w] (update (update l 0 k) 1 w)
      else .trap) := by rfl

theorem present_run (fuel k : Nat) (l : Locals) (xs : Ops) :
    run (reads rest) (fuel+7) (readOps k ++ xs) [] l =
    Trace.request hasKey [k,2] (fun b =>
    if b % 2^32 = 0 then run (reads rest) fuel xs [4] (update l 0 k)
    else run (reads rest) (fuel+1) (yesOps ++ xs) [] (update l 0 k)) := by rfl

theorem run_stack (k : Nat) (l : Locals)
    (h : ∀ (extra : Nat) (l : Locals) (w : Nat),
      run (reads rest) (extra+fuel) tail [w] l = next w) :
    run (reads rest) (8+fuel+15+7) (readOps k ++ (compute ++ tail)) [] l = requests k next := by
  rw [present_run (8+fuel+15),show 8+fuel+15+1 = 0+fuel+14+10 by omega]
  simp only [fetch_run (0+fuel+14),bump_run _ _ (h 0),bump_run _ _ (h 8)]
  rfl

theorem run_all (k : Nat) (l : Locals)
    (h : ∀ (extra : Nat) (l : Locals), run (links rest) (extra+fuel) tail [] l = next (l 3)) :
    run (links rest) (8+fuel+16+7) (readOps k ++ (bump ++ tail)) [] l = requests k next := by
  refine run_stack (rest := put::rest) (fuel := fuel+1) (tail := (33,3)::tail) k l ?_
  intro extra ls w
  exact h extra (update ls 3 w)
end WasmIncrement
