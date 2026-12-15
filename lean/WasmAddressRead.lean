import WasmOwner

namespace WasmAddressRead
open WasmDecode WasmExecution WasmByteRequests
open WasmAuthRequests (authFn)
open WasmOwner (upgradeFn keyOps withKey)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def imports := [vectorFn,pushFn,putFn,hasFn,getFn,authFn,lengthFn,upgradeFn]
def fetch (i j : Nat) : Ops := [(32,i),(66,2),(16,4),(34,j),(66,255),(131,0),(66,77),
  (82,0),(4,64),(0,0),(11,0),(32,j)]
def fallback : Option Nat → Instruction
  | none => (0,0)
  | some i => (32,i)
def lookup (key i j : Nat) (missing : Option Nat) : Ops :=
  keyOps key ++ [(34,i),(66,2),(16,3),(167,0),(4,126)] ++ fetch i j ++
    [(5,0),fallback missing,(11,0)]

-- The key and fetched value occupy scratch locals i and j. Preserve the
-- incoming stack, including any pending destination of a later write.
def direct (k : Nat) (no : Trace) (yes : Nat → Trace) : Trace :=
  .request hasFn [k,2] fun found =>
    if found % 2^32 = 0 then no else
      .request getFn [k,2] fun a => if a &&& 255 = 77 then yes a else .trap

def read (key : Nat) (no : Trace) (yes : Nat → Trace) := withKey key fun k => direct k no yes

theorem fetch_run (fuel i j : Nat) (l : Locals) (s : List Nat) (tail : Ops) :
    run imports (fuel+10) (fetch i j ++ tail) s l =
      .request getFn [l i,2] fun a => if a &&& 255 = 77 then
        run imports fuel tail (a::s) (update l j a) else .trap := by
  refine Eq.trans (b := Trace.request getFn [l i,2] fun a =>
    if (if a &&& 255 = 77 then 0 else 1 : Nat) = 0 then
      run imports fuel tail (update l j a j::s) (update l j a) else .trap) ?_ ?_
  · rfl
  apply congrArg (Trace.request getFn [l i,2])
  funext a
  by_cases ok : a &&& 255 = 77 <;> simp [ok,update]

theorem lookup_run (fuel key i j : Nat) (missing : Option Nat) (l : Locals)
    (s : List Nat) (tail : Ops) (no : Trace) (yes : Nat → Trace)
    (absent : ∀ k, run imports (fuel+10) (fallback missing::tail) s (update l i k) = no)
    (present : ∀ k a, run imports fuel tail (a::s) (update (update l i k) j a) = yes a) :
    run imports (fuel+18) (lookup key i j missing ++ tail) s l = read key no yes := by
  refine Eq.trans (b := withKey key fun k =>
    .request hasFn [k,2] fun found => if found % 2^32 = 0 then
      run imports (fuel+10) (fallback missing::tail) s (update l i k)
    else run imports (fuel+10) (fetch i j ++ tail) s (update l i k)) ?_ ?_
  · cases missing <;> rfl
  have same (k : Nat) : update l i k i = k := by simp [update]
  simp only [absent,fetch_run,present,read,direct,same]
end WasmAddressRead
