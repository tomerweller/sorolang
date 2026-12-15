import WasmExecution
import WasmExpr

namespace WasmStorage
open WasmExecution WasmDecode WasmExpr
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def hasKey : Import := ([108],[48],2)
def fetch : Import := ([108],[49],2)
def put : Import := ([108],[95],3)
def extend : Import := ([108],[56],2)

-- Instruction-level lemma for a read/default, checked addition, write
-- and lifetime extension. The processor itself knows none of these idioms.
def imports : List Import := [hasKey,fetch,put,extend]

def tailOps (key threshold target : Nat) : WasmExecution.Ops :=
   [(32,2),(66,32),(134,0),(66,4),(132,0),(33,3),(66,key),(32,3),(66,2),
    (16,2),(26,0),(66,pack threshold),(66,pack target),(16,3),(26,0),(32,3)]

def addOps (k t r : Nat) : WasmExecution.Ops :=
   [(66,32),(136,0),(66,4294967300),(66,32),
    (136,0),(124,0),(34,2),(66,4294967295),(86,0),(4,64),(0,0),(11,0)] ++ tailOps k t r

def readOps (key : Nat) : WasmExecution.Ops := [
    (66,key),(34,0),(66,2),(16,0),(167,0),(4,126),
    (32,0),(66,2),(16,1),(34,1),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0),
    (32,1),(5,0),(66,4),(11,0)]

def updateModule (name : WasmDecode.Bytes) (key threshold target : Nat) : WasmDecode.Module :=
  ⟨imports,[0],[(name,4)],[(4,readOps key ++ addOps key threshold target ++ [(11,0)])]⟩

def commit (k t r w : Nat) : Trace :=
  .request put [k,w,2] fun _ => .request extend [pack t,pack r] fun _ => .result w

def arithmetic (k t r w : Nat) : Trace :=
  let x := ((w >>> 32) + 1) % 2^64
  if (if x > 4294967295 then 1 else 0 : Nat) = 0 then
    commit k t r ((x <<< 32) % 2^64 ||| 4)
  else .trap

def afterGet (k t r w : Nat) : Trace :=
  if (if w % 2^32 = 4 then 0 else 1 : Nat) = 0 then arithmetic k t r w else .trap

def requests (k t r : Nat) : Trace :=
  .request hasKey [k,2] fun b =>
    if b % 2^32 = 0 then arithmetic k t r 4
    else .request fetch [k,2] (afterGet k t r)

theorem checked_add (k t r n : Nat) (h : n < 2^32) :
    afterGet k t r (pack n) =
      if n+1 < 2^32 then commit k t r (pack (n+1)) else .trap := by
  have tag : pack n % 2^32 = 4 := by unfold pack; omega
  simp only [afterGet,tag,↓reduceIte,arithmetic,unpack,
    Nat.mod_eq_of_lt (show n+1 < 2^64 by omega)]
  by_cases ok : n+1 < 2^32
  · have small : ¬ n+1 > 4294967295 := by omega
    simp only [ok,small,↓reduceIte,retag _ (by omega : n+1 ≤ 4294967295)]
  · have large : n+1 > 4294967295 := by omega
    simp [ok,large]

theorem finishes (k t r : Nat) : Terminates (fun _ _ _ => True) (requests k t r) := by
  unfold requests
  apply Terminates.request
  intro b _
  split
  · change Terminates _ (commit k t r (pack 1))
    exact .request fun _ _ => .request fun _ _ => .result
  · apply Terminates.request
    intro w _
    by_cases tag : w % 2^32 = 4
    · by_cases big : ((w >>> 32) + 1) % 2^64 > 4294967295
      · simp [afterGet,arithmetic,tag,big]
        exact .trap
      · simp [afterGet,arithmetic,tag,big]
        exact .request fun _ _ => .request fun _ _ => .result
    · simp [afterGet,tag]
      exact .trap

theorem tail_run (k t r fuel : Nat) (l : Locals) :
    run imports (fuel+17) (tailOps k t r) [] l =
      commit k t r (((l 2) <<< 32) % 2^64 ||| 4) := by rfl

theorem add_run (k t r fuel w : Nat) (l : Locals) :
    run imports (fuel+27) (addOps k t r) [w] l = arithmetic k t r w := by
  let x := ((w >>> 32) + 1) % 2^64
  refine Eq.trans (b := if (if x > 4294967295 then 1 else 0 : Nat) = 0 then
    run imports (fuel+17) (tailOps k t r) [] (update l 2 x) else .trap) ?_ ?_
  · rfl
  rw [tail_run]
  rfl

def yesOps : WasmExecution.Ops :=
  [(32,0),(66,2),(16,1),(34,1),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0),(32,1)]

theorem get_run (k fuel : Nat) (tail : WasmExecution.Ops) (l : Locals) :
    run imports (fuel+10) (yesOps ++ tail) [] (update l 0 k) =
    Trace.request fetch [k,2] (fun w =>
      if (if w % 2^32 = 4 then 0 else 1 : Nat) = 0 then
        run imports (fuel+1) tail [w] (update (update l 0 k) 1 w)
      else .trap) := by rfl

theorem has_run (k fuel : Nat) (tail : WasmExecution.Ops) (l : Locals) :
    run imports (fuel+7) (readOps k ++ tail) [] l =
    Trace.request hasKey [k,2] (fun b =>
    if b % 2^32 = 0 then run imports fuel tail [4] (update l 0 k)
    else run imports (fuel+1) (yesOps ++ tail) [] (update l 0 k)) := by rfl

theorem read_run (k t r : Nat) (l : Locals) :
    run imports 49 (readOps k ++ addOps k t r) [] l = requests k t r := by
  rw [has_run k 42]
  simp only [get_run k 33,add_run k t r 15,add_run k t r 7]
  rfl

theorem instructions (name : WasmDecode.Bytes) (k t r : Nat) :
    invoke (updateModule name k t r) name [] = requests k t r := by
  have lookup : ([(name,4)] : List WasmDecode.Export).lookup name = some 4 := by simp
  unfold WasmExecution.invoke updateModule
  rw [lookup]
  exact read_run k t r (fun _ => 0)

-- The host supplies typed storage and transactional effects. A successful
-- has followed by get on the same cell observes one stable logical read.
structure Host (m : Type → Type) where
  read : Nat → m (Option U)
  write : Nat → Nat → m Unit
  renew : Nat → Nat → m Unit
  overflow : m Nat
  invalid : m Nat

variable {m : Type → Type} [Monad m]

def respond (h : Host m) (fn : Import) (args : List Nat)
    (resume : Nat → Option (Nat × U) → m Nat) (cache : Option (Nat × U)) : m Nat :=
      match fn,args with
      | ([108],[48],2),[key,2] => do
        match ← h.read key with
        | none => resume 0 none
        | some x => resume 1 (some (key,x))
      | ([108],[49],2),[key,2] =>
        match cache with
        | some (k,x) => if k = key then resume (pack x.val) none else h.invalid
        | none => h.invalid
      | ([108],[95],3),[key,w,2] => do
        if w % 2^32 = 4 then
          h.write key (w / 2^32)
          resume 2 none
        else h.invalid
      | ([108],[56],2),[a,b] => do
        if a % 2^32 = 4 ∧ b % 2^32 = 4 then
          h.renew (a / 2^32) (b / 2^32)
          resume 2 none
        else h.invalid
      | _,_ => h.invalid

def handle (h : Host m) : Trace → Option (Nat × U) → m Nat
  | .result w, _ => pure w
  | .trap, _ => h.overflow
  | .invalid, _ | .exhausted, _ => h.invalid
  | .request fn args k, cache => respond h fn args (fun w => handle h (k w)) cache

def checkedUpdate (h : Host m) (k t r n : Nat) : m Nat := do
  if n+1 < 2^32 then
    h.write k (n+1)
    h.renew t r
    pure (pack (n+1))
  else h.overflow

def updateAction (h : Host m) (k t r : Nat) : m Nat := do
  let old ← h.read k
  checkedUpdate h k t r (old.getD 0).val

theorem commit_run (h : Host m) (k t r n : Nat) :
    handle h (commit k t r (pack n)) none =
      (do h.write k n; h.renew t r; pure (pack n)) := by
  have tag (x : Nat) : pack x % 2^32 = 4 := by unfold pack; omega
  have payload (x : Nat) : pack x / 2^32 = x := by unfold pack; omega
  simp only [commit,handle,respond,put,extend,tag,payload,true_and,↓reduceIte]

theorem update_run (h : Host m) (k t r : Nat) :
    handle h (requests k t r) none = updateAction h k t r := by
  unfold requests
  rw [handle]
  unfold hasKey
  rw [respond]
  unfold updateAction
  apply congrArg (fun f => h.read k >>= f)
  funext x
  cases x with
  | none => exact commit_run h k t r 1
  | some v =>
    simp only [ite_eq_right (by decide : ¬ (1 : Nat) % 2^32 = 0),handle,respond,fetch,
      ↓reduceIte,checked_add _ _ _ _ v.isLt,Option.getD,checkedUpdate]
    split
    · exact commit_run _ _ _ _ _
    · rfl

theorem preservation (h : Host m) {bytes : WasmDecode.Bytes}
    (decoded : parse bytes = some (updateModule name k t r)) :
    Terminates (fun _ _ _ => True) (WasmExecution.execute bytes name []) ∧
    handle h (WasmExecution.execute bytes name []) none = updateAction h k t r := by
  rw [execute_decoded decoded,instructions]
  exact ⟨finishes _ _ _,update_run _ _ _ _⟩

end WasmStorage
