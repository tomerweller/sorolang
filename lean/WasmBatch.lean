import WasmByteRequests

namespace WasmBatch
open WasmExecution WasmDecode
open WasmByteRequests (vectorFn pushFn putFn)
open WasmExpr (pack)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def extendFn : Import := ([108],[55],4)
def lifetimeFn : Import := ([108],[56],2)
def imports := [vectorFn,pushFn,putFn,extendFn,lifetimeFn]

-- Straight-line effects. The code relation accounts for every instruction,
-- including vector-key construction, drops and the final unit word.
inductive Effect where
  | write (key word durability : Nat)
  | extend (key durability threshold target : Nat)
  | lifetime (threshold target : Nat)

def vector (k : Nat) : Ops := [(16,0),(66,k),(16,1)]
def ops : Effect → Ops
  | .write k w d => vector k ++ [(66,w),(66,d),(16,2),(26,0)]
  | .extend k d t r => vector k ++ [(66,d),(66,pack t),(66,pack r),(16,3),(26,0)]
  | .lifetime t r => [(66,pack t),(66,pack r),(16,4),(26,0)]

def makeKey (k : Nat) (next : Nat → Trace) : Trace :=
  .request vectorFn [] fun empty => .request pushFn [empty,k] next

def send (next : Trace) : Effect → Trace
  | .write k w d => makeKey k fun v => .request putFn [v,w,d] fun _ => next
  | .extend k d t r => makeKey k fun v => .request extendFn [v,d,pack t,pack r] fun _ => next
  | .lifetime t r => .request lifetimeFn [pack t,pack r] fun _ => next

def code (xs : List Effect) := xs.flatMap ops ++ [(66,2)]
def body (xs : List Effect) : Body := (0,code xs ++ [(11,0)])
def trace : List Effect → Trace
  | [] => .result 2
  | x::xs => send (trace xs) x

theorem one (fuel : Nat) (x : Effect) (tail : Ops) (l : Locals) :
    run imports (fuel+(ops x).length) (ops x ++ tail) [] l =
      send (run imports fuel tail [] l) x := by cases x <;> rfl

theorem sequence (xs : List Effect) (l : Locals) :
    run imports (code xs).length.succ (code xs) [] l = trace xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have step : code (x::xs) = ops x ++ code xs := by simp [code]
    rw [step,List.length_append,show ((ops x).length + (code xs).length).succ =
      (code xs).length.succ + (ops x).length by omega,one,ih,trace]

theorem terminates (xs : List Effect) : Terminates (fun _ _ _ => True) (trace xs) := by
  induction xs with
  | nil => exact .result
  | cons x xs ih =>
    cases x <;> rw [trace] <;> unfold send
    all_goals repeat' first | exact ih | apply Terminates.request; intro w _

structure Resolves (m : Module) (name : Bytes) (j : Nat) (xs : List Effect) : Prop where
  linkage : m.imports = imports
  entry : m.exports.lookup name = some (imports.length+j)
  arity : m.arities[j]? = some 0
  implementation : m.bodies[j]? = some (body xs)

theorem execution (r : Resolves m name j xs) : invoke m name [] = trace xs := by
  unfold invoke
  rw [r.entry,r.linkage]
  simp [r.arity,r.implementation,body,Nat.not_lt.mpr (Nat.le_add_right imports.length j)]
  apply sequence

variable {m : Type → Type} [Monad m] [LawfulMonad m]
def keyLaw (h : Runtime m Unit) (empty : Nat) (vec : Nat → Nat) (k : Nat) : Prop :=
  h.call vectorFn [] () = pure (empty,()) ∧ h.call pushFn [empty,k] () = pure (vec k,())

def Laws (h : Runtime m Unit) (empty : Nat) (vec : Nat → Nat) (act : Effect → m Unit) :
    Effect → Prop
  | .write k w d => keyLaw h empty vec k ∧
    h.call putFn [vec k,w,d] () = (do act (.write k w d); pure (2,()))
  | .extend k d t r => keyLaw h empty vec k ∧
    h.call extendFn [vec k,d,pack t,pack r] () = (do act (.extend k d t r); pure (2,()))
  | .lifetime t r => h.call lifetimeFn [pack t,pack r] () =
    (do act (.lifetime t r); pure (2,()))

variable {h : Runtime m Unit} {act : Effect → m Unit}
theorem single (x : Effect) (c : Laws h empty vec act x) (next : Trace) :
    play h (send next x) () = (do act x; play h next ()) := by
  cases x <;> simp only [Laws,keyLaw] at c
  · simp only [send,makeKey,play,c.1.1,c.1.2,c.2,bind_assoc,pure_bind]
  · simp only [send,makeKey,play,c.1.1,c.1.2,c.2,bind_assoc,pure_bind]
  · simp only [send,play,c,bind_assoc,pure_bind]

theorem agreement (r : Resolves image name j xs) (c : ∀ x ∈ xs, Laws h empty vec act x) :
    play h (invoke image name []) () = (do xs.forM act; pure 2) := by
  rw [execution r]
  clear r
  induction xs with
  | nil => simp [trace,play]
  | cons x xs ih =>
    rw [trace,single x (c x (by simp)),ih (fun y hy => c y (by simp [hy]))]
    simp [List.forM]
end WasmBatch
