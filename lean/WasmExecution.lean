import WasmDecode

namespace WasmExecution
open WasmDecode

-- A request suspends the machine with the remaining stack and locals.
-- A host failure stops there; only successful replies resume execution.
inductive Trace where
  | result (word : Nat)
  | trap
  | invalid
  | exhausted
  | request (name : Import) (args : List Nat) (resume : Nat → Trace)

abbrev Ops := List Instruction

-- Split a validated if at its own else/end, respecting nested labels.
def arms : Nat → Ops → Option Ops → Ops → Option (Ops × Ops × Ops)
  | _, _, _, [] => none
  | 0, acc, none, (5,_)::xs => arms 0 [] (some acc.reverse) xs
  | 0, _, some _, (5,_)::_ => none
  | 0, acc, first, (11,_)::xs =>
    some (first.getD acc.reverse, if first.isSome then acc.reverse else [], xs)
  | n+1, acc, first, (11,i)::xs => arms n ((11,i)::acc) first xs
  | n, acc, first, op::xs =>
    arms (if op.1 == 4 then n+1 else n) (op::acc) first xs

abbrev Processor := Ops → List Nat → Locals → Trace

def transition (imports : List Import) (resume : Processor) : Processor
  | [], [w], _ => .result w
  | [], _, _ => .invalid
  | (4,_)::xs, cond::s, l =>
    match arms 0 [] none xs with
    | none => .invalid
    | some (yes,no,tail) =>
      if cond = 0 then resume (no ++ tail) s l
      else resume (yes ++ tail) s l
  | (26,_)::xs, _::s, l => resume xs s l
  | (16,i)::xs, s, l =>
    match imports[i]? with
    | none => .invalid
    | some h =>
      if h.2.2 ≤ s.length then
        .request h (s.take h.2.2).reverse fun w => resume xs (w::s.drop h.2.2) l
      else .invalid
  | op::xs, s, l =>
    match next Outcome.ok op s l with
    | .ok stack locals => resume xs stack locals
    | .trap => .trap
    | .invalid => .invalid

def run (imports : List Import) : Nat → Processor :=
  Nat.rec (motive := fun _ => Processor) (fun _ _ _ => .exhausted)
    (fun _ => transition imports)

theorem run_succ (imports : List Import) (n : Nat) (ops : Ops) (s : List Nat) (l : Locals) :
    run imports (n+1) ops s l = transition imports (run imports n) ops s l := rfl

def invoke (m : Module) (name : Bytes) (args : List Nat) : Trace := Id.run do
  let some i := m.exports.lookup name | return .invalid
  if i < m.imports.length then return .invalid
  let j := i - m.imports.length
  if m.arities[j]? != some args.length then return .invalid
  let some (_,body) := m.bodies[j]? | return .invalid
  let (11,0)::rev := body.reverse | return .invalid
  return run m.imports body.length rev.reverse [] (fun k => args[k]?.getD 0)

-- Resolve a local export without normalizing its request tree during lookup.
theorem invoke_body (m : Module) (name : Bytes) (args : List Nat) (i n : Nat) (ops : Ops)
    (fuel : Nat) (entry : m.exports.lookup name = some i) (localFn : ¬i < m.imports.length)
    (arity : m.arities[i-m.imports.length]? = some args.length)
    (body : m.bodies[i-m.imports.length]? = some (n,ops ++ [(11,0)]))
    (size : ops.length + 1 = fuel) :
    invoke m name args = run m.imports fuel ops [] (fun j => args[j]?.getD 0) := by
  simp [invoke,entry,localFn,arity,body,size]

def execute (bytes name : Bytes) (args : List Nat) : Trace :=
  match parse bytes with
  | none => .invalid
  | some m => invoke m name args

theorem execute_decoded (h : parse bytes = some m) :
    execute bytes name args = invoke m name args := by rw [execute,h]

-- A host may maintain a private object table or a read cache in σ.
-- A failed monadic request never invokes the success continuation.
structure Runtime (m : Type → Type) (σ : Type) where
  call : Import → List Nat → σ → m (Nat × σ)
  trap : m Nat
  invalid : m Nat

def play {m : Type → Type} [Monad m] (h : Runtime m σ) : Trace → σ → m Nat
  | .result w, _ => pure w
  | .trap, _ => h.trap
  | .invalid, _ | .exhausted, _ => h.invalid
  | .request fn args k, s => do
    let (w,t) ← h.call fn args s
    play h (k w) t

-- Receipts outside the host relation need not represent valid ABI words.
inductive Terminates (reply : Import → List Nat → Nat → Prop) : Trace → Prop where
  | result : Terminates reply (.result w)
  | trap : Terminates reply .trap
  | request : (∀ w, reply h args w → Terminates reply (k w)) →
      Terminates reply (.request h args k)

end WasmExecution
