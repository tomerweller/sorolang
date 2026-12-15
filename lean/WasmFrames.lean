import WasmExecution

namespace WasmExecution
open WasmDecode

-- Only a successful return restores the caller. Requests must not be
-- reordered across that boundary, even if a later instruction traps.
def Trace.continueWith (k : Nat → Trace) : Trace → Trace
  | .result w => k w
  | .trap => .trap
  | .invalid => .invalid
  | .exhausted => .exhausted
  | .request h args resume => .request h args fun w => continueWith k (resume w)

-- A label's branch destination is the loop header or the block end.
-- Restrict labels to zero input/output and require an empty branch stack.
structure Label where
  again : Bool
  body : Ops
  tail : Ops

def splitLabel : Nat → Ops → Ops → Option (Ops × Ops)
  | _, _, [] => none
  | 0, acc, (11,_)::tail => some (acc.reverse,tail)
  | n+1, acc, (11,i)::tail => splitLabel n ((11,i)::acc) tail
  | n, acc, op::tail => splitLabel (if [2,3,4].contains op.1 then n+1 else n) (op::acc) tail

abbrev Frames := List Label → Processor

def jump (resume : Frames) (labels : List Label) (i : Nat) (l : Locals) : Trace :=
  match labels.drop i with
  | [] => .invalid
  | dst::rest =>
    if dst.again then resume (dst::rest) dst.body [] l else resume rest dst.tail [] l

def callBody (resume : Frames) (m : Module) (j : Nat) (s : List Nat)
    (k : List Nat → Nat → Trace) : Trace := Id.run do
  let some arity := m.arities[j]? | return .invalid
  let some (_,body) := m.bodies[j]? | return .invalid
  if s.length < arity then return .invalid
  let (11,0)::rev := body.reverse | return .invalid
  let args := (s.take arity).reverse
  return (resume [] rev.reverse [] (fun i => args[i]?.getD 0)).continueWith (k (s.drop arity))

def control (m : Module) (resume : Frames) (labels : List Label) : Processor
  | [], [], l =>
    match labels with
    | [] => .invalid
    | dst::rest => resume rest dst.tail [] l
  | (2,64)::xs, [], l =>
    match splitLabel 0 [] xs with
    | none => .invalid
    | some (body,tail) => resume (⟨false,body,tail⟩::labels) body [] l
  | (3,64)::xs, [], l =>
    match splitLabel 0 [] xs with
    | none => .invalid
    | some (body,tail) => resume (⟨true,body,tail⟩::labels) body [] l
  | (12,i)::_, [], l => jump resume labels i l
  | (13,i)::xs, [cond], l =>
    if cond = 0 then resume labels xs [] l else jump resume labels i l
  | (16,i)::xs, s, l =>
    if i < m.imports.length then transition m.imports (resume labels) ((16,i)::xs) s l
    else callBody resume m (i-m.imports.length) s fun rest w => resume labels xs (w::rest) l
  | xs, s, l => transition m.imports (resume labels) xs s l

def frames (m : Module) : Nat → Frames :=
  Nat.rec (motive := fun _ => Frames) (fun _ _ _ _ => .exhausted) (fun _ => control m)

def enterExport (m : Module) (name : Bytes) (args : List Nat) (fuel : Nat) : Trace := Id.run do
  let some i := m.exports.lookup name | return .invalid
  if i < m.imports.length then return .invalid
  let j := i - m.imports.length
  if m.arities[j]? != some args.length then return .invalid
  let some (_,body) := m.bodies[j]? | return .invalid
  let (11,0)::rev := body.reverse | return .invalid
  return frames m fuel [] rev.reverse [] (fun k => args[k]?.getD 0)

end WasmExecution
