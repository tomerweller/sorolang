structure Network where
  contracts : Address → Option Contract := fun _ => none
  code : Bytes → Option Contract := fun _ => none

namespace Network
def register (net : Network) (a : Address) (c : Contract) : Network :=
  {net with contracts := fun k => if a == k then some c else net.contracts k}

def upload (net : Network) (hash : Bytes) (c : Contract) : Network :=
  {net with code := fun h => if h == hash then some c else net.code h}

-- Recursion is explicitly bounded, and exhaustion is not a contract error.
def route (net : Network) : Nat → Router
  | 0 => fun _ _ _ _ => .unmodeled
  | depth+1 => fun parent target method args => Id.run do
    if parent.ancestors.any (·.target == target) ||
        (!parent.entry.isEmpty && parent.self == target) then return .invocation
    if method.startsWith "__" && !(method == "__constructor" && parent.creating) then
      return .invocation
    let child := Auth.enter parent target method args
    let result ← match child.assets target with
      | some a => pure (Token.run a child)
      | none => do
        let model := match child.installed target with
          | some hash => net.code hash
          | none => net.contracts target
        let some run := model | return .unmodeled
        pure (run (route net depth) {child with creating := false})
    let finish := fun (w : World) =>
      { w with active := w.active.filter fun g => g.2.1.length < child.ancestors.length + 1 }
    return match result with
      | .ok x w => .ok x (finish w)
      | .unreadable w => .unreadable (finish w)
      | other => other

def invoke (net : Network) (s : Frame) (target : Address) (name : String) (args : List Val)
    (depth : Nat := 32) : Reply Val :=
  route net depth {s with ancestors := [], entry := "", active := [], pending := [], creating := false} target name args

def predicted (s : Frame) (salt : Bytes) : Option Address := do
  let address ← Wire.address s.self
  guard (s.network.length == 32 && salt.length == 32)
  -- ENVELOPE_TYPE_CONTRACT_ID, network ID, CONTRACT_ID_PREIMAGE_FROM_ADDRESS
  return Wire.strkey 16 (Hash.sha256 (Wire.word 8 ++ s.network ++ Wire.word 0 ++ address ++ salt))

def install (w : World) (a : Address) (hash : Bytes) : World :=
  {w with installed := fun k => if k == a then some hash else w.installed k}

def deploy (s : HostState) (hash salt : Bytes) (args : List Val) : Reply Address := Id.run do
  let some target := predicted s.toFrame salt | return .unmodeled
  if !s.uploaded.contains hash || (s.installed target).isSome || (s.assets target).isSome then
    return .abort
  let initial := install s.toWorld target hash
  let frame := {s.toFrame with toWorld := initial, creating := true}
  match s.route frame target "__constructor" args with
  | .ok .unit w => return .ok target w
  | .unmodeled => return .unmodeled
  | _ => return .abort
end Network

def Reply.convert (r : Reply Val) (decode : Val → Option α) : Reply α :=
  match r with
  | .ok raw w => match decode raw with
    | some x => .ok x w
    | none => .unreadable w
  | .rejection n => .rejection n
  | .invocation => .invocation
  | .unreadable w => .unreadable w
  | .abort => .abort
  | .unmodeled => .unmodeled

def HostState.invoke (s : HostState) (target : Address) (method : String) (args : List Val) :=
  if !s.linked && (s.assets target).isSome then
    Network.route {} 1 s.toFrame target method args
  else s.route s.toFrame target method args

-- A fact is a named assumption on exact arguments, never a wildcard verifier.
def HostState.fact (s : HostState) (op : String) (args : List Val) : Reply Val :=
  match s.facts.find? (fun f => f.operation == op && f.arguments == args) with
  | some f => .ok f.result s.toWorld
  | none => .unmodeled

def HostState.signature (s : HostState) (op : String) (args : List Val) : Reply Unit :=
  match s.fact op args with
  | .ok (.boolean true) w => .ok () w
  | .ok (.boolean false) _ => .abort
  | _ => .unmodeled

theorem HostState.signature_requires_fact (s : HostState) (op : String) (args : List Val)
    (w : World) (h : s.signature op args = .ok () w) :
    s.fact op args = .ok (.boolean true) w := by
  unfold signature at h
  split at h <;> simp_all
