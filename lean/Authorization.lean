namespace Auth

def current (s : Frame) : Invocation := ⟨s.self,s.entry,s.scope⟩

def useChild (s : Frame) (principal : Address) (call : Invocation) :
    Option (List (Address × List Invocation × List (List Invocation))) := do
  if s.active.isEmpty then return ← none
  let path := s.ancestors ++ [call]
  for ((who,base,paths),i) in s.active.zipIdx do
    if principal == who && base.length < path.length then
      -- A scoped root replaces only the root's argument vector.
      let root ← base.getLast?
      let actual ← path[base.length-1]?
      let rel := path.drop base.length
      if base.dropLast == path.take (base.length-1) && root.target == actual.target &&
          root.method == actual.method && paths.contains rel then
        return s.active.set i (who,base,paths.erase rel)
  none

def check (s : Frame) (who : Address) (isScoped : Bool) (args : List Val) : Option World := do
  let call := Invocation.mk s.self s.entry args
  let mut w := s.toWorld
  if let some p := s.permit then
    guard (p s.self s.entry who isScoped args)
  else if s.allowed.contains who || s.ancestors.getLast?.any (·.target == who) then
    pure ()
  else if let some child := useChild s who call then
    w := {w with active := child}
  else
    let some grant := s.credentials.find? (fun g =>
      g.principal == who && g.root == call && g.expires ≥ s.sequence &&
      g.expires ≤ s.maxLive && !s.used.contains (who,g.nonce)) | none
    w := { w with
      used := (who,grant.nonce) :: w.used
      active := (who,s.ancestors ++ [call],grant.children) :: w.active }
  return {w with history := w.history ++ [.auth s.self s.entry who isScoped args]}

def paths : Nat → Val → Option (List (List Invocation))
  | 0, _ => none
  | fuel+1, value => do
    let [.text "Symbol" "Contract", data] ← value.elements | none
    let fields ← data.fields
    let ctx ← (← List.lookup "context" fields).fields
    let .text "Address" target ← List.lookup "contract" ctx | none
    let .text "Symbol" method ← List.lookup "fn_name" ctx | none
    let args ← (← List.lookup "args" ctx).elements
    let children ← (← List.lookup "sub_invocations" fields).elements
    let rest := (← children.mapM (paths fuel)).flatten
    let node := Invocation.mk target method args
    return [node] :: rest.map (node :: ·)

def enter (parent : Frame) (target : Address) (method : String) (args : List Val) : Frame :=
  let ancestors := if parent.entry.isEmpty then [] else parent.ancestors ++ [current parent]
  let active := if parent.entry.isEmpty then [] else parent.active
  let rights := if parent.pending.isEmpty then active else
    (parent.self, ancestors ++ [⟨target,method,args⟩], parent.pending) :: active
  {parent with
    self := target, entry := method, scope := args, ancestors := ancestors, active := rights
    linked := true, pending := [], trace := [], auth := [], events := []
    liveUntil := fun loc => (parent.lifetimes target loc).orElse fun _ =>
      if loc.durability == 2 then some (parent.sequence + parent.minPersistent - 1) else none}

end Auth
