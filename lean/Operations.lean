inductive Failure where
  | contract (code : ContractError)
  | arithmetic | unauthorized | trap | host | decode | archived
  | child (code : Int)
  | invocation
  | unmodeled (operation : String)
  deriving Repr, DecidableEq

instance [BEq α] : BEq (Except Failure α) where
  beq
    | .ok x, .ok y => x == y
    | .error x, .error y => x == y
    | _, _ => false

abbrev SoroM (α : Type) := ExceptT Failure (StateM State) α

-- Keep attempted effects available to specs without committing failed writes.
def SoroM.attempted (action : SoroM α) (pre : State) : List Observation :=
  ((ExceptT.run action).run pre).2.trace.drop pre.trace.length

def SoroM.run (action : SoroM α) (pre : State) := Proof.outcome action pre

-- Reduction rules for proofs written against the rollback-aware interface.
theorem SoroM.run_bind (m : SoroM α) (f : α → SoroM β) (s : State) :
    (m >>= f).run s = match m.run s with
      | .ok (x, t) => (f x).run t
      | .error e => .error e := by
  unfold SoroM.run Proof.outcome
  rw [ExceptT.run_bind, StateT.run_bind]
  cases (ExceptT.run m).run s with
  | mk r t => cases r <;> rfl

theorem SoroM.run_modify (f : State → State) (s : State) :
    (modify f : SoroM Unit).run s = .ok ((), f s) := rfl

theorem SoroM.run_get (s : State) : (get : SoroM State).run s = .ok (s, s) := rfl

theorem SoroM.run_pure (x : α) (s : State) : (pure x : SoroM α).run s = .ok (x,s) := rfl

theorem SoroM.run_throw (e : Failure) (s : State) :
    (throw e : SoroM α).run s = .error e := rfl

def step (action : SoroM α) (pre : State) : Except Failure α × State :=
  match action.run pre with
  | .ok (value, post) => (.ok value, post)
  | .error reason => (.error reason, pre)

def recordObs (o : Observation) : SoroM Unit :=
  modify fun s => {s with trace := s.trace ++ [o], history := s.history ++ [o]}

def modifyLog (topics : List Val) (data : Val) : SoroM Unit := do
  recordObs (.event topics data)
  modify fun s => {s with events := s.events ++ [(topics,data)]}

def authorize (principal : Address) (isScoped : Bool) (args : List Val) : SoroM Unit := do
  let s ← get
  let some w := Auth.check s.toFrame principal isScoped args | throw .unauthorized
  let obs := Observation.auth s.self s.entry principal isScoped args
  modify fun t => {t with toWorld := w, trace := t.trace ++ [obs], auth := t.auth ++ [(principal,args)]}

theorem authorize_rule {s : State} {who : Address} {sc : Bool} {params : List Val}
    {p : Unit → State → Prop}
    (h : ∀ w, Auth.check s.toFrame who sc params = some w →
      p () {s with
        toWorld := w, auth := s.auth ++ [(who,params)]
        trace := s.trace ++ [.auth s.self s.entry who sc params]}) :
    Proof.Ensures s (authorize who sc params) p := by
  intro x t ok
  change SoroM.run _ s = .ok (x,t) at ok
  unfold authorize at ok
  cases check : Auth.check s.toFrame who sc params <;>
    simp only [SoroM.run_bind,SoroM.run_get,check,SoroM.run_modify,SoroM.run_throw] at ok
  · cases ok
  · cases ok; exact h _ check

def authorizeCalls (args : List Val) : SoroM Unit := do
  let some paths := args.mapM (Auth.paths 100) | throw .decode
  modify fun s => {s with pending := s.pending ++ paths.flatten}
  recordObs (.host "authorize_calls" args)

def delegateAuth (who : Address) : SoroM Unit := do
  let s ← get
  if s.entry != "__check_auth" || !s.signers.contains who then throw .unauthorized
  recordObs (.host "delegate_auth" [.text "Address" who])

def delegatedSigners : SoroM (List Address) := do
  let s ← get
  if s.entry != "__check_auth" then throw .unauthorized
  return s.signers

def upgradeCode (hash : Bytes) : SoroM Unit := do
  let s ← get
  if !s.uploaded.contains hash then throw .host
  modify fun t => {t with toWorld := Network.install t.toWorld t.self hash}
  recordObs (.host "upgrade" [.bytes "Bytes" hash])

def dispatch (name : String) (args : List Val) (run : State → Reply α) :
    SoroM (Reply α) := do
  recordObs (.host name args)
  let r := run (← get)
  if name.startsWith "call:" || name.startsWith "try:" || name == "@invoke" || name == "@host::deploy" then
    modify fun s => {s with pending := []}
  match r with
  | .unmodeled => throw (.unmodeled name)
  | .abort => throw .host
  | .ok _ w | .unreadable w => modify fun s => {s with toWorld := w}
  | _ => pure ()
  return r

def ordinary (r : Reply α) : SoroM α :=
  match r with
  | .unmodeled => throw (.unmodeled "ordinary")
  | .ok x _ => pure x
  | .rejection code => throw (.child code)
  | .invocation => throw .invocation
  | .unreadable _ => throw .decode
  | .abort => throw .host

-- Only ordinary calls have this rule: a recovered unreadable receipt can
-- commit a child world. Match the exact nested binds emitted by the compiler.
def observed (s : State) (name : String) (args : List Val) : State :=
  {s with trace := s.trace ++ [.host name args], history := s.history ++ [.host name args]}

theorem ordinary_rule {s : State} {name : String} {args : List Val}
    {call : State → Reply α} {next : α → SoroM β} {p : β → State → Prop}
    (m : Proof.Method α)
    (law : m.holds (observed s name args).toHostState (call (observed s name args)))
    (h : ∀ x w pending, m.post (observed s name args).toHostState x w →
      m.frame (observed s name args).toWorld w →
      Proof.Ensures {(observed s name args) with toWorld := w, pending := pending} (next x) p) :
    Proof.Ensures s (dispatch name args call >>= fun r => ordinary r >>= next) p := by
  intro y t ok
  change SoroM.run _ s = .ok (y,t) at ok
  unfold dispatch recordObs at ok
  simp only [SoroM.run_bind,SoroM.run_modify,SoroM.run_get] at ok
  unfold observed at law
  by_cases clear : (name.startsWith "call:" || name.startsWith "try:" ||
      name == "@invoke" || name == "@host::deploy") = true <;>
    cases reply : call (observed s name args) <;>
    unfold observed at reply <;> rw [reply] at law <;>
    simp only [clear,↓reduceIte,reply,ordinary,SoroM.run_bind,SoroM.run_modify,
      SoroM.run_throw,SoroM.run_pure] at ok
  all_goals first | cases ok | exact h _ _ _ law.1 law.2 y t ok

def recover (r : Reply α) : SoroM (Option α) :=
  match r with
  | .unmodeled => throw (.unmodeled "recover")
  | .ok x _ => pure (some x)
  | .rejection _ | .invocation => pure none
  | .unreadable _ => throw .decode
  | .abort => throw .host

def receipt (r : Reply Unit) : SoroM Receipt :=
  match r with
  | .unmodeled => throw (.unmodeled "receipt")
  | .ok .. => pure .c_Ok
  | .rejection _ => pure .c_ContractError
  | .invocation => pure .c_InvokeError
  | .unreadable _ => pure .c_DecodeError
  | .abort => throw .host

def checked (width : Nat) (signed : Bool) (n : Int) : SoroM Int := do
  if !(inRange width signed n) then throw .arithmetic
  return n

def quotient (x y : Int) (rem : Bool := false) : SoroM Int := do
  if y == 0 then throw .arithmetic
  return if rem then x % y else x.tdiv y

def chooseM (b : Bool) (yes no : SoroM α) : SoroM α :=
  if b then yes else no

def readM (value : Option α) (fallback : SoroM α) : SoroM α :=
  match value with
  | some x => pure x
  | none => fallback

-- A required record is a map handle. A branch may inspect just one field
-- of an older stored schema before replacing it. Keep the original snapshot
-- rather than reading storage again when the branch selects a field.
def projectRecord (snapshot : Sum α Val) (typed : α → β) (decode : Val → Option β) :
    SoroM β :=
  match snapshot with
  | .inl x => pure (typed x)
  | .inr raw => readM (decode raw) (throw .decode)

def expired (s : State) (loc : Location) : Bool :=
  (s.liveUntil (lifetime loc)).any (· < s.sequence)

def storageRead (loc : Location) (read : State → Option α) (presence : Bool)
    (decode : Option (Val → Option α)) :
    SoroM (Option α) := do
  let s ← get
  recordObs (.read loc)
  if expired s loc && loc.durability == 0 then return none
  if expired s loc || s.access (lifetime loc) == .archived || s.access loc == .archived then
    throw .archived
  if !presence && s.access loc == .malformed then throw .decode
  if s.linked then
    let some raw := s.cells s.self loc | return none
    let some parse := decode | throw (.unmodeled "linked storage decoder")
    let some x := parse raw | throw .decode
    return some x
  return read s

def storageWrite (loc : Location) (v : Option Val) : SoroM Unit := do
  let s ← get
  if s.access (lifetime loc) == .archived || s.access loc == .archived ||
      (expired s loc && loc.durability != 0) then
    throw .archived
  recordObs (.write loc v)
  let minTTL := if loc.durability == 0 then s.minTemporary else s.minPersistent
  let ttl := if v.isNone then none else if expired s loc || (s.liveUntil loc).isNone then
    some (s.sequence + minTTL - 1) else s.liveUntil loc
  modify fun t => {t with
    cells := fun a k => if a == t.self && k == loc then v else t.cells a k
    access := fun k => if k == loc then .ready else t.access k
    liveUntil := fun k => if k == loc && loc.durability != 2 then ttl else t.liveUntil k}

def renew (loc : Location) (threshold target : Int) : SoroM Unit := do
  let s ← get
  if threshold > target then throw .host
  if loc.durability == 0 && expired s loc then throw .host
  if s.access loc == .archived || (s.liveUntil loc).any (· < s.sequence) then throw .archived
  if target + s.sequence > s.maxLive && loc.durability == 0 then throw .host
  recordObs (.extend loc threshold target)
  let some last := s.liveUntil loc | throw .host
  let next := min s.maxLive (s.sequence + target)
  if last - s.sequence ≤ threshold && last < next then
    modify fun t => {t with liveUntil := fun k => if k == loc then some next else t.liveUntil k}

def renewInstance (threshold target : Int) : SoroM Unit := do
  renew ⟨2,"instance",[]⟩ threshold target
  renew ⟨2,"code",[]⟩ threshold target

def atIndex (xs : List α) (n : Int) : SoroM α := do
  if n < 0 then throw .host
  readM xs[n.toNat]? (throw .host)

def sliceM (xs : List α) (a b : Int) : SoroM (List α) := do
  if a < 0 || b < a || b > xs.length then throw .host
  return (xs.drop a.toNat).take (b-a).toNat

def setAt (xs : List α) (n : Int) (x : α) : SoroM (List α) := do
  if n < 0 || n ≥ xs.length then throw .host
  return xs.set n.toNat x

def setByte (xs : Bytes) (n x : Int) : SoroM Bytes := do
  if !(inRange 8 false x) then throw .host
  setAt xs n (UInt8.ofNat x.toNat)

def removeAt (xs : List α) (n : Int) : SoroM (List α) := do
  if n < 0 || n ≥ xs.length then throw .host
  return xs.eraseIdx n.toNat

def mapErase [BEq κ] (xs : List (κ × α)) (k : κ) : SoroM (List (κ × α)) := do
  if (xs.lookup k).isNone then throw .host
  return xs.filter (fun p => p.1 != k)

def fromBE (bs : Bytes) : SoroM Int := do
  if bs.length != 32 then throw .host
  return bs.foldl (fun n b => 256*n + Int.ofNat b.toNat) 0

def foldM (xs : List β) (init : α) (f : α → β → Int → SoroM α) : SoroM α :=
  xs.zipIdx.foldlM (fun a p => f a p.1 p.2) init

def repeatFrom (f : α → Int → SoroM α) : Nat → Nat → α → SoroM α
  | 0, _, a => pure a
  | n+1, i, a => do repeatFrom f n (i+1) (← f a i)

def repeatSteps (count : Int) (init : α) (f : α → Int → SoroM α) : SoroM α :=
  repeatFrom f count.toNat 0 init

def repeatWhile (limit : Int) (init : α) (keep : α → Int → SoroM Bool)
    (step : α → Int → SoroM α) : SoroM α :=
  let rec loop : Nat → Int → α → SoroM α
    | 0, _, a => pure a
    | n+1, i, a => do
      if ← keep a i then loop n (i+1) (← step a i) else pure a
  loop limit.toNat 0 init

def runLinked (s : State) (action : SoroM α) (encode : α → Val) : Reply Val :=
  match action.run s with
  | .ok (x,post) =>
    .ok (encode x) {post.toWorld with lifetimes := fun a =>
      if a == s.self then post.liveUntil else post.lifetimes a}
  | .error (.contract code) => .rejection (errorCode code)
  | .error (.unmodeled _) => .unmodeled
  | .error .host => .abort
  | .error _ => .invocation

theorem failed_step_preserves (a : SoroM α) (s : State) (e : Failure)
    (h : a.run s = .error e) : (step a s).2 = s := by simp [step,h]
