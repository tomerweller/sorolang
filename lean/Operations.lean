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

def SoroM.run (action : SoroM α) (pre : State) : Except Failure (α × State) :=
  match (ExceptT.run action).run pre with
  | (.ok x, post) => .ok (x, post)
  | (.error reason, _) => .error reason

-- Reduction rules for proofs written against the rollback-aware interface.
theorem SoroM.run_bind (m : SoroM α) (f : α → SoroM β) (s : State) :
    (m >>= f).run s = match m.run s with
      | .ok (x, t) => (f x).run t
      | .error e => .error e := by
  unfold SoroM.run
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

def ordered (x y : Val) : SoroM Bool :=
  pure (Wire.lt x y)

def modifyLog (topics : List Val) (data : Val) : SoroM Unit := do
  recordObs (.event topics data)
  modify fun s => {s with events := s.events ++ [(topics,data)]}

def authorize (principal : Address) (isScoped : Bool) (args : List Val) : SoroM Unit := do
  let s ← get
  let some w := Auth.check s.toFrame principal isScoped args | throw .unauthorized
  let obs := Observation.auth s.self s.entry principal isScoped args
  modify fun t => {t with toWorld := w, trace := t.trace ++ [obs], auth := t.auth ++ [(principal,args)]}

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

def asI128 : Val → Option Int
  | .number "i128" n => if inRange 128 true n then some n else none
  | _ => none

def asSymbol : Val → Option String
  | .text "Symbol" s => some s
  | _ => none

def matchesBool : Val → Bool
  | .boolean _ => true
  | _ => false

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

def lifetime (loc : Location) : Location :=
  if loc.durability == 2 then ⟨2,"instance",[]⟩ else loc

def expired (s : State) (loc : Location) : Bool :=
  (s.liveUntil (lifetime loc)).any (· < s.sequence)

def storageRead (loc : Location) (read : State → Option α) (presence : Bool)
    (decode : Option (Val → Option α)) :
    SoroM (Option α) := do
  let s ← get
  recordObs (.read loc)
  if expired s loc && loc.durability == 0 then return none
  if expired s loc || s.access loc == .archived then throw .archived
  if !presence && s.access loc == .malformed then throw .decode
  if s.linked then
    let some raw := s.cells s.self loc | return none
    let some parse := decode | throw (.unmodeled "linked storage decoder")
    let some x := parse raw | throw .decode
    return some x
  return read s

def storageWrite (loc : Location) (v : Option Val) : SoroM Unit := do
  let s ← get
  if s.access loc == .archived || (expired s loc && loc.durability != 0) then throw .archived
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

def atIndex (xs : List α) (n : Int) : SoroM α :=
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

def mapPut [BEq κ] (xs : List (κ × α)) (k : κ) (x : α) (lt : κ → κ → Bool) :=
  ((k,x) :: xs.filter (fun p => p.1 != k)).mergeSort (fun a b => lt a.1 b.1)

def mapErase [BEq κ] (xs : List (κ × α)) (k : κ) : SoroM (List (κ × α)) := do
  if (xs.lookup k).isNone then throw .host
  return xs.filter (fun p => p.1 != k)

def beBytes (n : Int) : Bytes :=
  (List.range 32).reverse.map fun i => UInt8.ofNat (n.toNat >>> (8*i))

def fromBE (bs : Bytes) : SoroM Int := do
  if bs.length != 32 then throw .host
  return bs.foldl (fun n b => 256*n + Int.ofNat b.toNat) 0

def base64url32 (data : Bytes) : Bytes :=
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toUTF8.data
  (List.range 43).map fun i =>
    let bit := i * 6
    let j := bit / 8
    let word := (data[j]?.getD 0).toNat * 256 + (data[j+1]?.getD 0).toNat
    alphabet[(word / 2^(10 - bit % 8)) % 64]!

def foldM (xs : List β) (init : α) (f : α → β → Int → SoroM α) : SoroM α :=
  xs.zipIdx.foldlM (fun a p => f a p.1 p.2) init

def repeatSteps (count : Int) (init : α) (f : α → Int → SoroM α) : SoroM α :=
  count.toNat.foldM (fun i _ a => f a (Int.ofNat i)) init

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
