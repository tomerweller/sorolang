inductive Failure where
  | contract (code : ContractError)
  | arithmetic
  | unauthorized
  | rejected
  deriving Repr

-- Failed computations have no successor state.
abbrev SoroM (α : Type) := StateT State (Except Failure) α

def modifyLog (topics : List String) (data : String) : SoroM Unit :=
  modify fun s => { s with events := s.events ++ [(topics,data)] }

def checked (width : Nat) (n : Int) : SoroM Int := do
  let valid := if width == 32 then decide (0 ≤ n ∧ n < 2^32)
               else decide (-(2^127) ≤ n ∧ n < 2^127)
  if !valid then throw .arithmetic
  return n

def chooseM {α : Type} (b : Bool) (yes no : SoroM α) : SoroM α :=
  if b then yes else no

def readM {α : Type} (value : Option α) (fallback : SoroM α) : SoroM α :=
  match value with
  | some x => pure x
  | none => fallback

def authorize (principal : Address) (scope : List String) : SoroM Unit := do
  if !(← get).allowed.contains principal then throw .unauthorized
  modify fun s => { s with auth := s.auth ++ [(principal, scope)] }

def transfer (asset src dst : Address) (amount : Int) : SoroM Unit := do
  let s ← get
  if src != s.self && !s.allowed.contains src then throw .unauthorized
  if amount < 0 || s.funds asset src < amount then throw .rejected
  let credited ← checked 128 (s.funds asset dst + (if src == dst then 0 else amount))
  let updated := fun a u =>
    if a != asset then s.funds a u
    else if u == dst then credited
    else if u == src then s.funds a u - amount
    else s.funds a u
  set { s with funds := updated, transfers := s.transfers ++ [(asset,src,dst,amount)] }
