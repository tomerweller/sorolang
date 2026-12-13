-- Logical IR, not WASM. Assumes decoded well-formed inputs/state and adequate
-- resources. See the generated assumption inventory and spec/verification.md.
import Std

set_option linter.unusedVariables false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

abbrev Address := String
abbrev Muxed := Address × Option Nat
abbrev Bytes := List UInt8

-- Logical observations, not wire encodings.
inductive Val where
  | unit
  | number (ty : String) (n : Int)
  | boolean (b : Bool)
  | text (ty value : String)
  | bytes (ty : String) (value : Bytes)
  | empty
  | cons (head tail : Val)
  | dictionary (pairs : Val)
  | composite (ty description : String)
  deriving Repr, DecidableEq

def Val.vector (xs : List Val) : Val := xs.foldr .cons .empty

def Val.elements : Val → Option (List Val)
  | .empty => some []
  | .cons x xs => xs.elements.map (x :: ·)
  | _ => none

def Val.dict (pairs : List (Val × Val)) : Val :=
  .dictionary (.vector (pairs.map fun p => .cons p.1 p.2))

def Val.isMap : Val → Bool
  | .dictionary _ => true
  | _ => false

def Val.fields (v : Val) : Option (List (String × Val)) := do
  let .dictionary entries := v | none
  (← entries.elements).mapM fun
    | .cons (.text "Symbol" k) x => some (k,x)
    | _ => none

def Val.pairs (v : Val) : Option (List (Val × Val)) := do
  let .dictionary entries := v | none
  (← entries.elements).mapM fun
    | .cons k x => some (k,x)
    | _ => none

def Val.option (v : Val) (decode : Val → Option α) : Option (Option α) :=
  match v with
  | .unit => some none
  | _ => (decode v).map some

def Val.rawBytes : Val → Option Bytes
  | .bytes "Bytes" bs => some bs
  | _ => none

def observe [Repr α] (tag : String) (x : α) : Val := .composite tag (reprStr x)

structure Location where
  durability : Int
  key : String
  indices : List Val := []
  deriving Repr, DecidableEq

inductive Access where
  | ready | archived | malformed
  deriving Repr, DecidableEq

inductive Observation where
  | auth (contract : Address) (entry principal : String) (isScoped : Bool) (args : List Val)
  | event (topics : List Val) (data : Val)
  | host (name : String) (args : List Val)
  | read (loc : Location)
  | write (loc : Location) (value : Option Val)
  | extend (loc : Location) (threshold target : Int)
  deriving Repr, DecidableEq

structure Invocation where
  target : Address
  method : String
  args : List Val
  deriving Repr, DecidableEq

-- One credential per already authenticated root. Children are paths of
-- authorized calls relative to it. Repeated paths require repeated entries.
structure Credential where
  principal : Address
  nonce : Int
  expires : Int
  root : Invocation
  children : List (List Invocation) := []

structure Asset where
  admin : Option Address := none
  decimals : Int := 7
  name : Bytes := []
  symbol : Bytes := []
  sac : Bool := false
  clawback : Bool := false

structure CryptoFact where
  operation : String
  arguments : List Val
  result : Val
  deriving Repr, DecidableEq

-- The caller's private storage is not an external effect. World carries
-- callee state, including any state needed to script subsequent calls.
structure World where
  funds : Address → Address → Int := fun _ _ => 0
  transfers : List (Address × Address × Address × Int) := []
  external : List Val := []
  cells : Address → Location → Option Val := fun _ _ => none
  lifetimes : Address → Location → Option Int := fun _ _ => none
  installed : Address → Option Bytes := fun _ => none
  assets : Address → Option Asset := fun _ => none
  grants : Address → Address → Address → Int × Int := fun _ _ _ => (0,0)
  frozen : Address → Address → Bool := fun _ _ => false
  used : List (Address × Int) := []
  active : List (Address × List Invocation × List (List Invocation)) := []
  history : List Observation := []

inductive Reply (α : Type) where
  | ok (value : α) (world : World)
  | rejection (code : Int)
  | invocation
  | unreadable (world : World)
  | abort
  | unmodeled

structure Frame extends World where
  self : Address := "contract"
  sequence : Int := 0
  timestamp : Int := 0
  maxLive : Int := 4294967295
  network : Bytes := List.replicate 32 0
  allowed : List Address := []
  permit : Option (Address → String → Address → Bool → List Val → Bool) := none
  credentials : List Credential := []
  ancestors : List Invocation := []
  pending : List (List Invocation) := []
  signers : List Address := []
  facts : List CryptoFact := []
  linked : Bool := false
  creating : Bool := false
  uploaded : List Bytes := []
  entry : String := ""
  scope : List Val := []
  auth : List (Address × List Val) := []
  events : List (List Val × Val) := []
  trace : List Observation := []
  access : Location → Access := fun _ => .ready
  liveUntil : Location → Option Int := fun k => if k.durability == 2 then some 0 else none
  minPersistent : Int := 1
  minTemporary : Int := 1

abbrev Router := Frame → Address → String → List Val → Reply Val
abbrev Contract := Router → Frame → Reply Val

structure HostState extends Frame where
  route : Router := fun _ _ _ _ => .unmodeled

def inRange (width : Nat) (signed : Bool) (n : Int) : Bool :=
  let limit : Int := 2^(if signed then width - 1 else width)
  decide ((if signed then -limit else 0) ≤ n ∧ n < limit)

-- Optional example assumption; never selected by interface name.
def trustedTransfer (s : HostState) (asset src dst : Address) (amount : Int) : Reply Unit :=
  if src != s.self && !s.allowed.contains src then .invocation
  else if amount < 0 || s.funds asset src < amount then .rejection 1
  else
    let credit := s.funds asset dst + (if src == dst then 0 else amount)
    if credit ≥ 2^127 then .rejection 2
    else .ok () { s.toWorld with
      funds := fun a u => if a != asset then s.funds a u
        else if u == dst then credit
        else if u == src then s.funds a u - amount else s.funds a u
      transfers := s.transfers ++ [(asset,src,dst,amount)] }

inductive Receipt where
  | c_Ok | c_ContractError | c_InvokeError | c_DecodeError
  deriving Repr, DecidableEq
