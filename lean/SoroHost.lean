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

namespace Proof
abbrev Action (σ ε α : Type) := ExceptT ε (StateM σ) α

def outcome (m : Action σ ε α) (s : σ) : Except ε (α × σ) :=
  match (ExceptT.run m).run s with
  | (.ok x,t) => .ok (x,t)
  | (.error e,_) => .error e

def Ensures (s : σ) (m : Action σ ε α) (p : α → σ → Prop) :=
  ∀ x t, outcome m s = .ok (x,t) → p x t

-- Specialize arguments by closing over them. The frame describes allowed
-- changes independently of the method's result. Never collapse missing
-- semantics, bad receipts and contract rejections into one failure.
structure Method (α : Type) where
  pre : HostState → Prop
  post : HostState → α → World → Prop
  frame : World → World → Prop
  rejects : HostState → Int → Prop := fun _ _ => True
  invocation : HostState → Prop := fun _ => True
  abort : HostState → Prop := fun _ => True
  unreadable : HostState → World → Prop := fun _ _ => True
  missing : HostState → Prop := fun _ => True

def Method.holds (m : Method α) (s : HostState) : Reply α → Prop
  | .ok x w => m.post s x w ∧ m.frame s.toWorld w
  | .rejection n => m.rejects s n
  | .invocation => m.invocation s
  | .abort => m.abort s
  | .unreadable w => m.unreadable s w
  | .unmodeled => m.missing s

def Method.models (m : Method α) (call : HostState → Reply α) :=
  ∀ s, m.pre s → m.holds s (call s)
end Proof

def inRange (width : Nat) (signed : Bool) (n : Int) : Bool :=
  let limit : Int := 2^(if signed then width - 1 else width)
  decide ((if signed then -limit else 0) ≤ n ∧ n < limit)

def asI128 : Val → Option Int
  | .number "i128" n => if inRange 128 true n then some n else none
  | _ => none

def matchesBool : Val → Bool
  | .boolean _ => true
  | _ => false

def lifetime (loc : Location) : Location :=
  if loc.durability == 2 then ⟨2,"instance",[]⟩ else loc

def mapPut [BEq κ] (xs : List (κ × α)) (k : κ) (x : α) (lt : κ → κ → Bool) :=
  ((k,x) :: xs.filter (fun p => p.1 != k)).mergeSort (fun a b => lt a.1 b.1)

def beBytes (n : Int) : Bytes :=
  (List.range 32).reverse.map fun i => UInt8.ofNat (n.toNat >>> (8*i))

def base64url32 (data : Bytes) : Bytes :=
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toUTF8.data
  (List.range 43).map fun i =>
    let bit := i * 6
    let j := bit / 8
    let word := (data[j]?.getD 0).toNat * 256 + (data[j+1]?.getD 0).toNat
    alphabet[(word / 2^(10 - bit % 8)) % 64]!

inductive Receipt where
  | c_Ok | c_ContractError | c_InvokeError | c_DecodeError
  deriving Repr, DecidableEq

def Receipt.toVal : Receipt → Val
  | .c_Ok => Val.vector [.text "Symbol" "Ok"]
  | .c_ContractError => Val.vector [.text "Symbol" "ContractError"]
  | .c_InvokeError => Val.vector [.text "Symbol" "InvokeError"]
  | .c_DecodeError => Val.vector [.text "Symbol" "DecodeError"]

def Receipt.fromVal (v : Val) : Option Receipt :=
  match v.elements with
  | some [.text "Symbol" "Ok"] => some .c_Ok
  | some [.text "Symbol" "ContractError"] => some .c_ContractError
  | some [.text "Symbol" "InvokeError"] => some .c_InvokeError
  | some [.text "Symbol" "DecodeError"] => some .c_DecodeError
  | _ => none
