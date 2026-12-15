import CheckedBytes

namespace CheckedAddress
open Soro CheckedBytes

inductive Stmt where
  | bindRequired (name cell : String)
  | write (cell name : String)
  | writeDefault (dest src fallback : String)
  | auth (name : String)
  | upgrade (hash : String)
  | deploy (hash salt args : String)
  | ret (value : Nat)
  deriving DecidableEq

inductive Output where
  | unit | word | address
  deriving DecidableEq

inductive Result where
  | unit
  | word (value : Nat)
  | address (value : Address)

structure Entry where
  name : String
  view : Bool
  params : List (String × Ty)
  output : Output
  body : List Stmt
  deriving DecidableEq

structure Program where
  cells : List Cell
  exports : List Entry
  deriving DecidableEq

structure Host (m : Type → Type) where
  enter : String → List Val → m Unit
  read : Cell → m (Option Address)
  write : Cell → Address → m Unit
  auth : Address → m Unit
  upgrade : Bytes → m Unit
  deploy : Bytes → Bytes → List Val → m Address
  trap : {α : Type} → m α
  invalid : {α : Type} → m α

variable {m : Type → Type} [Monad m] (h : Host m) (p : Program)
def resolve (name : String) := p.cells.find? (fun c => c.name == name && c.ty == .address)

def body (out : Output) (env : Env) : List Stmt → m Result
  | [] => if out = .unit then pure .unit else h.invalid
  | .ret n :: rest => if out = .word ∧ rest.isEmpty ∧ n < 2^32 then pure (.word n) else h.invalid
  | .deploy hash salt args :: rest => do
    if out ≠ .address ∨ !rest.isEmpty then h.invalid
    let some (.bytes code) := env.lookup hash | h.invalid
    let some (.bytes nonce) := env.lookup salt | h.invalid
    let some (.vector values) := env.lookup args | h.invalid
    return .address (← h.deploy code nonce values)
  | .bindRequired n cell :: rest => do
    let some c := resolve p cell | h.invalid
    let some a ← h.read c | h.trap
    body out ((n,.address a)::env) rest
  | .write cell n :: rest => do
    let some c := resolve p cell | h.invalid
    let some (.address a) := env.lookup n | h.invalid
    h.write c a
    body out env rest
  | .writeDefault dest src fallback :: rest => do
    let some c := resolve p src | h.invalid
    let some d := resolve p dest | h.invalid
    let some (.address a) := env.lookup fallback | h.invalid
    h.write d ((← h.read c).getD a)
    body out env rest
  | .auth n :: rest => do
    let some (.address a) := env.lookup n | h.invalid
    h.auth a
    body out env rest
  | .upgrade n :: rest => do
    let some (.bytes bs) := env.lookup n | h.invalid
    h.upgrade bs
    body out env rest

def invoke (name : String) (args : List Input) : m Result := do
  let some e := p.exports.find? (fun e => e.name == name) | h.invalid
  let inputs := e.params.zip args
  if e.params.length == args.length && inputs.all (fun ((_,t),v) => accepts t v) then
    h.enter name (args.map Input.val)
    body h p e.output (inputs.map fun ((x,_),v) => (x,v)) e.body
  else h.invalid
end CheckedAddress
