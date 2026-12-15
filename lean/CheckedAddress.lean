import CheckedBytes

namespace CheckedAddress
open Soro CheckedBytes

inductive Stmt where
  | bindRequired (name cell : String)
  | write (cell name : String)
  | writeDefault (dest src fallback : String)
  | auth (name : String)
  | upgrade (hash : String)
  | ret (value : Nat)
  deriving DecidableEq

structure Entry where
  name : String
  view : Bool
  params : List (String × Ty)
  returnsWord : Bool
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
  trap : {α : Type} → m α
  invalid : {α : Type} → m α

variable {m : Type → Type} [Monad m] (h : Host m) (p : Program)
def resolve (name : String) := p.cells.find? (fun c => c.name == name && c.ty == .address)

def body (word : Bool) (env : Env) : List Stmt → m (Option Nat)
  | [] => if word then h.invalid else pure none
  | .ret n :: rest => if word && rest.isEmpty && n < 2^32 then pure (some n) else h.invalid
  | .bindRequired n cell :: rest => do
    let some c := resolve p cell | h.invalid
    let some a ← h.read c | h.trap
    body word ((n,.address a)::env) rest
  | .write cell n :: rest => do
    let some c := resolve p cell | h.invalid
    let some (.address a) := env.lookup n | h.invalid
    h.write c a
    body word env rest
  | .writeDefault dest src fallback :: rest => do
    let some c := resolve p src | h.invalid
    let some d := resolve p dest | h.invalid
    let some (.address a) := env.lookup fallback | h.invalid
    h.write d ((← h.read c).getD a)
    body word env rest
  | .auth n :: rest => do
    let some (.address a) := env.lookup n | h.invalid
    h.auth a
    body word env rest
  | .upgrade n :: rest => do
    let some (.bytes bs) := env.lookup n | h.invalid
    h.upgrade bs
    body word env rest

def invoke (name : String) (args : List Input) : m (Option Nat) := do
  let some e := p.exports.find? (fun e => e.name == name) | h.invalid
  let inputs := e.params.zip args
  if e.params.length == args.length && inputs.all (fun ((_,t),v) => accepts t v) then
    h.enter name (args.map Input.val)
    body h p e.returnsWord (inputs.map fun ((x,_),v) => (x,v)) e.body
  else h.invalid
end CheckedAddress
