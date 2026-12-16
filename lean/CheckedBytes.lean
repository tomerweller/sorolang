import SoroHost

namespace CheckedBytes
open Soro

inductive Ty where
  | fixed (length : Nat)
  | bytes
  | values
  | address
  deriving DecidableEq

structure Cell where
  name : String
  durability : Nat
  key : String
  ty : Ty
  deriving DecidableEq

inductive Expr where
  | empty
  | asBytes (value : Expr)
  | arg (name : String) (ty : Ty)
  | required (name : String) (ty : Ty)
  deriving DecidableEq

inductive Stmt where
  | auth (arg : String)
  | callUnit (method target arg : String)
  | absent (name : String)
  | write (name : String) (value : Expr)
  | verify (key payload signature : Expr)
  | verifyMlDsa (key payload signature context : Expr)
  deriving DecidableEq

structure Entry where
  name : String
  view : Bool
  params : List (String × Ty)
  body : List Stmt
  deriving DecidableEq

structure Program where
  cells : List Cell
  exports : List Entry
  deriving DecidableEq

structure Host (m : Type → Type) where
  enter : String → List Val → m Unit
  auth : Address → m Unit
  callUnit : String → Address → Address → m Unit
  present : Cell → m (Option Unit)
  read : Cell → m (Option Bytes)
  write : Cell → Bytes → m Unit
  verify : Bytes → Bytes → Bytes → m Unit
  verifyMlDsa : Bytes → Bytes → Bytes → Bytes → m Unit
  trap : {α : Type} → m α
  invalid : {α : Type} → m α

inductive Input where
  | address (a : Address)
  | bytes (bs : Bytes)
  | vector (items : List Val)
  | raw (value : Val)

def Input.val : Input → Val
  | .address a => .text "Address" a
  | .bytes bs => .bytes "Bytes" bs
  | .vector vs => .vector vs
  | .raw v => v

def accepts : Ty → Input → Bool
  | .address, .address _ => true
  | .fixed n, .bytes b => b.length == n
  | .bytes, .bytes _ | .values, .vector _ => true
  | _, _ => false

abbrev Env := List (String × Input)
variable {m : Type → Type} [Monad m] (h : Host m) (p : Program)

def resolve (name : String) := p.cells.find? (fun c => c.name == name)

def requireValue : Option Bytes → m Bytes
  | some bs => pure bs
  | none => h.trap

def eval (env : Env) : Expr → m Bytes
  | .empty => pure []
  | .asBytes x => eval env x
  | .arg name ty => do
    let some (.bytes bs) := env.lookup name | h.invalid
    if accepts ty (.bytes bs) then pure bs else h.invalid
  | .required name ty => do
    let some c := resolve p name | h.invalid
    if c.ty ≠ ty then h.invalid else h.read c >>= requireValue h

def statement (env : Env) : Stmt → m Unit
  | .auth name => do
    let some (.address who) := env.lookup name | h.invalid
    h.auth who
  | .callUnit method target arg => do
    let some (.address callee) := env.lookup target | h.invalid
    let some (.address value) := env.lookup arg | h.invalid
    h.callUnit method callee value
  | .absent name => do
    let some c := resolve p name | h.invalid
    if (← h.present c).isSome then h.trap else pure ()
  | .write name x => do
    let some c := resolve p name | h.invalid
    h.write c (← eval h p env x)
  | .verify k a b => do h.verify (← eval h p env k) (← eval h p env a) (← eval h p env b)
  | .verifyMlDsa k a b c => do
    h.verifyMlDsa (← eval h p env k) (← eval h p env a) (← eval h p env b) (← eval h p env c)

def invoke (name : String) (args : List Input) : m Unit := do
  let some e := p.exports.find? (fun e => e.name == name) | h.invalid
  if e.params.length != args.length then h.invalid else
    let inputs := e.params.zip args
    if inputs.all (fun ((_,t),v) => accepts t v) then
      h.enter name (args.map Input.val)
      e.body.forM (statement h p (inputs.map fun ((x,_),v) => (x,v)))
    else h.invalid
end CheckedBytes
