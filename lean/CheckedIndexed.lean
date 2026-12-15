import SoroHost

namespace CheckedIndexed
open Soro

structure Cell where
  name : String
  durability : Nat
  key : String
  deriving DecidableEq

inductive Expr where
  | lit (n : Nat)
  | word (name : String)
  | readOr (cell index : String) (fallback : Expr)
  | call (name index : String)
  | add (x y : Expr)
  deriving DecidableEq

inductive Stmt where
  | auth (name : String)
  | bind (name : String) (x : Expr)
  | write (cell index : String) (x : Expr)
  | ret (x : Expr)
  deriving DecidableEq

structure Entry where
  name : String
  exported : Bool
  view : Bool
  principal : String
  words : List String
  body : List Stmt
  deriving DecidableEq

structure Program where
  cells : List Cell
  entries : List Entry
  deriving DecidableEq

structure Host (m : Type → Type) where
  enter : String → List Val → m Unit
  auth : Address → m Unit
  read : Cell → Address → m (Option Int)
  write : Cell → Address → Int → m Unit
  checked : Int → m Int
  invalid : {α : Type} → m α

variable {m : Type → Type} [Monad m] (h : Host m) (p : Program)
abbrev Env := List (String × Int)
def resolve (name : String) := p.cells.find? (fun c => c.name == name)
def findEntry (name : String) := p.entries.find? (fun e => e.name == name)

variable (call : String → Address → m Int) (arg : String) (a : Address)
def eval (env : Env) : Expr → m Int
  | .lit n => if n < 2^32 then pure n else h.invalid
  | .word n => match env.lookup n with | some x => pure x | none => h.invalid
  | .readOr name i fallback => do
    let some c := resolve p name | h.invalid
    if i != arg then return ← h.invalid
    match ← h.read c a with
    | some n => pure n
    | none => eval env fallback
  | .call name i => if i = arg then call name a else h.invalid
  | .add x y => do h.checked ((← eval env x) + (← eval env y))

def body (env : Env) : List Stmt → m Int
  | [.ret x] => eval h p call arg a env x
  | .auth n :: rest => do
    if n != arg then return ← h.invalid
    h.auth a
    body env rest
  | .bind name x :: rest => do
    let n ← eval h p call arg a env x
    body ((name,n)::env) rest
  | .write name i x :: rest => do
    let some c := resolve p name | h.invalid
    if i != arg then return ← h.invalid
    h.write c a (← eval h p call arg a env x)
    body env rest
  | _ => h.invalid

-- Calling an exported reader locally does not replace the caller's scope.
def localCall : Nat → String → Address → m Int
  | 0, _, _ => h.invalid
  | fuel+1, name, who => do
    let some e := findEntry p name | h.invalid
    if !e.words.isEmpty then return ← h.invalid
    body h p (localCall fuel) e.principal who [] e.body

def invoke (name : String) (who : Address) (xs : List Int) : m Int := do
  let some e := findEntry p name | h.invalid
  if !e.exported || e.words.length != xs.length || !xs.all (inRange 32 false) then
    return ← h.invalid
  h.enter name (.text "Address" who :: xs.map (.number "u32" ·))
  body h p (localCall h p p.entries.length) e.principal who (e.words.zip xs) e.body
end CheckedIndexed
