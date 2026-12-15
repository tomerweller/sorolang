import Std

namespace CheckedPair
structure Schema where
  typeName : String
  first : String
  second : String
  cell : String
  durability : Nat
  key : String
  deriving DecidableEq

inductive Expr where
  | lit (n : Nat)
  | word (name : String)
  | pair (typeName : String) (a b : Expr)
  | field (value : Expr) (name : String)
  | readOr (cell : String) (fallback : Expr)
  | call (name : String)
  | add (a b : Expr)
  deriving DecidableEq

inductive Stmt where
  | bind (name : String) (value : Expr)
  | write (cell : String) (value : Expr)
  | ret (value : Expr)
  deriving DecidableEq

structure Entry where
  name : String
  view : Bool
  params : List String
  returnsRecord : Bool
  body : List Stmt
  deriving DecidableEq

structure Program where
  schema : Schema
  exports : List Entry
  deriving DecidableEq

structure Host (m : Type → Type) (R : Type) where
  enter : String → List Int → m Unit
  read : Schema → m (Option R)
  write : Schema → R → m Unit
  make : Int → Int → R
  first : R → Int
  second : R → Int
  checked : Int → m Int
  invalid : {α : Type} → m α

variable {m : Type → Type} [Monad m] {R : Type} (h : Host m R) (p : Program)
abbrev Env := List (String × Int)
def eval (call : String → m R) (env : Env) : Expr → m (R ⊕ Int)
  | .lit n => if n < 2^32 then pure (.inr n) else h.invalid
  | .word name => match env.lookup name with
    | some n => pure (.inr n)
    | none => h.invalid
  | .pair ty a b => do
    if ty != p.schema.typeName then h.invalid
    let .inr x ← eval call env a | h.invalid
    let .inr y ← eval call env b | h.invalid
    pure (.inl (h.make x y))
  | .field e name => do
    let .inl r ← eval call env e | h.invalid
    if name == p.schema.first then pure (.inr (h.first r))
    else if name == p.schema.second then pure (.inr (h.second r))
    else h.invalid
  | .readOr cell fallback => do
    if cell != p.schema.cell then h.invalid
    match ← h.read p.schema with
    | some r => pure (.inl r)
    | none => eval call env fallback
  | .call name => do return .inl (← call name)
  | .add a b => do
    let .inr x ← eval call env a | h.invalid
    let .inr y ← eval call env b | h.invalid
    return .inr (← h.checked (x+y))

def find (name : String) := p.exports.find? (fun e => e.name == name)

-- A zero-argument local getter has a fresh environment and no entry effects.
def getter (name : String) : m R := do
  let some e := find p name | h.invalid
  if !e.params.isEmpty || !e.returnsRecord then h.invalid
  let [.ret v] := e.body | h.invalid
  let .inl r ← eval h p (fun _ => h.invalid) [] v | h.invalid
  pure r

def body : Env → List Stmt → m Int
  | env, [.ret e] => do
    let .inr n ← eval h p (getter h p) env e | h.invalid
    pure n
  | env, .bind name e :: rest => do
    let .inr n ← eval h p (getter h p) env e | h.invalid
    body ((name,n)::env) rest
  | env, .write cell e :: rest => do
    if cell != p.schema.cell then h.invalid
    let .inl r ← eval h p (getter h p) env e | h.invalid
    h.write p.schema r
    body env rest
  | _, _ => h.invalid

def invoke (name : String) (args : List Int) : m (R ⊕ Int) := do
  let some e := find p name | h.invalid
  if e.params.length != args.length then h.invalid
  h.enter name args
  if e.returnsRecord then return .inl (← getter h p name)
  else return .inr (← body h p (e.params.zip args) e.body)
end CheckedPair
