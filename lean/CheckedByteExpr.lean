import SoroHost

namespace CheckedByteExpr
open Soro

inductive Expr where
  | var (name : String)
  | slice (input : Expr) (lo hi : Nat)
  | fromBE (input : Expr)
  | toBE (word : Expr)
  | wrap (x y : Expr)
  | concat (x y : Expr)
  deriving DecidableEq

inductive Bound where
  | le | ge
  deriving DecidableEq

inductive Stmt where
  | check (input : Expr) (cmp : Bound) (limit : Nat) (code : Option Nat)
  | bind (name : String) (value : Expr)
  | ret (value : Expr)
  deriving DecidableEq

structure Program where
  name : String
  view : Bool
  param : String
  body : List Stmt
  deriving DecidableEq

structure Host (m : Type → Type) where
  enter : String → Bytes → m Unit
  slice : Bytes → Int → Int → m Bytes
  fromBE : Bytes → m Int
  reject : Option Nat → m Bytes
  invalid : {α : Type} → m α

abbrev Env := List (String × (Bytes ⊕ Int))
variable {m : Type → Type} [Monad m] (h : Host m)

def eval (env : Env) : Expr → m (Bytes ⊕ Int)
  | .var n => match env.lookup n with
    | some v => pure v
    | none => h.invalid
  | .slice e lo hi => do
    let .inl xs ← eval env e | h.invalid
    return .inl (← h.slice xs lo hi)
  | .fromBE e => do
    let .inl xs ← eval env e | h.invalid
    return .inr (← h.fromBE xs)
  | .toBE e => do
    let .inr x ← eval env e | h.invalid
    return .inl (beBytes x)
  | .wrap a b => do
    let .inr x ← eval env a | h.invalid
    let .inr y ← eval env b | h.invalid
    return .inr ((x+y) % 2^256)
  | .concat a b => do
    let .inl x ← eval env a | h.invalid
    let .inl y ← eval env b | h.invalid
    return .inl (x ++ y)

def body : Env → List Stmt → m Bytes
  | env, .check e cmp n code :: rest => do
    let .inl xs ← eval h env e | h.invalid
    let ok := match cmp with
      | .le => decide (xs.length ≤ n)
      | .ge => decide (xs.length ≥ n)
    if ok then body env rest else h.reject code
  | env, .bind name e :: rest => do body ((name,← eval h env e)::env) rest
  | env, [.ret e] => do
    let .inl xs ← eval h env e | h.invalid
    pure xs
  | _, _ => h.invalid

def invoke (p : Program) (name : String) (xs : Bytes) : m Bytes := do
  if name != p.name then h.invalid
  h.enter name xs
  body h [(p.param,.inl xs)] p.body
end CheckedByteExpr
