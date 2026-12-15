import SoroHost

namespace CheckedInvocation
open Soro

inductive Expr where
  | var (name : String)
  | current
  | symbol (value : String)
  | empty
  | cons (item rest : Expr)
  | record (typeName : String)
  | put (record : Expr) (name ty : String) (value : Expr)
  deriving DecidableEq

inductive Stmt where
  | bind (name : String) (value : Expr)
  | grant (entries : Expr)
  | call (method : String) (dest a b : Expr)
  deriving DecidableEq

structure Program where
  name : String
  view : Bool
  params : List String
  body : List Stmt
  deriving DecidableEq

structure Host (m : Type → Type) where
  enter : String → List Val → m Unit
  current : m Address
  grant : List Val → m Unit
  call : String → Address → Address → Address → m Unit
  invalid : {α : Type} → m α

abbrev Env := List (String × Val)
def fields (xs : Env) : Val :=
  .dict ((xs.mergeSort (fun a b => a.1 ≤ b.1)).map fun (k,v) => (.text "Symbol" k,v))

variable {m : Type → Type} [Monad m] (h : Host m)
def eval (env : Env) : Expr → m Val
  | .var n => match env.lookup n with
    | some v => pure v
    | none => h.invalid
  | .current => do return .text "Address" (← h.current)
  | .symbol s => pure (.text "Symbol" s)
  | .empty => pure .empty
  | .cons x xs => do return .cons (← eval env x) (← eval env xs)
  | .record _ => pure (.dict [])
  | .put r k _ v => do
    let some xs := (← eval env r).fields | h.invalid
    let x ← eval env v
    pure (fields ((k,x)::xs))

def body : Env → List Stmt → m Unit
  | _, [] => pure ()
  | env, .bind n e :: rest => do
    let v ← eval h env e
    body ((n,v)::env) rest
  | env, .grant e :: rest => do
    let some entries := (← eval h env e).elements | h.invalid
    h.grant entries
    body env rest
  | env, .call method dest x y :: rest => do
    let .text "Address" t ← eval h env dest | h.invalid
    let .text "Address" a ← eval h env x | h.invalid
    let .text "Address" b ← eval h env y | h.invalid
    h.call method t a b
    body env rest

def invoke (p : Program) (name : String) (args : List Address) : m Unit := do
  if name != p.name || args.length != p.params.length then h.invalid
  let vs := args.map (.text "Address" ·)
  h.enter name vs
  body h (p.params.zip vs) p.body
end CheckedInvocation
