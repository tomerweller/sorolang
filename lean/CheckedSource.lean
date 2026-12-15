import Std

-- Source semantics for a first-order numeric subset. No WASM instructions,
-- lowering decisions, or recovered target expressions enter this table.
namespace CheckedSource

structure Cell where
  name : String
  durability : Nat
  key : String
  signed : Bool
  deriving DecidableEq

inductive Expr where
  | lit (n : Nat)
  | signedLit (n : Int)
  | flag (b : Bool)
  | localVar (name : String)
  | readOr (name : String) (fallback : Expr)
  | required (name : String)
  | add (left right : Expr)
  | mul (left right : Expr)
  | sub (left right : Expr)
  | divConst (value : Expr) (divisor : Nat)
  | ifEq (left right yes no : Expr)
  | call (name : String) (arg : Expr)
  deriving DecidableEq

inductive Stmt where
  | bind (name : String) (value : Expr)
  | write (name : String) (value : Expr)
  | renew (threshold target : Expr)
  | renewCell (name : String) (threshold target : Expr)
  | emit (topics : List String) (data : Expr)
  | checkLe (x y : Expr) (errorCode : Nat)
  | ret (value : Expr)
  deriving DecidableEq

structure Entry where
  name : String
  view : Bool
  params : List String
  returnsWord : Bool
  body : List Stmt
  deriving DecidableEq

structure Program where
  cells : List Cell
  exports : List Entry
  helpers : List Entry
  deriving DecidableEq

-- A homogeneous boolean interface: parameters, non-void returns and
-- cells all represent booleans. The host injects them as zero and one.
structure Flags where
  program : Program
  deriving DecidableEq

structure Host (m : Type → Type) where
  enter : String → List Int → m Unit
  guardArg : Int → m Unit
  read : Cell → m (Option Int)
  write : Cell → Int → m Unit
  renew : Int → Int → m Unit
  renewCell : Cell → Int → Int → m Unit
  emit : List String → Int → m Unit
  reject : Nat → m Unit
  checked : Int → m Int
  trap : m Int
  invalid : {α : Type} → m α

variable {m : Type → Type} [Monad m] (h : Host m) (p : Program)
abbrev Env := List (String × Int)

def findCell (name : String) : Option Cell := p.cells.find? (fun c => c.name == name)

def fallback (value : Option Int) (missing : m Int) : m Int :=
  match value with
  | some x => pure x
  | none => missing

def expression (call : String → Int → m Int) (env : Env) : Expr → m Int
  | .lit n => if n < 2^32 then pure n else h.invalid
  | .signedLit n => if -(2^31) ≤ n ∧ n < 2^31 then pure n else h.invalid
  | .flag b => pure b.toNat
  | .localVar name => match env.lookup name with
    | some x => pure x
    | none => h.invalid
  | .readOr name fallback => do
    let some c := findCell p name | h.invalid
    CheckedSource.fallback (← h.read c) (expression call env fallback)
  | .required name => do
    let some c := findCell p name | h.invalid
    fallback (← h.read c) h.trap
  | .add a b => do h.checked ((← expression call env a) + (← expression call env b))
  | .mul a b => do h.checked ((← expression call env a) * (← expression call env b))
  | .sub a b => do h.checked ((← expression call env a) - (← expression call env b))
  | .divConst a d => do
    if d = 0 ∨ d ≥ 2^32 then h.invalid
    else h.checked ((← expression call env a).tdiv d)
  | .ifEq a b yes no => do
    if (← expression call env a) == (← expression call env b) then expression call env yes
    else expression call env no
  | .call name arg => do call name (← expression call env arg)

-- Unary, single-expression helpers. Calls use a fresh environment and
-- do not re-enter the public invocation frame.
def localCall : Nat → String → Int → m Int
  | 0, _, _ => h.invalid
  | depth+1, name, x => do
    let some f := p.helpers.find? (fun e => e.name == name) | h.invalid
    let [param] := f.params | h.invalid
    let [.ret e] := f.body | h.invalid
    if !f.returnsWord then h.invalid
    expression h p (localCall depth) [(param,x)] e

def eval := expression h p (localCall h p p.helpers.length)

def body (word : Bool) : Env → List Stmt → m (Option Int)
  | _, [] => if word then h.invalid else pure none
  | env, [.ret e] => if word then do return some (← eval h p env e) else h.invalid
  | _, .ret _ :: _ => h.invalid
  | env, .bind x e :: tail => do
    let n ← eval h p env e
    body word ((x,n)::env) tail
  | env, .write x e :: tail => do
    let some c := findCell p x | h.invalid
    h.write c (← eval h p env e)
    body word env tail
  | env, .renew t r :: tail => do
    h.renew (← eval h p env t) (← eval h p env r)
    body word env tail
  | env, .renewCell name t r :: tail => do
    let some c := findCell p name | h.invalid
    h.renewCell c (← eval h p env t) (← eval h p env r)
    body word env tail
  | env, .emit topics data :: tail => do
    h.emit topics (← eval h p env data)
    body word env tail
  | env, .checkLe x y code :: tail => do
    let a ← eval h p env x
    let b ← eval h p env y
    if !(decide (a ≤ b)) then h.reject code
    body word env tail

def invoke (name : String) (args : List Int) : m (Option Int) := do
  let some e := p.exports.find? (fun f => f.name == name) | h.invalid
  if e.params.length != args.length then h.invalid
  args.forM h.guardArg
  h.enter name args
  body h p e.returnsWord (e.params.zip args) e.body

end CheckedSource
