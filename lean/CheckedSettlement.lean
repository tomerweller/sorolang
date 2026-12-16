import SoroHost
namespace CheckedSettlement
open Soro

inductive Party where
  | named (name : String)
  | current
  deriving DecidableEq
inductive Amount where
  | named (name : String)
  | sub (left right : String)
  deriving DecidableEq
structure Transfer where
  method : String
  asset : String
  sender : Party
  receiver : Party
  amount : Amount
  deriving DecidableEq
inductive Stmt where
  | minimum (x y err : String)
  | scope (who a b x y : String)
  | invoke (fn a b c x y : String)
  deriving DecidableEq
structure Fn (α : Type) where
  name : String
  params : List String
  body : List α
  deriving DecidableEq
structure Program where
  errors : List (String × Nat)
  entries : List (Fn Stmt)
  helpers : List (Fn Transfer)
  deriving DecidableEq
structure Host (m : Type → Type) where
  enter : String → List Val → m Unit
  current : m Address
  check : Int → m Int
  send : String → Address → Address → Address → Int → m Unit
  auth : Address → List Val → m Unit
  fail : Nat → m Unit
  invalid : {α : Type} → m α

structure Env where
  addresses : List (String × Address)
  amounts : List (String × Int)

def bindArgs (names : List String) (as : List Address) (ns : List Int) : Env :=
  ⟨names.zip as,(names.drop as.length).zip ns⟩
def args (as : List Address) (ns : List Int) :=
  as.map (.text "Address" · : Address → Val) ++ ns.map (.number "i128" ·)

variable {m : Type → Type} [Monad m] (h : Host m) (p : Program) (env : Env)
def getArg (xs : List (String × α)) (name : String) : m α :=
  match xs.lookup name with
  | some x => pure x
  | none => h.invalid
def party : Party → m Address
  | .current => h.current
  | .named x => getArg h env.addresses x
def amount : Amount → m Int
  | .named x => getArg h env.amounts x
  | .sub x y => do h.check ((← getArg h env.amounts x) - (← getArg h env.amounts y))
def transfer (t : Transfer) : m Unit := do
  h.send t.method (← getArg h env.addresses t.asset) (← party h env t.sender)
    (← party h env t.receiver) (← amount h env t.amount)

def stmt : Stmt → m Unit
  | .minimum x y err => do
    let some code := p.errors.lookup err | h.invalid
    if !decide ((← getArg h env.amounts x) ≥ (← getArg h env.amounts y)) then h.fail code
  | .scope who a b x y => do
    let addr := getArg h env.addresses
    let num := getArg h env.amounts
    h.auth (← addr who) (args [← addr a,← addr b] [← num x,← num y])
  | .invoke fn a b c x y => do
    let some f := p.helpers.find? (·.name == fn) | h.invalid
    let addr := getArg h env.addresses
    let num := getArg h env.amounts
    let localEnv := bindArgs f.params [← addr a,← addr b,← addr c] [← num x,← num y]
    forM f.body (transfer h localEnv)

def invoke (name : String) (as : List Address) (ns : List Int) : m Unit := do
  let some f := p.entries.find? (·.name == name) | h.invalid
  if as.length != 4 || ns.length != 4 || !ns.all (inRange 128 true) then h.invalid
  h.enter name (args as ns)
  forM f.body (stmt h p (bindArgs f.params as ns))
end CheckedSettlement
