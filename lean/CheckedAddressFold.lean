import SoroHost
namespace CheckedAddressFold
open Soro

inductive Action where
  | write (cell item : String)
  | member (cell item error : String)
  | grant (item : String)
  deriving DecidableEq
structure Callback where
  name : String
  view : Bool
  acc : String
  item : String
  index : String
  action : Action
  deriving DecidableEq
inductive Params where
  | vector (name : String)
  | auth (payload unit context : String)
  deriving DecidableEq
inductive Stmt where
  | fetch (name : String)
  | more (name : String) (threshold : Nat) (error : String)
  | walk (name : String) (seed : Option String) (callback : String) (out : Option String)
  deriving DecidableEq
structure Entry where
  name : String
  params : Params
  body : List Stmt
  deriving DecidableEq
structure Program where
  cell : String
  durability : Nat
  key : String
  errors : List (String × Nat)
  callbacks : List Callback
  entries : List Entry
  deriving DecidableEq
structure Host (m : Type → Type) where
  enter : String → List Val → m Unit
  write : Location → Address → m Unit
  has : Location → Address → m Bool
  fetch : m (List Address)
  grant : Address → m Unit
  fail : Nat → m Unit
  invalid : m Unit

variable {m : Type → Type} [Monad m] (h : Host m) (p : Program)
def reject (err : String) : m Unit :=
  match p.errors.lookup err with
  | some n => h.fail n
  | none => h.invalid

def applyTo (cb : Callback) (x : Address) : m Unit :=
  let loc := Location.mk p.durability p.key [.text "Address" x]
  match cb.action with
  | .write cell item =>
    if cell == p.cell && item == cb.item then h.write loc x else h.invalid
  | .member cell item err => do
    if cell != p.cell || item != cb.item then h.invalid
    if !(← h.has loc x) then reject h p err
  | .grant item => if item == cb.item then h.grant x else h.invalid

-- Unit accumulators have a unique value. A binding becomes available only
-- after its entire traversal has succeeded.
def run (vectors : List (String × List Address)) (units : List String) : List Stmt → m Unit
  | [] => pure ()
  | .fetch name :: rest => do
    run ((name,← h.fetch)::vectors) units rest
  | .more name n err :: rest => do
    let some xs := vectors.lookup name | h.invalid
    if !(decide (xs.length > n)) then reject h p err
    run vectors units rest
  | .walk name seed fn out :: rest => do
    let some xs := vectors.lookup name | h.invalid
    let some cb := p.callbacks.find? (·.name == fn) | h.invalid
    if !seed.all units.contains then h.invalid
    forM xs (applyTo h p cb)
    run vectors (out.toList ++ units) rest

def init (name : String) (xs : List Address) : m Unit := do
  let some ⟨_,.vector arg,body⟩ := p.entries.find? (·.name == name) | h.invalid
  h.enter name [.vector (xs.map (.text "Address" ·))]
  run h p [(arg,xs)] [] body

def auth (name : String) (payload : Bytes) (ctx : List Val) : m Unit := do
  let some ⟨_,.auth _ u _,body⟩ := p.entries.find? (·.name == name) | h.invalid
  if payload.length != 32 then h.invalid
  h.enter name [.bytes "Bytes" payload,.unit,.vector ctx]
  run h p [] [u] body
end CheckedAddressFold
