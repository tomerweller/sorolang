import CheckedBytes

namespace CheckedByteFold
open Soro

-- The callback receives a byte-vector accumulator, a fixed key and a u32
-- index. Byte expressions can refer to the key but not to the numeric index.
inductive Function where
  | predicate (entry : CheckedBytes.Entry) (result : Bool)
  | convert (name param : String) (ty : CheckedBytes.Ty) (body : CheckedBytes.Expr)
  | push (name acc item index dest callee : String) (arg : CheckedBytes.Expr)
  | foldEmpty (name param input callback : String)
  deriving DecidableEq

abbrev Program := List Function
def Function.name : Function → String
  | .predicate e _ => e.name
  | .convert n .. | .push n .. | .foldEmpty n .. => n
def lookup (p : Program) (name : String) := p.find? (fun f => f.name == name)

variable {m : Type → Type} [Monad m] (h : CheckedBytes.Host m) (p : Program)
def predicate (name : String) (args : List Bytes) : m Bool := do
  let some (.predicate e b) := lookup p name | h.invalid
  CheckedBytes.invoke h ⟨[],[e]⟩ name (args.map .bytes)
  pure b

def convert (external : Bool) (name : String) (x : Bytes) : m Bytes := do
  let some (.convert _ param ty body) := lookup p name | h.invalid
  if !CheckedBytes.accepts ty (.bytes x) then h.invalid
  if external then h.enter name [.bytes "Bytes" x]
  CheckedBytes.eval h ⟨[],[]⟩ [(param,.bytes x)] body

def step (name : String) (acc : List Bytes) (key : Bytes) : m (List Bytes) := do
  let some (.push _ param item _ dest callee arg) := lookup p name | h.invalid
  if dest != param then h.invalid
  let x ← CheckedBytes.eval h ⟨[],[]⟩ [(item,.bytes key)] arg
  let y ← convert h p false callee x
  pure (acc ++ [y])

def fold (name : String) : List Bytes → List Bytes → m (List Bytes)
  | [], acc => pure acc
  | x::xs, acc => do fold name xs (← step h p name acc x)

def batch (name : String) (xs : List Bytes) : m (List Bytes) := do
  let some (.foldEmpty _ param input callback) := lookup p name | h.invalid
  if param != input then h.invalid
  h.enter name [.vector (xs.map (.bytes "Bytes" ·))]
  fold h p callback xs []
end CheckedByteFold
