import CheckedAddress
import CheckedSource

namespace CheckedGuard
open Soro

structure Guard where
  cell : String
  method : String
  code : Nat
  deriving DecidableEq

inductive Body where
  | address (param : String) (stmts : List CheckedAddress.Stmt)
  | word (guards : List Guard) (stmts : List CheckedSource.Stmt)
  deriving DecidableEq

structure Entry where
  name : String
  view : Bool
  body : Body
  deriving DecidableEq

structure Program where
  addresses : List CheckedBytes.Cell
  words : List CheckedSource.Cell
  entries : List Entry
  deriving DecidableEq

structure Host (m : Type → Type) where
  address : CheckedAddress.Host m
  word : CheckedSource.Host m
  call : String → Address → m Bool

variable {m : Type → Type} [Monad m] (h : Host m) (p : Program)
def check (g : Guard) : m Unit := do
  let some c := CheckedAddress.resolve ⟨p.addresses,[]⟩ g.cell | h.address.invalid
  let some a ← h.address.read c | h.address.trap
  if ← h.call g.method a then h.word.reject g.code

def invoke (name : String) (args : List CheckedBytes.Input) : m (Option Int) := do
  let some e := p.entries.find? (fun e => e.name == name) | h.word.invalid
  match e.body, args with
  | .address param stmts, [.address a] =>
    let entry : CheckedAddress.Entry := ⟨name,e.view,[(param,.address)],false,stmts⟩
    let result ← CheckedAddress.invoke h.address ⟨p.addresses,[entry]⟩ name [.address a]
    if result.isSome then h.word.invalid else pure none
  | .word guards stmts, [] =>
    h.word.enter name []
    guards.forM (check h p)
    CheckedSource.body h.word ⟨p.words,[],[]⟩ true [] stmts
  | _, _ => h.word.invalid
end CheckedGuard
