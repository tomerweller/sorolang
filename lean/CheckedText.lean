import SoroHost

namespace CheckedText
open Soro

inductive Ty where
  | text | symbol
  deriving DecidableEq

inductive Term where
  | literal (s : String)
  | arg (name : String)
  deriving DecidableEq

inductive Body where
  | strings (items : List Term)
  | log (message value : Term)
  deriving DecidableEq

structure Entry where
  name : String
  view : Bool
  param : String
  input : Ty
  body : Body
  deriving DecidableEq

inductive Input where
  | text (bytes : Bytes)
  | symbol (name : String)

def Input.val : Input → Val
  | .text bs => .bytes "String" bs
  | .symbol s => .text "Symbol" s

def eval (param : String) (x : Input) : Term → Option Input
  | .literal s => some (.text s.toUTF8.toList)
  | .arg n => if n = param then some x else none

def text (param : String) (x : Input) (t : Term) : Option Bytes := do
  let .text bs ← eval param x t | none
  pure bs

inductive Result where
  | strings (items : List Bytes)
  | unit

structure Host (m : Type → Type) where
  enter : String → List Val → m Unit
  log : Bytes → String → m Unit
  invalid : {α : Type} → m α

def accepts : Ty → Input → Bool
  | .text, .text _ | .symbol, .symbol _ => true
  | _, _ => false

def invoke {m : Type → Type} [Monad m] (h : Host m) (e : Entry) (name : String)
    (x : Input) : m Result := do
  if e.name != name || !accepts e.input x then h.invalid
  h.enter name [x.val]
  match e.body with
  | .strings items =>
    let some xs := items.mapM (text e.param x) | h.invalid
    pure (.strings xs)
  | .log msg v =>
    let some bs := text e.param x msg | h.invalid
    let some (.symbol sym) := eval e.param x v | h.invalid
    h.log bs sym
    pure .unit
end CheckedText
