import SoroHost
namespace CheckedMembership
open Soro

structure Names where
  cell : String
  key : String
  record : String
  publicKey : String
  signature : String
  error : String
  init : String
  input : String
  callback : String
  step : String
  acc : String
  item : String
  index : String
  destination : String
  auth : String
  payload : String
  argument : String
  context : String
  rejection : String
  deriving DecidableEq

inductive Ref where
  | arg (name : String)
  | field (base name : String)
  deriving DecidableEq

structure Program where
  names : Names
  durability : Nat
  code : Nat
  input : String
  writeIndex : Ref
  readCell : String
  readIndex : Ref
  verifier : Ref
  message : Ref
  signature : Ref
  deriving DecidableEq

structure Host (m : Type → Type) where
  enter : String → List Val → m Unit
  write : Location → Bytes → m Unit
  present : Location → Bytes → m Bool
  fail : Nat → m Unit
  verify : Bytes → Bytes → Bytes → m Unit
  invalid : {α : Type} → m α

def loc (t : Program) (x : Bytes) : Location :=
  ⟨t.durability,t.names.key,[.bytes "Bytes" x]⟩

variable {m : Type → Type} [Monad m] (h : Host m) (t : Program)

def eval (env : List (Ref × Bytes)) (r : Ref) : m Bytes :=
  match env.lookup r with
  | none => h.invalid
  | some v => pure v

def register (x : Bytes) : m Unit := do
  if t.names.destination != t.names.cell || x.length != 32 then h.invalid
  let k ← eval h [(.arg t.names.item,x)] t.writeIndex
  h.write (loc t k) k

def init (xs : List Bytes) : m Unit := do
  if t.names.input != t.input || t.names.callback != t.names.step then h.invalid
  h.enter t.names.init [.vector (xs.map (.bytes "Bytes" ·))]
  forM xs (register h t)
  pure ()

def auth (p k s : Bytes) (ctx : List Val) : m Unit := do
  let n := t.names
  if t.readCell != n.cell || n.error != n.rejection || p.length != 32 then h.invalid
  let fields := Val.dict [(.text "Symbol" n.publicKey,.bytes "Bytes" k),
    (.text "Symbol" n.signature,.bytes "Bytes" s)]
  h.enter n.auth [.bytes "Bytes" p,fields,.vector ctx]
  let resolve := eval h [(.arg n.payload,p),(.field n.argument n.publicKey,k),
    (.field n.argument n.signature,s)]
  let x ← resolve t.readIndex
  if !(← h.present (loc t x) x) then h.fail t.code
  h.verify (← resolve t.verifier) (← resolve t.message) (← resolve t.signature)
end CheckedMembership
