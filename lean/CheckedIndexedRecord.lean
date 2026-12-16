import CheckedPair

namespace CheckedIndexedRecord
open CheckedPair (Schema Env)

inductive Word where
  | word (name : String)
  | lit (n : Nat)
  | field (record name : String)
  deriving DecidableEq

inductive Stmt where
  | greater (x y : Word) (err : String) (code : Nat)
  | write (cell : String) (index : Word) (ty : String) (value : Word) (enumName tag : String)
  | extend (cell : String) (index threshold renewal : Word)
  | emit (topic : String) (index data : Word)
  | delete (cell : String) (index : Word)
  | require (name cell : String) (index : Word) (err : String) (code : Nat)
  | cases (name field left : String) (x : Word) (right : String) (y : Word)
  deriving DecidableEq

structure Entry where
  name : String
  view : Bool
  params : List String
  returnsWord : Bool
  body : List Stmt
  deriving DecidableEq

structure Program where
  schema : Schema
  enumName : String
  first : String
  second : String
  exports : List Entry
  deriving DecidableEq

structure Host (m : Type → Type) (R : Type) where
  enter : String → List Int → m Unit
  read : Schema → Int → m (Option R)
  write : Schema → Int → Option R → m Unit
  extend : Schema → Int → Int → Int → m Unit
  emit : String → Int → Int → m Unit
  make : Int → Bool → R
  value : R → Int
  first : R → Bool
  fail : {α : Type} → String → Nat → m α
  invalid : {α : Type} → m α

variable {m : Type → Type} [Monad m] {R : Type} (h : Host m R) (p : Program)
  (env : Env) (rows : List (String × R))

def eval : Word → m Int
  | .lit n => if n < 2^32 then pure n else h.invalid
  | .word name => match env.lookup name with
    | none => h.invalid
    | some n => pure n
  | .field name field => do
    let some r := rows.lookup name | h.invalid
    if field = p.schema.first then pure (h.value r) else h.invalid

def body (word : Bool) : List (String × R) → List Stmt → m (Option Int)
  | _, [] => if word then h.invalid else pure none
  | rs, .greater x y err code :: rest => do
    if !decide ((← eval h p env rs x) > (← eval h p env rs y)) then h.fail err code
    body word rs rest
  | rs, .write cell i ty x en tag :: rest => do
    if cell != p.schema.cell || ty != p.schema.typeName || en != p.enumName ||
        (tag != p.first && tag != p.second) then h.invalid
    h.write p.schema (← eval h p env rs i) (some (h.make (← eval h p env rs x) (tag == p.first)))
    body word rs rest
  | rs, .extend cell i t r :: rest => do
    if cell != p.schema.cell then h.invalid
    h.extend p.schema (← eval h p env rs i) (← eval h p env rs t) (← eval h p env rs r)
    body word rs rest
  | rs, .delete cell i :: rest => do
    if cell != p.schema.cell then h.invalid
    h.write p.schema (← eval h p env rs i) none
    body word rs rest
  | rs, .emit topic i x :: rest => do
    h.emit topic (← eval h p env rs i) (← eval h p env rs x)
    body word rs rest
  | rs, .require name cell i err code :: rest => do
    if cell != p.schema.cell then h.invalid
    let some row ← h.read p.schema (← eval h p env rs i) | h.fail err code
    body word ((name,row)::rs) rest
  | rs, .cases name field left x right y :: rest => do
    if !word || !rest.isEmpty || field != p.schema.second then h.invalid
    let some r := rs.lookup name | h.invalid
    let tag := if h.first r then p.first else p.second
    if tag = left then return some (← eval h p env rs x)
    if tag = right then return some (← eval h p env rs y)
    h.invalid

def invoke (name : String) (args : List Int) : m (Option Int) := do
  let some e := p.exports.find? (fun e => e.name == name) | h.invalid
  if e.params.length != args.length then h.invalid
  h.enter name args
  body h p (e.params.zip args) e.returnsWord [] e.body
end CheckedIndexedRecord
