import SoroHost

namespace CheckedDispatch
open Soro

-- Direct ordinary calls returning a u32, with an address followed by
-- any number of u32 parameters. Argument selection is by source name.
structure Entry where
  name : String
  view : Bool
  address : String
  params : List String
  method : String
  target : String
  args : List String
  deriving DecidableEq

structure Host (m : Type → Type) where
  enter : String → List Val → m Unit
  call : String → Address → List Int → m Int
  invalid : m Int

def invoke {m : Type → Type} [Monad m] (h : Host m) (e : Entry)
    (name : String) (a : Address) (xs : List Int) : m Int := do
  if e.name != name || e.address != e.target || e.params.length != xs.length ||
      !xs.all (inRange 32 false) then return ← h.invalid
  let env := e.params.zip xs
  let some args := e.args.mapM (fun n => env.lookup n) | h.invalid
  h.enter name (.text "Address" a :: xs.map (.number "u32" ·))
  h.call e.method a args
end CheckedDispatch
