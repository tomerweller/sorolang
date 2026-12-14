import Proofs.Execution

namespace Soro.Proof
abbrev Cells := Address → Location → Option Val

-- A view is an observation, not a replacement for storageRead: expiry,
-- archival and malformed encodings still have to be checked by execution.
structure View (κ α : Type) where
  key : κ → Location
  unique : ∀ a b, key a = key b → a = b
  decode : Val → Option α
  defaultValue : α

def View.read (v : View κ α) (c : Cells) (t : Address) (k : κ) :=
  ((c t (v.key k)).bind v.decode).getD v.defaultValue

def write (c : Cells) (t : Address) (loc : Location) (raw : Option Val) : Cells :=
  fun a k => if a == t && k == loc then raw else c a k

theorem View.disjoint (v : View κ α) (c : Cells) (t a : Address) (loc : Location)
    (raw : Option Val) (k : κ) (h : a ≠ t ∨ v.key k ≠ loc) :
    v.read (write c t loc raw) a k = v.read c a k := by
  rcases h with h | h <;> simp [read,write,h]

theorem View.read_write [DecidableEq κ] (v : View κ α) (c : Cells) (t : Address)
    (k : κ) (raw : Val) (x : α) (ok : v.decode raw = some x) (a : Address) (j : κ) :
    v.read (write c t (v.key k) (some raw)) a j =
      if a = t ∧ j = k then x else v.read c a j := by
  split
  · next h => simp [read,write,h.1,h.2,ok]
  · next h => apply disjoint; grind [View.unique]

-- Relate a generated typed field to its linked representation pointwise.
def View.represents (v : View κ α) (c : Cells) (t : Address) (field : κ → α) :=
  ∀ j, v.read c t j = field j

theorem View.update [DecidableEq κ] {v : View κ α} {c : Cells} {t : Address}
    {field : κ → α} (h : v.represents c t field) (k : κ) {raw : Val} {x : α}
    (ok : v.decode raw = some x) :
    v.represents (write c t (v.key k) (some raw)) t (fun j => if j = k then x else field j) := by
  intro j
  simp [v.read_write c t k raw x ok,h j]
end Soro.Proof
