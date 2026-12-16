import WasmByteRequests
import SoroHost

namespace ByteStorage
open Soro WasmByteRequests WasmExecution

-- Adapter for a single stable byte-cell lookup. The host may fail before
-- returning the value, in which case no continuation is evaluated.
abbrev Action (ε σ : Type) := ExceptT ε (StateM σ)
def raw (a : Action ε σ α) (s : σ) := (ExceptT.run a).run s
def Valid (read : Action ε σ (Option Bytes)) (width : Nat) (s : σ) :=
  ∀ pk t, raw read s = (.ok (some pk),t) → pk.length = width

theorem after_read {read : Action ε σ (Option Bytes)} (st : σ) (valid : Valid read width st)
    (f g : Option Bytes → Action ε σ Nat)
    (no : f none = g none)
    (yes : ∀ pk, pk.length = width → f (some pk) = g (some pk)) :
    raw (read >>= f) st = raw (read >>= g) st := by
  unfold raw
  rw [ExceptT.run_bind,StateT.run_bind]
  conv => rhs; rw [ExceptT.run_bind,StateT.run_bind]
  cases he : (ExceptT.run read).run st with
  | mk result t =>
    cases result with
    | error _ => rfl
    | ok old =>
      change raw (f old) t = raw (g old) t
      cases old with
      | none => rw [no]
      | some pk => rw [yes pk (valid pk t he)]

abbrev Machine (ε σ : Type) := Runtime (Action ε σ) (Option Nat)
structure Objects where
  word : Bytes → Nat
  empty : Nat
  ownerKey : Nat

structure Common (h : Machine ε σ) (o : Objects) (key : Nat) (failure : ε) : Prop where
  trap : h.trap = throw failure
  size : ∀ bs, h.call lengthFn [o.word bs] none = pure (WasmExpr.pack bs.length,none)
  newVec : h.call vectorFn [] none = pure (o.empty,none)
  push : h.call pushFn [o.empty,key] none = pure (o.ownerKey,none)

theorem length_ok (c : Common h o key err) (bs : Bytes) (len : bs.length = n)
    (next : Trace) :
    play h (sized (o.word bs) n next) none = play h next none := by
  rw [sized,play,c.size]
  simp only [pure_bind,len,↓reduceIte]

theorem key_ok (c : Common h o key err) (k : Nat → Trace) :
    play h (.request vectorFn [] fun v => .request pushFn [v,key] k) none =
      play h (k o.ownerKey) none := by
  rw [play,c.newVec]
  simp only [pure_bind,play,c.push]
end ByteStorage
