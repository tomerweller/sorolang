import WasmAddressRead
import ByteStorage

namespace AddressStorage
open Soro WasmExecution WasmByteRequests ByteStorage

structure Direct (h : Machine ε σ) (addr : Address → Nat)
    (key : Nat) (load : Action ε σ (Option Address))
    (save : Address → Action ε σ Unit) : Prop where
  tag : ∀ a, addr a &&& 255 = 77
  put : ∀ a, h.call putFn [key,addr a,2] none = (do save a; pure (2,none))
  has : h.call hasFn [key,2] none =
    (do let old ← load; pure (old.isSome.toNat,old.map addr))
  fetch : ∀ a, h.call getFn [key,2] (some (addr a)) = pure (addr a,none)

structure CellLaws (h : Machine ε σ) (o : Objects) (addr : Address → Nat)
    (key : Nat) (err : ε) (load : Action ε σ (Option Address))
    (save : Address → Action ε σ Unit) : Prop extends Common h o key err,
      Direct h addr o.ownerKey load save

theorem direct_ok (c : Direct h addr key load save) (no : Trace) (yes : Nat → Trace) :
    play h (WasmAddressRead.direct key no yes) none =
      (do let value ← load
          play h (match value with | none => no | some a => yes (addr a)) none) := by
  rw [WasmAddressRead.direct,play,c.has]
  simp only [bind_assoc,pure_bind]
  apply congrArg (fun f => load >>= f)
  funext old
  cases old with
  | none => rfl
  | some a => simp [play,c.fetch,c.tag]

theorem read_ok (c : CellLaws h o addr key err load save) (no : Trace) (yes : Nat → Trace) :
    play h (WasmAddressRead.read key no yes) none =
      (do let value ← load
          play h (match value with | none => no | some a => yes (addr a)) none) := by
  rw [WasmAddressRead.read,WasmOwner.withKey,key_ok c.toCommon,direct_ok c.toDirect]
end AddressStorage
