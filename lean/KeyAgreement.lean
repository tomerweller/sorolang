import WasmVectorFold
import KeySource

namespace KeyAgreement
open Soro Soro_Ed25519Verifier WasmExecution WasmVectorFold WasmByteRequests
open WasmExpr (pack)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def spec := WasmKeyFold.spec ⟨verify,canonical,batch,"signature_payload".toUTF8.toList,
  "key_data".toUTF8.toList,"sig_data".toUTF8.toList,"key_data".toUTF8.toList,
  "keys_data".toUTF8.toList⟩

abbrev Machine := Runtime SoroM Unit
structure Objects where
  bytes : Bytes → Nat
  vector : List Bytes → Nat

structure Laws (h : Machine) (o : Objects) : Prop where
  byteTag : ∀ p, o.bytes p &&& 255 = 72
  width : ∀ k, k.length = 32 ∨ k.length = 64 →
    h.call lengthFn [o.bytes k] () = pure (pack k.length,())
  verify : ∀ k p s, k.length = 32 → s.length = 64 →
    h.call verifyFn [o.bytes k,o.bytes p,o.bytes s] () = (do KeySource.signature k p s; pure (2,()))
  vectorTag : ∀ xs, o.vector xs &&& 255 = 75
  empty : h.call vectorFn [] () = pure (o.vector [],())
  count : ∀ xs, xs.length < 2^32 → h.call countFn [o.vector xs] () = pure (pack xs.length,())
  get : ∀ xs i x, xs.length < 2^32 → xs[i]? = some x →
    h.call getItem [o.vector xs,pack i] () = pure (o.bytes x,())
  push : ∀ acc x, acc.length + 1 < 2^32 → x.length = 32 →
    h.call pushFn [o.vector acc,o.bytes x] () = pure (o.vector (acc ++ [x]),())

theorem size_ok (c : Laws h o) (x : Bytes) (n : Nat) (width : n = 32 ∨ n = 64)
    (size : x.length = n) (next : Trace) :
    play h (sized (o.bytes x) n next) () = play h next () := by
  rw [sized,play,c.width x (by rw [size]; exact width)]
  simp only [pure_bind,size,↓reduceIte]

theorem verify_ok (c : Laws h o) (fuel : Nat) (p k s : Bytes)
    (hk : k.length = 32) (hs : s.length = 64) :
    play h (enterExport image verify [o.bytes p,o.bytes k,o.bytes s] (fuel+23)) () =
      (do let b ← f_verify p k s; pure b.toNat) := by
  rw [verify_run,signature,ite_eq_left (c.byteTag p),size_ok c k 32 (by decide) hk,
    size_ok c s 64 (by decide) hs,play,c.verify k p s hk hs]
  simp [play,KeySource.signature,f_verify]

theorem canonical_ok (c : Laws h o) (fuel : Nat) (k : Bytes) (hk : k.length = 32) :
    play h (enterExport image canonical [o.bytes k] (fuel+7)) () =
      (do return o.bytes (← f_canonicalize_key k)) := by
  rw [canonical_run,size_ok c k 32 (by decide) hk]
  simp [play,f_canonicalize_key]

-- acc is the prefix already visited. The cursor points to the first item
-- of the remaining suffix, including when that suffix is empty.
theorem fold_ok (c : Laws h o) (xs acc : List Bytes)
    (bound : (acc ++ xs).length < 2^32) (valid : KeySource.Valid xs) :
    play h (fold (o.vector (acc ++ xs)) xs.length acc.length (o.vector acc)) () =
      pure (o.vector (acc ++ xs)) := by
  induction xs generalizing acc with
  | nil => simp [fold,play]
  | cons x xs ih =>
    have hx := valid x (by simp)
    have item : (acc ++ x::xs)[acc.length]? = some x := by
      rw [List.getElem?_append_right (by omega),Nat.sub_self]; rfl
    have room : acc.length + 1 < 2^32 := by simp at bound; omega
    rw [List.length_cons,fold,play,c.get _ _ _ bound item]
    simp only [pure_bind,size_ok c x 32 (by decide) hx,play,c.push acc x room hx]
    have next := ih (acc ++ [x]) (by simpa using bound) (fun y hy => valid y (by simp [hy]))
    simpa using next

theorem batch_ok (c : Laws h o) (fuel : Nat) (xs : List Bytes)
    (bound : xs.length < 2^32) (valid : KeySource.Valid xs) :
    play h (enterExport image batch [o.vector xs] (fuel+xs.length*22+23)) () =
      (do return o.vector (← f_batch_canonicalize_key xs)) := by
  rw [start (fuel+xs.length*22+6),ite_eq_left (c.vectorTag xs),play,c.empty]
  simp only [pure_bind,play,c.count xs bound,counted fuel xs.length _ _ bound,
    f_batch_canonicalize_key,Soro_Ed25519Verifier.foldM,KeySource.generated,List.nil_append]
  exact fold_ok c xs [] bound valid
end KeyAgreement
