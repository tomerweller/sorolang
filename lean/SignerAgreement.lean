import SignerFrames
import SignerSource
namespace SignerAgreement
open Soro Soro_OneOfN WasmExecution WasmByteRequests SignerFrames
open WasmVectorFold (countFn getItem verifyFn)
open WasmExpr (pack)
open SignerSource (Valid loc writes write present)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Machine := Runtime SoroM Unit
structure Objects where
  bytes : Bytes → Nat
  signers : List Bytes → Nat
  context : List Val → Nat
  record : Bytes → Bytes → Nat
  empty : Nat
  head : Nat
  cell : Bytes → Nat
  publicKey : Nat

structure Laws (h : Machine) (o : Objects) (data : WasmDecode.Bytes) : Prop where
  vectorTag : ∀ xs, o.signers xs &&& 255 = 75
  count : ∀ xs, xs.length < 2^32 → h.call countFn [o.signers xs] () = pure (pack xs.length,())
  get : ∀ xs i x, xs.length < 2^32 → xs[i]? = some x →
    h.call getItem [o.signers xs,pack i] () = pure (o.bytes x,())
  width : ∀ x, x.length = 32 ∨ x.length = 64 →
    h.call lengthFn [o.bytes x] () = pure (pack x.length,())
  empty : h.call vectorFn [] () = pure (o.empty,())
  head : h.call pushFn [o.empty,key] () = pure (o.head,())
  cell : ∀ x, h.call pushFn [o.head,o.bytes x] () = pure (o.cell x,())
  put : ∀ x, h.call putFn [o.cell x,2,2] () = (do write (loc x) x; pure (2,()))
  recordTag : ∀ k s, o.record k s &&& 255 = 76
  contextTag : ∀ ctx, o.context ctx &&& 255 = 75
  symbol : ∀ pos len, WasmMemory.slice data pos len = some (WasmDelegates.names "public_key") →
    h.call symbolFn [pos,len] () = pure (o.publicKey,())
  publicKey : ∀ k s, h.call fieldFn [o.record k s,o.publicKey] () = pure (o.bytes k,())
  signature : ∀ k s, h.call fieldFn [o.record k s,sig] () = pure (o.bytes s,())
  has : ∀ k, h.call hasFn [o.cell k,2] () = (do return ((← present (loc k) k).toNat,()))
  fail : h.call failFn [4294967299] () = throw (.contract .err_UnknownSigner)
  verify : ∀ k p s, k.length = 32 → p.length = 32 → s.length = 64 →
    h.call verifyFn [o.bytes k,o.bytes p,o.bytes s] () = (do SignerSource.verify k p s; pure (2,()))

theorem size_ok (c : Laws h o data) (x : Bytes) (n : Nat) (width : n = 32 ∨ n = 64)
    (size : x.length = n) (next : Trace) :
    play h (sized (o.bytes x) n next) () = play h next () := by
  rw [sized,play,c.width x (by rw [size]; exact width)]
  simp only [pure_bind,size,↓reduceIte]

theorem put_ok (c : Laws h o data) (x : Bytes) (next : Trace) :
    play h (register (o.bytes x) next) () = (do write (loc x) x; play h next ()) := by
  simp only [register,play,c.empty,c.head,c.cell,c.put,pure_bind,bind_assoc]

theorem fold_ok (c : Laws h o data) (xs pre : List Bytes)
    (bound : (pre ++ xs).length < 2^32) (valid : Valid xs) :
    play h (fold (o.signers (pre ++ xs)) xs.length pre.length) () =
      (do writes xs; pure 2) := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    have item : (pre ++ x::xs)[pre.length]? = some x := by
      rw [List.getElem?_append_right (by omega),Nat.sub_self]; rfl
    rw [List.length_cons,fold,play,c.get _ _ _ bound item]
    have next := ih (pre ++ [x]) (by simpa using bound) (fun y hy => valid y (by simp [hy]))
    simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at next
    simp only [pure_bind,size_ok c x 32 (by decide) (valid x (by simp)),put_ok c,next]
    simp [writes]

theorem init_ok (c : Laws h o data) (f : Nat) (xs : List Bytes)
    (bound : xs.length < 2^32) (valid : Valid xs) :
    play h (enterExport image ctor [o.signers xs] (f+xs.length*22+25)) () =
      (do f___constructor xs; pure 2) := by
  rw [start (f+xs.length*22+8),ite_eq_left (c.vectorTag xs),play,c.count xs bound]
  simp only [pure_bind,counted f xs.length _ bound,f___constructor,Soro_OneOfN.foldM,
    SignerSource.generated,bind_assoc]
  exact fold_ok c xs [] bound valid

theorem lookup_ok (c : Laws h o data) (p k s : Bytes)
    (hp : p.length = 32) (hk : k.length = 32) (hs : s.length = 64) :
    play h (lookup o.head (o.bytes k) (o.bytes p) (o.record k s)) () =
      (do let found ← present (loc k) k
          if !found then throw (.contract .err_UnknownSigner)
          SignerSource.verify k p s
          pure 2) := by
  simp only [lookup,play,c.cell,c.has,pure_bind,bind_assoc]
  apply congrArg (fun f => present (loc k) k >>= f)
  funext found
  cases found with
  | false =>
    change play h reject () = _
    rw [reject,play,c.fail]
    rfl
  | true =>
    simp [verify,play,c.signature,size_ok c s 64 (by decide) hs,c.verify k p s hk hp hs]

theorem auth_ok (c : Laws h o data)
    (slice : WasmMemory.slice data 4 (pack 10) = some (WasmDelegates.names "public_key"))
    (f : Nat) (p k s : Bytes) (ctx : List Val)
    (hp : p.length = 32) (hk : k.length = 32) (hs : s.length = 64) :
    play h (enterExport image auth [o.bytes p,o.record k s,o.context ctx] (f+52)) () =
      (do f___check_auth p ⟨k,s⟩ ctx; pure 2) := by
  rw [auth_run,size_ok c p 32 (by decide) hp,ite_eq_left (c.recordTag k s),
    ite_eq_left (c.contextTag ctx)]
  simp only [check,play,c.empty,c.head,c.symbol _ _ slice,c.publicKey,pure_bind,
    size_ok c k 32 (by decide) hk,lookup_ok c p k s hp hk hs]
  simp [present,SignerSource.verify,loc,f___check_auth]
  congr 1
  funext a
  split
  · rfl
  · simp only [← bind_pure_comp,bind_assoc]
end SignerAgreement
