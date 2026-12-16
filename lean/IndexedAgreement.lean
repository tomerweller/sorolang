import IndexedSource
import WasmIndexed
import WasmHost
import ByteStorage

namespace IndexedAgreement
open Soro Soro_Tallies WasmExecution WasmIndexed WasmByteRequests IndexedSource
open WasmExpr (pack U)
open WasmAuthRequests (authFn)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def key := WasmExpr.shortSymbol "Counter"
def spec := WasmHost.metadata (WasmHost.Entry.spec
  ⟨getter,[],true,[("user".toUTF8.toList,.address)],.done,.result (.num (.slot 0))⟩ ++
  WasmHost.Entry.spec ⟨setter,[],true,[("user".toUTF8.toList,.address),
    ("value".toUTF8.toList,.u32)],.done,.result (.num (.slot 0))⟩)

abbrev Machine := ByteStorage.Machine Failure State
structure Objects where
  address : Nat
  empty : Nat
  prefixWord : Nat
  indexed : Nat

-- The logical read is performed once. A present value is cached for
-- the get request, and is not a second observable read.
structure Laws (h : Machine) (o : Objects) (a : Address) (fetch : SoroM (Option U)) : Prop where
  tag : o.address &&& 255 = 77
  empty : h.call vectorFn [] none = pure (o.empty,none)
  first : h.call pushFn [o.empty,key] none = pure (o.prefixWord,none)
  second : h.call pushFn [o.prefixWord,o.address] none = pure (o.indexed,none)
  typed : readTotal a = (do let v ← fetch; pure (v.map fun x => (x.val : Int)))
  has : h.call hasFn [o.indexed,1] none =
    (do let v ← fetch; pure (v.isSome.toNat,v.map fun x => pack x.val))
  get : ∀ x : U, h.call getFn [o.indexed,1] (some (pack x.val)) = pure (pack x.val,none)
  authorize : h.call authFn [o.address] none = (do auth a; pure (2,none))
  put : ∀ n : Nat, n < 2^32 → h.call putFn [o.indexed,pack n,1] none =
    (do writeTotal a n; pure (2,none))
  overflow : h.trap = throw .arithmetic

variable {fetch : SoroM (Option U)}

theorem key_ok (c : Laws h o a fetch) (k : Nat → Trace) :
    play h (withKey key o.address k) none = play h (k o.indexed) none := by
  rw [withKey,play,c.empty]
  simp only [pure_bind,play,c.first,c.second]

theorem load_ok (c : Laws h o a fetch) (next : Nat → Trace) :
    play h (load key 0 o.address next) none =
      (do let v ← fetch; play h (next (pack (v.getD 0).val)) none) := by
  rw [load,key_ok c,play,c.has]
  simp only [bind_assoc,pure_bind]
  apply congrArg (fun f => fetch >>= f)
  funext v
  cases v with
  | none => rfl
  | some x =>
    have tag : pack x.val % 2^32 = 4 := by unfold pack; omega
    simp [play,c.get,tag]

theorem total_ok (c : Laws h o a fetch) :
    f_total a = (do let v ← fetch; pure ((v.getD 0).val : Int)) := by
  simp only [f_total,bind_pure]
  change (do readM (← readTotal a) (pure 0)) = _
  rw [c.typed]
  simp only [bind_assoc,pure_bind]
  apply congrArg (fun f => fetch >>= f)
  funext v
  cases v <;> rfl

theorem add_ok (c : Laws h o a fetch) (n x : U) :
    play h (add key o.address n.val (pack x.val)) none = (do
      let z ← checked 32 false ((x.val : Int)+n.val)
      writeTotal a z
      pure (pack z.toNat)) := by
  rw [add_pack]
  by_cases ok : x.val+n.val < 2^32
  · have validSum : inRange 32 false ((x.val : Int)+n.val) = true := by simp [inRange]; omega
    rw [ite_eq_left ok,save,key_ok c,play,c.put _ ok]
    simp [checked,validSum,play]
    rw [show ((x.val : Int)+n.val).toNat = x.val+n.val by omega]
  · have invalid : inRange 32 false ((x.val : Int)+n.val) = false := by simp [inRange]; omega
    simp [ok,checked,invalid,play,c.overflow]

theorem getter_ok (c : Laws h o a fetch) (fuel : Nat) :
    play h (enterExport (image key 0) getter [o.address] (fuel+26)) none =
      (do let z ← f_total a; pure (pack z.toNat)) := by
  rw [total_run _ _ _ _ c.tag,load_ok c,total_ok c]
  simp [play]

theorem increment_ok (c : Laws h o a fetch) (n : U) (fuel : Nat) :
    play h (enterExport (image key 0) setter [o.address,pack n.val] (fuel+43)) none =
      (do let z ← f_increment a n.val; pure (pack z.toNat)) := by
  rw [increment_run _ _ _ _ _ c.tag,increment,play,c.authorize]
  simp only [bind_assoc,pure_bind,load_ok c,add_ok c,f_increment,total_ok c,auth,writeTotal,loc]
end IndexedAgreement
