import PairSource
import WasmPair
import WasmRecord

namespace PairAgreement
open Soro Soro_Custom PairSource WasmExecution WasmPair WasmByteRequests
open WasmExpr (pack U shortSymbol)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def layout : Layout := ⟨shortSymbol schema.key,shortSymbol schema.first,shortSymbol schema.second,
  "get_state".toUTF8.toList,"increment".toUTF8.toList⟩
def spec := WasmRecord.spec ⟨schema.typeName.toUTF8.toList,schema.first,schema.second,
  ⟨schema.key,schema.durability,false,false⟩,layout.getter,layout.setter,"incr".toUTF8.toList⟩
theorem distinct : layout.setter ≠ layout.getter := by decide +kernel

abbrev Machine := Runtime SoroM (Option Nat)
abbrev Pair := U × U
def record (v : Pair) : R_State := ⟨v.1.val,v.2.val⟩
structure Objects where
  empty : Nat
  first : Int → Nat
  map : R_State → Nat

structure Laws (h : Machine) (o : Objects) (typed : SoroM (Option Pair)) : Prop where
  stable : readState = (do let v ← typed; pure (v.map record))
  has : h.call hasFn [layout.key,2] none =
    (do let v ← typed; pure (v.isSome.toNat,v.map fun x => o.map (record x)))
  get : ∀ v, h.call getFn [layout.key,2] (some (o.map (record v))) = pure (o.map (record v),none)
  tag : ∀ v, o.map (record v) &&& 255 = 76
  empty : h.call emptyMap [] none = pure (o.empty,none)
  first : ∀ x : U, h.call insert [o.empty,layout.first,pack x.val] none = pure (o.first x.val,none)
  second : ∀ x y : U, h.call insert [o.first x.val,layout.second,pack y.val] none =
    pure (o.map (record (x,y)),none)
  field : ∀ v : Pair, h.call lookup [o.map (record v),layout.first] none = pure (pack v.1.val,none)
  write : ∀ v, h.call putFn [layout.key,o.map (record v),2] none =
    (do writeState (record v); pure (2,none))
  overflow : h.trap = throw .arithmetic

variable {typed : SoroM (Option Pair)}
theorem make_ok (c : Laws h o typed) (x y : U) (k : Nat → Trace) :
    play h (make layout (pack x.val) (pack y.val) k) none =
      play h (k (o.map (record (x,y)))) none := by
  simp only [make,play,c.empty,pure_bind,c.first,c.second]

theorem load_ok (c : Laws h o typed) (k : Nat → Trace) :
    play h (load layout k) none =
      (do let v ← typed; play h (k (o.map (record (v.getD (0,0))))) none) := by
  rw [load,play,c.has]
  simp only [bind_assoc,pure_bind]
  apply congrArg (fun f => typed >>= f)
  funext v
  cases v with
  | none => exact make_ok c 0 0 k
  | some x => simp [play,c.get,c.tag]

theorem read_ok (c : Laws h o typed) :
    f_get_state = (do let v ← typed; pure (record (v.getD (0,0)))) := by
  simp only [f_get_state,bind_pure]
  change (do readM (← readState) (pure ⟨0,0⟩)) = _
  rw [c.stable]
  simp only [bind_assoc,pure_bind]
  apply congrArg (fun f => typed >>= f)
  funext v
  cases v <;> rfl

theorem change_ok (c : Laws h o typed) (n : U) (v : Pair) :
    play h (changeField layout n.val (o.map (record v))) none = (do
      let z ← checked 32 false ((record v).f_count + n.val)
      writeState ⟨z,n.val⟩
      pure (pack z.toNat)) := by
  have tag : pack v.1.val % 2^32 = 4 := by unfold pack; omega
  have bound : v.1.val+n.val < 2^64 := by omega
  rw [changeField,play,c.field]
  simp only [pure_bind,tag,↓reduceIte,bump,WasmExpr.unpack,Nat.mod_eq_of_lt bound,record]
  by_cases ok : v.1.val+n.val < 2^32
  · let z : U := ⟨v.1.val+n.val,ok⟩
    have good : inRange 32 false ((v.1.val : Int)+n.val) = true := by simp [inRange]; omega
    have eq : (z.val : Int) = (v.1.val : Int)+n.val := by simp [z]
    simp only [show ¬ v.1.val+n.val > 4294967295 by omega,↓reduceIte,
      WasmExpr.retag _ (by omega : v.1.val+n.val ≤ 4294967295),save]
    rw [make_ok c z n,play,c.write]
    simp [checked,good,play,record,eq]
    <;> rw [show ((v.1.val : Int)+n.val).toNat = v.1.val+n.val by omega]
  · have bad : inRange 32 false ((v.1.val : Int)+n.val) = false := by simp [inRange]; omega
    simp [show v.1.val+n.val > 4294967295 by omega,play,c.overflow,checked,bad]

theorem getter_ok (c : Laws h o typed) (fuel : Nat) :
    play h (enterExport (image layout) layout.getter [] (fuel+17)) none =
      (do return o.map (← f_get_state)) := by
  rw [getter_run,load_ok c,read_ok c]
  simp [play]

theorem increment_ok (c : Laws h o typed) (n : U) (fuel : Nat) :
    play h (enterExport (image layout) layout.setter [pack n.val] (fuel+43)) none =
      (do let z ← f_increment n.val; pure (pack z.toNat)) := by
  rw [setter_run _ distinct,load_ok c,f_increment,read_ok c]
  simp only [change_ok c,writeState,bind_assoc,pure_bind]
end PairAgreement
