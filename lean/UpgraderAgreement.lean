import WasmUpgrader
import AddressStorage
import UpgraderSource

namespace UpgraderAgreement
open Soro Soro_Upgrader UpgraderSource WasmUpgrader WasmExecution WasmByteRequests ByteStorage
open WasmOwner (ctor upgrade store withKey)
open WasmAuthRequests (authFn)
open WasmExpr (shortSymbol)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def key := shortSymbol "Owner"
def spec := WasmHost.contractMeta [
  ⟨ctor,[],true,[("owner".toUTF8.toList,.address)],.done,.unit⟩,
  ⟨upgrade,[],true,[("contract_address".toUTF8.toList,.address),
    ("operator".toUTF8.toList,.address),("wasm_hash".toUTF8.toList,.fixed 32)],.done,.unit⟩,
  ⟨both,[],true,[("contract_address".toUTF8.toList,.address),
    ("operator".toUTF8.toList,.address),("wasm_hash".toUTF8.toList,.fixed 32),
    ("migration_data".toUTF8.toList,.values)],.done,.unit⟩]
  [("OwnerNotSet".toUTF8.toList,2100)] []

structure Handles extends Objects where
  addr : Address → Nat
  singleton : Bytes → Nat
  pair : Bytes → Address → Nat
  vector : List Val → Nat
  result : Val → Nat

structure Laws (h : Machine Failure State) (o : Handles) : Prop
    extends AddressStorage.CellLaws h o.toObjects o.addr key .trap readOwner writeOwner where
  absent : h.call failFn [err 2100] none = throw (.contract .err_OwnerNotSet)
  authorize : ∀ a, h.call authFn [o.addr a] none = (do auth a; pure (2,none))
  first : ∀ bs, h.call pushFn [o.empty,o.word bs] none = pure (o.singleton bs,none)
  second : ∀ bs op, h.call pushFn [o.singleton bs,o.addr op] none = pure (o.pair bs op,none)
  upgrade : ∀ t bs op, h.call callFn [o.addr t,shortSymbol "upgrade",o.pair bs op] none =
    (do child t bs op; pure (2,none))
  data : ∀ vs, o.vector vs &&& 255 = 75
  invoke : ∀ t vs, h.call callFn [o.addr t,shortSymbol "migrate",o.vector vs] none =
    (do return (o.result (← dynamic t "migrate" vs),none))
  immediate : ∀ v, o.result v &&& 64 = 0 → (o.result v = 2 ↔ v = .unit)
  object : ∀ v, o.result v &&& 64 ≠ 0 →
    ∃ r, h.call compareFn [o.result v,2] none = pure (r,none) ∧ (r = 0 ↔ v = .unit)

theorem init_ok (c : Laws h o) (a : Address) :
    play h (invoke (image key 2100) ctor [o.addr a]) none = (do f___constructor a; pure 2) := by
  rw [WasmUpgrader.constructor,ite_eq_left (c.tag a),store,withKey,key_ok c.toCommon,play,c.put]
  simp only [bind_assoc,pure_bind,play,writeOwner,f___constructor]

theorem check_ok (c : Laws h o) (v : Val) :
    play h (check (o.result v)) none = (if v = .unit then pure 2 else throw .trap : SoroM Nat) := by
  by_cases small : o.result v &&& 64 = 0
  · simp only [check,small,↓reduceIte,c.immediate v small]
    split <;> simp [play,c.trap]
  · obtain ⟨r,call,eq⟩ := c.object v small
    simp only [check,small,↓reduceIte,play,call,pure_bind,eq]
    split <;> simp [play,c.trap]

def receipt (t : Address) (vs : List Val) : SoroM Nat := do
  let v ← dynamic t "migrate" vs
  if v = .unit then pure 2 else throw .trap

theorem migrate_ok (c : Laws h o) (t : Address) (vs : List Val) :
    play h (migrate (o.addr t) (o.vector vs)) none = receipt t vs := by
  simp only [migrate,play,c.invoke,bind_assoc,pure_bind,check_ok c,receipt]

def authorized (t op : Address) (bs : Bytes) (next : SoroM Nat) : SoroM Nat := do
  let some a ← readOwner | throw (.contract .err_OwnerNotSet)
  auth a
  child t bs op
  next

theorem route_ok (c : Laws h o) (t op : Address) (bs : Bytes) (next : Trace) :
    play h (route key 2100 (o.addr t) (o.addr op) (o.word bs) next) none =
      authorized t op bs (play h next none) := by
  rw [route,AddressStorage.read_ok c.toCellLaws,authorized]
  apply congrArg (fun f => readOwner >>= f)
  funext old
  cases old with
  | none =>
    change play h (missing 2100) none = _
    rw [missing,play,c.absent]
    rfl
  | some a =>
    simp only [forward,play,c.authorize,c.newVec,c.first,c.second,c.upgrade,
      bind_assoc,pure_bind,↓reduceIte]

theorem upgrade_ok (c : Laws h o) (t op : Address) (bs : Bytes) (size : bs.length = 32) :
    play h (invoke (image key 2100) upgrade [o.addr t,o.addr op,o.word bs]) none =
      (do f_upgrade t op bs; pure 2) := by
  simp only [upgrade_run,guards,c.tag,↓reduceIte,length_ok c.toCommon bs size,route_ok c,play]
  simp only [authorized,f_upgrade,bind_assoc,pure_bind]
  apply congrArg (fun f => readOwner >>= f)
  funext old
  cases old with
  | none => rfl
  | some a => simp [readM,auth,child]

theorem both_ok (c : Laws h o) (t op : Address) (bs : Bytes) (vs : List Val)
    (size : bs.length = 32) :
    play h (invoke (image key 2100) both [o.addr t,o.addr op,o.word bs,o.vector vs]) none =
      (do f_upgrade_and_migrate t op bs vs; pure 2) := by
  simp only [both_run,guards,c.tag,c.data,↓reduceIte,length_ok c.toCommon bs size,
    route_ok c,migrate_ok c]
  simp only [authorized,f_upgrade_and_migrate,bind_assoc]
  apply congrArg (fun f => readOwner >>= f)
  funext old
  cases old with
  | none => rfl
  | some a =>
    have test (v : Val) : ((fun _ => (2 : Nat)) <$> (if v = Val.unit then pure () else
        (throw Failure.trap : SoroM Unit))) = (if v = Val.unit then pure 2 else throw .trap) := by
      by_cases hv : v = Val.unit <;> simp only [hv,↓reduceIte] <;> rfl
    simp [readM,auth,child,receipt,dynamic,test]
end UpgraderAgreement
