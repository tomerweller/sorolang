import WasmOwner
import ByteStorage
import CheckedAddress
import examples.upgrade.old_contract

namespace OwnerAgreement
open Soro Soro_Old WasmExecution WasmOwner WasmByteRequests ByteStorage
open WasmAuthRequests (authFn)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def key := WasmExpr.shortSymbol "Admin"
def spec := WasmHost.metadata (WasmHost.Entry.spec
  ⟨ctor,[],true,[("admin".toUTF8.toList,.address)],.done,.unit⟩ ++ WasmHost.Entry.spec
  ⟨version,[],true,[],.done,.result (.num (.slot 0))⟩ ++ WasmHost.Entry.spec
  ⟨upgrade,[],true,[("new_wasm_hash".toUTF8.toList,.fixed 32)],.done,.unit⟩)
def cell : CheckedBytes.Cell := ⟨"owner",2,"#Admin",.address⟩
def reviewed : CheckedAddress.Program := ⟨[cell],[
  ⟨"__constructor",false,[("admin",.address)],false,[.write "owner" "admin"]⟩,
  ⟨"version",true,[],true,[.ret 1]⟩,
  ⟨"upgrade",false,[("new_wasm_hash",.fixed 32)],false,
    [.bindRequired "admin" "owner",.auth "admin",.upgrade "new_wasm_hash"]⟩]⟩

def enter (entry : String) (scope : List Val) : SoroM Unit :=
  modify fun s => {s with
    entry, scope, pending := [], active := if s.ancestors.isEmpty then [] else s.active}
def loc : Location := ⟨2,"#Admin",[]⟩
def readOwner : SoroM (Option Address) :=
  storageRead loc (fun s => s.s_owner) false
    (some fun raw => match raw with | .text "Address" a => some a | _ => none)
def writeOwner (a : Address) : SoroM Unit := do
  storageWrite loc (some (.text "Address" a))
  modify fun s => {s with s_owner := some a}
def auth (a : Address) : SoroM Unit := do authorize a false (← get).scope
def host : CheckedAddress.Host SoroM where
  enter := enter
  read c := if c = cell then readOwner else throw .decode
  write c a := if c = cell then writeOwner a else throw .decode
  auth := auth
  upgrade := upgradeCode
  trap := throw .trap
  invalid := throw .decode

def encode : Option Nat → Nat
  | none => 2
  | some n => WasmExpr.pack n
def source (p : CheckedAddress.Program) (name : String) (args : List CheckedBytes.Input) :
    SoroM Nat := do pure (encode (← CheckedAddress.invoke host p name args))

theorem init_source (hp : p = reviewed) (a : Address) :
    source p "__constructor" [.address a] = (do entry___constructor a; pure 2) := by
  subst p
  simp [source,CheckedAddress.invoke,CheckedAddress.body,CheckedAddress.resolve,
    CheckedBytes.accepts,CheckedBytes.Input.val,reviewed,host,cell,enter,writeOwner,loc,
    entry___constructor,f___constructor,encode]

theorem version_source (hp : p = reviewed) :
    source p "version" [] = (do let n ← entry_version; pure (WasmExpr.pack n.toNat)) := by
  subst p
  rfl

theorem upgrade_source (hp : p = reviewed) (bs : Bytes) (size : bs.length = 32) :
    source p "upgrade" [.bytes bs] = (do entry_upgrade bs; pure 2) := by
  subst p
  simp [source,CheckedAddress.invoke,CheckedAddress.body,CheckedAddress.resolve,
    CheckedBytes.accepts,CheckedBytes.Input.val,reviewed,host,cell,entry_upgrade,
    f_upgrade,enter,size]
  congr 1
  funext u
  apply congrArg (fun f => readOwner >>= f)
  funext old
  cases old with
  | none => rfl
  | some a =>
    have found : [("admin",CheckedBytes.Input.address a),("new_wasm_hash",.bytes bs)].lookup
        "new_wasm_hash" = some (.bytes bs) := rfl
    simp only [found,readM,auth,← bind_pure_comp,bind_assoc,pure_bind,encode]

structure Laws (h : Machine Failure State) (o : Objects) (addr : Address → Nat) : Prop
    extends Common h o key .trap where
  tag : ∀ a, addr a &&& 255 = 77
  put : ∀ a, h.call putFn [o.ownerKey,addr a,2] none = (do writeOwner a; pure (2,none))
  has : h.call hasFn [o.ownerKey,2] none =
    (do let old ← readOwner; pure (old.isSome.toNat,old.map addr))
  fetch : ∀ a, h.call getFn [o.ownerKey,2] (some (addr a)) = pure (addr a,none)
  authorize : ∀ a, h.call authFn [addr a] none = (do auth a; pure (2,none))
  install : ∀ bs, h.call upgradeFn [o.word bs] none = (do upgradeCode bs; pure (2,none))

theorem init_ok (c : Laws h o addr) (a : Address) :
    play h (invoke (image key 1) ctor [addr a]) none = (do f___constructor a; pure 2) := by
  rw [WasmOwner.constructor,ite_eq_left (c.tag a),store,withKey,key_ok c.toCommon,play,c.put]
  simp only [bind_assoc,pure_bind,play,writeOwner,loc,f___constructor]

theorem upgrade_ok (c : Laws h o addr) (bs : Bytes) (size : bs.length = 32) :
    play h (invoke (image key 1) upgrade [o.word bs]) none = (do f_upgrade bs; pure 2) := by
  rw [execution,replace,length_ok c.toCommon bs size,withKey,key_ok c.toCommon,required,play,c.has]
  simp only [bind_assoc,pure_bind,f_upgrade]
  apply congrArg (fun f => readOwner >>= f)
  funext old
  cases old with
  | none => exact c.trap
  | some a =>
    simp [play,c.fetch,c.tag,install,c.authorize,c.install,auth,readM,bind_assoc]
end OwnerAgreement
