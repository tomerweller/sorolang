import WasmMigration
import AddressStorage
import CheckedAddress
import examples.upgrade.new_contract

namespace MigrationAgreement
open Soro Soro_New WasmExecution WasmMigration WasmByteRequests ByteStorage AddressStorage
open WasmOwner (ctor version upgrade withKey install upgradeFn)
open WasmAuthRequests (authFn)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def oldKey := WasmExpr.shortSymbol "Admin"
def newKey := WasmExpr.shortSymbol "NewAdmin"
def spec := WasmHost.metadata (WasmHost.Entry.spec
  ⟨ctor,[],true,[("admin".toUTF8.toList,.address)],.done,.unit⟩ ++ WasmHost.Entry.spec
  ⟨version,[],true,[],.done,.result (.num (.slot 0))⟩ ++ WasmHost.Entry.spec
  ⟨extra,[],true,[],.done,.result (.num (.slot 0))⟩ ++ WasmHost.Entry.spec
  ⟨migrate,[],true,[],.done,.unit⟩ ++ WasmHost.Entry.spec
  ⟨upgrade,[],true,[("new_wasm_hash".toUTF8.toList,.fixed 32)],.done,.unit⟩)

def oldCell : CheckedBytes.Cell := ⟨"owner",2,"#Admin",.address⟩
def newCell : CheckedBytes.Cell := ⟨"next_owner",2,"#NewAdmin",.address⟩
def reviewed : CheckedAddress.Program := ⟨[newCell,oldCell],[
  ⟨"__constructor",false,[("admin",.address)],.unit,
    [.write "owner" "admin",.write "next_owner" "admin"]⟩,
  ⟨"version",true,[],.word,[.ret 2]⟩,
  ⟨"new_v2_fn",true,[],.word,[.ret 1010101]⟩,
  ⟨"handle_upgrade",false,[],.unit,[.bindRequired "admin" "owner",.auth "admin",
    .writeDefault "next_owner" "next_owner" "admin"]⟩,
  ⟨"upgrade",false,[("new_wasm_hash",.fixed 32)],.unit,
    [.bindRequired "admin" "next_owner",.auth "admin",.upgrade "new_wasm_hash"]⟩]⟩

def enter (entry : String) (scope : List Val) : SoroM Unit :=
  modify fun s => {s with
    entry, scope, pending := [], active := if s.ancestors.isEmpty then [] else s.active}
def load (c : CheckedBytes.Cell) : SoroM (Option Address) :=
  storageRead ⟨c.durability,c.key,[]⟩
    (fun s => if c = oldCell then s.s_owner else s.s_next_owner) false
    (some fun raw => match raw with | .text "Address" a => some a | _ => none)
def save (c : CheckedBytes.Cell) (a : Address) : SoroM Unit := do
  storageWrite ⟨c.durability,c.key,[]⟩ (some (.text "Address" a))
  if c = oldCell then modify fun s => {s with s_owner := some a}
  else modify fun s => {s with s_next_owner := some a}
def auth (a : Address) : SoroM Unit := do authorize a false (← get).scope
def host : CheckedAddress.Host SoroM where
  enter := enter
  read := load
  write := save
  auth := auth
  upgrade := upgradeCode
  deploy _ _ _ := throw .decode
  trap := throw .trap
  invalid := throw .decode

def encode : CheckedAddress.Result → SoroM Nat
  | .unit => pure 2
  | .word n => pure (WasmExpr.pack n)
  | .address _ => throw .decode
def source (p : CheckedAddress.Program) (name : String) (args : List CheckedBytes.Input) :
    SoroM Nat := CheckedAddress.invoke host p name args >>= encode

theorem init_source (hp : p = reviewed) (a : Address) :
    source p "__constructor" [.address a] = (do entry___constructor a; pure 2) := by
  subst p
  simp [source,CheckedAddress.invoke,CheckedAddress.body,CheckedAddress.resolve,
    CheckedBytes.accepts,CheckedBytes.Input.val,reviewed,host,oldCell,newCell,enter,save,
    entry___constructor,f___constructor,encode]

theorem constants_source (hp : p = reviewed) :
    source p "version" [] = (do let n ← entry_version; pure (WasmExpr.pack n.toNat)) ∧
    source p "new_v2_fn" [] = (do let n ← entry_new_v2_fn; pure (WasmExpr.pack n.toNat)) := by
  subst p
  exact ⟨rfl,rfl⟩

theorem upgrade_source (hp : p = reviewed) (bs : Bytes) (size : bs.length = 32) :
    source p "upgrade" [.bytes bs] = (do entry_upgrade bs; pure 2) := by
  subst p
  simp [source,CheckedAddress.invoke,CheckedAddress.body,CheckedAddress.resolve,
    CheckedBytes.accepts,CheckedBytes.Input.val,reviewed,host,oldCell,newCell,entry_upgrade,
    f_upgrade,enter,size]
  congr 1
  funext u
  apply congrArg (fun f => load newCell >>= f)
  funext old
  cases old with
  | none => rfl
  | some a =>
    have found : [("admin",CheckedBytes.Input.address a),("new_wasm_hash",.bytes bs)].lookup
        "new_wasm_hash" = some (.bytes bs) := rfl
    simp only [found,readM,auth,← bind_pure_comp,bind_assoc,pure_bind,encode]

theorem migrate_source (hp : p = reviewed) :
    source p "handle_upgrade" [] = (do entry_handle_upgrade; pure 2) := by
  subst p
  simp [source,CheckedAddress.invoke,CheckedAddress.body,CheckedAddress.resolve,
    reviewed,host,oldCell,newCell,entry_handle_upgrade,f_handle_upgrade,enter]
  congr 1
  funext u
  apply congrArg (fun f => load oldCell >>= f)
  funext old
  cases old with
  | none => rfl
  | some a =>
    simp only [readM,auth,← bind_pure_comp,
      bind_assoc,pure_bind,encode]
    congr 1
    funext st
    congr 1
    funext _
    apply congrArg (fun f => load newCell >>= f)
    funext next
    cases next <;> simp [save,oldCell]

structure Laws (h : Machine Failure State) (old new : Objects) (addr : Address → Nat) : Prop where
  first : CellLaws h old addr oldKey .trap (load oldCell) (save oldCell)
  second : CellLaws h new addr newKey .trap (load newCell) (save newCell)
  authorize : ∀ a, h.call authFn [addr a] none = (do auth a; pure (2,none))
  install : ∀ bs, h.call upgradeFn [new.word bs] none = (do upgradeCode bs; pure (2,none))

theorem init_ok (c : Laws h old new addr) (a : Address) :
    play h (invoke (image oldKey newKey) ctor [addr a]) none = (do f___constructor a; pure 2) := by
  rw [init_run,ite_eq_left (c.first.tag a),both,withKey,key_ok c.first.toCommon,play,c.first.put]
  simp only [bind_assoc,pure_bind,WasmOwner.store,withKey,key_ok c.second.toCommon]
  simp only [play,c.second.put,bind_assoc,pure_bind]
  simp [save,oldCell,newCell,f___constructor]

theorem upgrade_ok (c : Laws h old new addr) (bs : Bytes) (size : bs.length = 32) :
    play h (invoke (image oldKey newKey) upgrade [new.word bs]) none = (do f_upgrade bs; pure 2) := by
  rw [upgrade_run,WasmMigration.change,length_ok c.second.toCommon bs size,read_ok c.second]
  simp only [bind_assoc,pure_bind,f_upgrade]
  apply congrArg (fun f => load newCell >>= f)
  funext current
  cases current with
  | none => exact c.second.trap
  | some a => simp [play,install,c.authorize,c.install,auth,readM]

theorem carry_ok (c : Laws h old new addr) (a : Address) :
    play h (carry newKey (addr a)) none = (do
      auth a
      let next ← load newCell
      save newCell (next.getD a)
      pure 2) := by
  rw [carry,play,c.authorize]
  simp only [bind_assoc,pure_bind,withKey,key_ok c.second.toCommon,read_ok c.second]
  congr 1
  funext _
  apply congrArg (fun f => load newCell >>= f)
  funext next
  cases next <;> simp [WasmMigration.put,play,c.second.put]

theorem migrate_ok (c : Laws h old new addr) :
    play h (invoke (image oldKey newKey) migrate []) none = (do f_handle_upgrade; pure 2) := by
  rw [migrate_run,read_ok c.first]
  simp only [bind_assoc,pure_bind,f_handle_upgrade]
  apply congrArg (fun f => load oldCell >>= f)
  funext current
  cases current with
  | none => exact c.first.trap
  | some a =>
    simp only [carry_ok c,auth,readM,bind_assoc,pure_bind]
    congr 1
    funext st
    congr 1
    funext _
    apply congrArg (fun f => load newCell >>= f)
    funext next
    cases next <;> simp [save,oldCell,newCell]
end MigrationAgreement
