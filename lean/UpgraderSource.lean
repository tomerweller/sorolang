import CheckedAddress
import examples.openzeppelin.upgradeable.upgrader

namespace UpgraderSource
open Soro Soro_Upgrader
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def cell : CheckedBytes.Cell := ⟨"admin",2,"#Owner",.address⟩
def params : List (String × CheckedBytes.Ty) :=
  [("contract_address",.address),("operator",.address),("wasm_hash",.fixed 32)]
def send : List CheckedAddress.Stmt :=
  [.authRequired "admin" "OwnerNotSet" 2100,
   .callUnit "Target.upgrade" "contract_address" "wasm_hash" "operator"]
def reviewed : CheckedAddress.Program := ⟨[cell],[
  ⟨"__constructor",false,[("owner",.address)],.unit,[.write "admin" "owner"]⟩,
  ⟨"upgrade",false,params,.unit,send⟩,
  ⟨"upgrade_and_migrate",false,params ++ [("migration_data",.values)],.unit,
    send ++ [.invoke "result" "contract_address" "migrate" "migration_data",.checkUnit "result"]⟩]⟩

def enter (entry : String) (scope : List Val) : SoroM Unit :=
  modify fun s => {s with
    entry, scope, pending := [], active := if s.ancestors.isEmpty then [] else s.active}
def readOwner : SoroM (Option Address) :=
  storageRead ⟨2,"#Owner",[]⟩ (fun s => s.s_admin) false
    (some fun raw => match raw with | .text "Address" a => some a | _ => none)
def writeOwner (a : Address) : SoroM Unit := do
  storageWrite ⟨2,"#Owner",[]⟩ (some (.text "Address" a))
  modify fun s => {s with s_admin := some a}
def auth (a : Address) : SoroM Unit := do authorize a false (← get).scope
def child (t : Address) (bs : Bytes) (op : Address) : SoroM Unit := do
  ordinary (← dispatch "call:Target.upgrade" [.text "Address" t,.bytes "Bytes" bs,.text "Address" op]
    (fun s => s.hooks.call_Target_upgrade s.toHostState t bs op))
def dynamic (t : Address) (method : String) (vs : List Val) : SoroM Val := do
  ordinary (← dispatch "@invoke" [.text "Address" t,.text "Symbol" method,.vector vs]
    (fun s => s.hooks.host_invoke_Address_Symbol_Vec_Val_ s.toHostState t method vs))
def host : CheckedAddress.Host SoroM where
  enter := enter
  read c := if c = cell then readOwner else throw .decode
  write c a := if c = cell then writeOwner a else throw .decode
  auth := auth
  upgrade _ := throw .decode
  deploy _ _ _ := throw .decode
  trap := throw .trap
  invalid := throw .decode
  fail e n := if e = "OwnerNotSet" ∧ n = errorCode .err_OwnerNotSet then
    throw (.contract .err_OwnerNotSet) else throw .decode
  callUnit method t bs a := if method = "Target.upgrade" then child t bs a else throw .decode
  invoke := dynamic

def source (p : CheckedAddress.Program) (name : String) (args : List CheckedBytes.Input) :
    SoroM Nat := do
  let .unit ← CheckedAddress.invoke host p name args | throw .decode
  pure 2

theorem init_source (hp : p = reviewed) (a : Address) :
    source p "__constructor" [.address a] = (do entry___constructor a; pure 2) := by
  subst p
  simp [source,CheckedAddress.invoke,CheckedAddress.body,CheckedAddress.resolve,
    CheckedBytes.accepts,CheckedBytes.Input.val,reviewed,host,cell,enter,writeOwner,
    entry___constructor,f___constructor]

theorem upgrade_source (hp : p = reviewed) (t op : Address) (bs : Bytes) (size : bs.length = 32) :
    source p "upgrade" [.address t,.address op,.bytes bs] =
      (do entry_upgrade t op bs; pure 2) := by
  subst p
  simp [source,CheckedAddress.invoke,CheckedAddress.body,CheckedAddress.resolve,
    CheckedBytes.accepts,CheckedBytes.Input.val,reviewed,params,send,host,cell,enter,
    entry_upgrade,f_upgrade,size,errorCode]
  congr 1
  funext _
  apply congrArg (fun f => readOwner >>= f)
  funext old
  cases old with
  | none => rfl
  | some a => simp [readM,auth,child,List.lookup]

theorem both_source (hp : p = reviewed) (t op : Address) (bs : Bytes) (vs : List Val)
    (size : bs.length = 32) :
    source p "upgrade_and_migrate" [.address t,.address op,.bytes bs,.vector vs] =
      (do entry_upgrade_and_migrate t op bs vs; pure 2) := by
  subst p
  simp [source,CheckedAddress.invoke,CheckedAddress.body,CheckedAddress.resolve,
    CheckedBytes.accepts,CheckedBytes.Input.val,reviewed,params,send,host,cell,enter,
    entry_upgrade_and_migrate,f_upgrade_and_migrate,size,errorCode]
  congr 1
  funext _
  apply congrArg (fun f => readOwner >>= f)
  funext old
  cases old with
  | none => rfl
  | some a =>
    have receipt (v : Val) :
        (do let .unit ← (if v = Val.unit then pure CheckedAddress.Result.unit else
              (throw Failure.trap : SoroM CheckedAddress.Result)) | throw Failure.decode
            pure (2 : Nat)) =
          ((fun _ => (2 : Nat)) <$> (if v = Val.unit then pure () else
            (throw Failure.trap : SoroM Unit))) := by
      by_cases hv : v = Val.unit <;> simp only [hv,↓reduceIte] <;> rfl
    simp [readM,auth,child,dynamic,List.lookup,receipt]
end UpgraderSource
