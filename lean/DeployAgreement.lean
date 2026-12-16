import CheckedAddress
import AddressStorage
import WasmDeploy
import examples.deployer.deployer

namespace DeployAgreement
open Soro Soro_Deployer WasmExecution WasmDeploy WasmByteRequests ByteStorage
open WasmOwner (ctor)
open WasmAuthRequests (authFn)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def key := WasmExpr.shortSymbol "admin"
def spec := WasmHost.metadata (WasmHost.Entry.spec
  ⟨ctor,[],true,[("admin".toUTF8.toList,.address)],.done,.unit⟩ ++ WasmHost.Entry.spec
  ⟨name,[],true,[("wasm_hash".toUTF8.toList,.fixed 32),("salt".toUTF8.toList,.fixed 32),
    ("constructor_args".toUTF8.toList,.values)],.done,.deploy 0 1⟩)

def cell : CheckedBytes.Cell := ⟨"owner",2,"admin",.address⟩
def reviewed : CheckedAddress.Program := ⟨[cell],[
  ⟨"__constructor",false,[("admin",.address)],.unit,[.write "owner" "admin"]⟩,
  ⟨"deploy",false,[("wasm_hash",.fixed 32),("salt",.fixed 32),("constructor_args",.values)],
    .address,[.bindRequired "admin" "owner",.auth "admin",
      .deploy "wasm_hash" "salt" "constructor_args"]⟩]⟩

def enter (entry : String) (scope : List Val) : SoroM Unit :=
  modify fun s => {s with
    entry, scope, pending := [], active := if s.ancestors.isEmpty then [] else s.active}
def readOwner : SoroM (Option Address) :=
  storageRead ⟨2,"admin",[]⟩ (fun s => s.s_owner) false
    (some fun raw => match raw with | .text "Address" a => some a | _ => none)
def writeOwner (a : Address) : SoroM Unit := do
  storageWrite ⟨2,"admin",[]⟩ (some (.text "Address" a))
  modify fun s => {s with s_owner := some a}
def auth (a : Address) : SoroM Unit := do authorize a false (← get).scope
def scope (code salt : Bytes) (args : List Val) : List Val :=
  [.bytes "Bytes" code,.bytes "Bytes" salt,.vector args]
def install (code salt : Bytes) (args : List Val) : SoroM Address := do
  ordinary (← dispatch "@host::deploy" (scope code salt args)
    (fun s => s.hooks.host_host__deploy_Bytes32_Bytes32_Vec_Val_ s.toHostState code salt args))
def host : CheckedAddress.Host SoroM where
  enter := enter
  read c := if c = cell then readOwner else throw .decode
  write c a := if c = cell then writeOwner a else throw .decode
  auth := auth
  deploy := install
  upgrade _ := throw .decode
  trap := throw .trap
  invalid := throw .decode

theorem init_source (hp : p = reviewed) (a : Address) :
    CheckedAddress.invoke host p "__constructor" [.address a] =
      (do entry___constructor a; pure .unit) := by
  subst p
  simp [CheckedAddress.invoke,CheckedAddress.body,CheckedAddress.resolve,
    CheckedBytes.accepts,CheckedBytes.Input.val,reviewed,host,cell,enter,writeOwner,
    entry___constructor,f___constructor]

theorem deploy_source (hp : p = reviewed) (code salt : Bytes) (args : List Val)
    (hc : code.length = 32) (hs : salt.length = 32) :
    CheckedAddress.invoke host p "deploy" [.bytes code,.bytes salt,.vector args] =
      (do return .address (← entry_deploy code salt args)) := by
  subst p
  simp [CheckedAddress.invoke,CheckedAddress.body,CheckedAddress.resolve,
    CheckedBytes.accepts,CheckedBytes.Input.val,reviewed,host,cell,enter,entry_deploy,
    f_deploy,hc,hs]
  congr 1
  funext _
  apply congrArg (fun f => readOwner >>= f)
  funext old
  cases old with
  | none => rfl
  | some a => simp [List.lookup,auth,readM,install,scope]

structure Handles where
  addr : Address → Nat
  bytes : Bytes → Nat
  vector : List Val → Nat

structure Laws (h : Machine Failure State) (o : Handles) : Prop
    extends AddressStorage.Direct h o.addr key readOwner writeOwner where
  trap : h.trap = throw .trap
  size : ∀ bs : Bytes, bs.length = 32 →
    h.call lengthFn [o.bytes bs] none = pure (WasmExpr.pack 32,none)
  vector : ∀ args, o.vector args &&& 255 = 75
  authorize : ∀ a, h.call authFn [o.addr a] none = (do auth a; pure (2,none))
  current : h.call currentFn [] none = (do return (o.addr (← get).self,none))
  -- Only constrain the creation import at the actual caller in the
  -- post-authorization state. No outcome is assumed for a different payer.
  create : ∀ (s : State) (code salt : Bytes) (args : List Val),
    code.length = 32 → salt.length = 32 →
    raw (h.call createFn [o.addr s.self,o.bytes code,o.bytes salt,o.vector args] none) s =
      raw (do let a ← install code salt args; pure (o.addr a,none)) s

theorem init_ok (c : Laws h o) (a : Address) :
    play h (invoke (image key) ctor [o.addr a]) none = (do f___constructor a; pure 2) := by
  rw [WasmDeploy.constructor,ite_eq_left (c.tag a),play,c.put]
  simp only [bind_assoc,pure_bind,play,writeOwner,f___constructor]

theorem current_ok (c : Laws h o) (code salt : Bytes) (args : List Val)
    (hc : code.length = 32) (hs : salt.length = 32) :
    play h (.request currentFn [] fun self =>
      .request createFn [self,o.bytes code,o.bytes salt,o.vector args] Trace.result) none =
      (do return o.addr (← install code salt args)) := by
  rw [play,c.current]
  simp only [bind_assoc,pure_bind,play]
  funext s
  have call := c.create s code salt args hc hs
  unfold raw at call
  change ((ExceptT.run (h.call createFn [o.addr s.self,o.bytes code,o.bytes salt,o.vector args] none >>=
    fun pair => pure pair.1)).run s) = _
  rw [ExceptT.run_bind,StateT.run_bind,call]
  rw [ExceptT.run_bind,StateT.run_bind]
  change _ = (ExceptT.run (do return o.addr (← install code salt args))).run s
  rw [ExceptT.run_bind,StateT.run_bind]
  cases (ExceptT.run (install code salt args)).run s with
  | mk r t => cases r <;> rfl

theorem deploy_ok (c : Laws h o) (code salt : Bytes) (args : List Val)
    (hc : code.length = 32) (hs : salt.length = 32) :
    play h (invoke (image key) name [o.bytes code,o.bytes salt,o.vector args]) none =
      (do return o.addr (← f_deploy code salt args)) := by
  rw [execution,deploy,sized,play,c.size _ hc]
  simp only [pure_bind,↓reduceIte,sized,play,c.size _ hs,c.vector]
  rw [AddressStorage.direct_ok c.toDirect]
  simp only [f_deploy,bind_assoc,pure_bind]
  apply congrArg (fun f => readOwner >>= f)
  funext old
  cases old with
  | none => exact c.trap
  | some a =>
    change play h (WasmDeploy.create _ _ _ _) none = _
    rw [WasmDeploy.create,play,c.authorize]
    simp only [bind_assoc,pure_bind,current_ok c code salt args hc hs]
    simp [auth,readM,install,scope]
end DeployAgreement
