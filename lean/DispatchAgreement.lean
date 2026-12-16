import WasmDispatch
import WasmHost
import CheckedBytes
import examples.deep_contract_auth.b

namespace DispatchAgreement
open Soro Soro_ContractB WasmExecution
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def name := "authorized_fn_b".toUTF8.toList
def method := "authorized_fn_c".toUTF8.toList
def spec := WasmHost.metadata (WasmHost.Entry.spec
  ⟨name,[],true,[("authorizer".toUTF8.toList,.address),
    ("contract_c_address".toUTF8.toList,.address)],.done,.unit⟩)
def reviewed : CheckedBytes.Program :=
  ⟨[],[⟨"authorized_fn_b",false,[("authorizer",.address),("contract_c_address",.address)],
    [.auth "authorizer",.callUnit "C.authorized_fn_c" "contract_c_address" "authorizer"]⟩]⟩

def enter (n : String) (args : List Val) : SoroM Unit := modify fun s => {s with
  entry := n, scope := args, pending := [], active := if s.ancestors.isEmpty then [] else s.active}
def requireAuth (a : Address) : SoroM Unit := do authorize a false (← get).scope

def child (target a : Address) : SoroM Unit := do
  ordinary (← dispatch "call:C.authorized_fn_c" [.text "Address" target,.text "Address" a]
    (fun s => s.hooks.call_C_authorizedₘfnₘc s.toHostState target a))

def host : CheckedBytes.Host SoroM where
  enter := enter
  auth := requireAuth
  callUnit n t a := if n = "C.authorized_fn_c" then child t a else throw .decode
  present _ := throw .decode
  read _ := throw .decode
  write _ _ := throw .decode
  verify _ _ _ := throw .decode
  verifyMlDsa _ _ _ _ := throw .decode
  trap := throw .trap
  invalid := throw .decode

def source (p : CheckedBytes.Program) (a t : Address) :=
  CheckedBytes.invoke host p "authorized_fn_b" [.address a,.address t]

theorem agrees (hp : p = reviewed) (a t : Address) :
    source p a t = entry_authorized_fn_b a t := by
  subst p
  have target : [("authorizer",CheckedBytes.Input.address a),("contract_c_address",.address t)].lookup
      "contract_c_address" = some (.address t) := rfl
  simp [source,CheckedBytes.invoke,reviewed,CheckedBytes.accepts,CheckedBytes.statement,
    CheckedBytes.Input.val,host,entry_authorized_fn_b,f_authorized_fn_b,enter,requireAuth,
    target,child,bind_assoc]

def action (h : Runtime SoroM Unit) (m : WasmMemory.Image)
    (a t : Address) (x y : Nat) : SoroM Nat := do
  enter "authorized_fn_b" [.text "Address" a,.text "Address" t]
  play h (invoke (WasmDispatch.module m name) name [x,y]) ()

abbrev Conditions (h : Runtime SoroM Unit) (a t : Address) (x y sym empty args : Nat) :=
  WasmDispatch.Laws h method method x y sym empty args (requireAuth a) (child t a)

theorem transfer (hp : p = reviewed) (c : Conditions h a t x y sym empty args) :
    action h (WasmDispatch.image method) a t x y = (do source p a t; pure 2) := by
  rw [action,WasmDispatch.agreement c,agrees hp]
  simp [entry_authorized_fn_b,f_authorized_fn_b,enter,requireAuth,child,bind_assoc]
end DispatchAgreement
