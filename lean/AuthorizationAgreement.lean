import WasmAuthRequests
import WasmHost
import CheckedBytes
import examples.deep_contract_auth.c

namespace AuthorizationAgreement
open Soro Soro_ContractC WasmExecution WasmAuthRequests

def name := "authorized_fn_c".toUTF8.toList
def spec := WasmHost.metadata (WasmHost.Entry.spec
  ⟨name,[],true,[("authorizer".toUTF8.toList,.address)],.done,.unit⟩)
def reviewed : CheckedBytes.Program :=
  ⟨[],[⟨"authorized_fn_c",false,[("authorizer",.address)],[.auth "authorizer"]⟩]⟩

def enter (n : String) (args : List Val) : SoroM Unit := modify fun s => {s with
  entry := n, scope := args, pending := [], active := if s.ancestors.isEmpty then [] else s.active}

def requireAuth (a : Address) : SoroM Unit := do authorize a false (← get).scope

def host : CheckedBytes.Host SoroM where
  enter := enter
  auth := requireAuth
  callUnit _ _ _ := throw .decode
  present _ := throw .decode
  read _ := throw .decode
  write _ _ := throw .decode
  verify _ _ _ := throw .decode
  verifyMlDsa _ _ _ _ := throw .decode
  trap := throw .trap
  invalid := throw .decode

theorem agrees (hp : p = reviewed) (a : Address) :
    CheckedBytes.invoke host p "authorized_fn_c" [.address a] = entry_authorized_fn_c a := by
  subst p
  simp [CheckedBytes.invoke,reviewed,CheckedBytes.accepts,CheckedBytes.statement,
    CheckedBytes.Input.val,host,entry_authorized_fn_c,f_authorized_fn_c,enter,requireAuth]

structure Represents (h : Runtime SoroM Unit) (a : Address) (w : Nat) : Prop where
  tag : w &&& 255 = 77
  call : h.call authFn [w] () = (do requireAuth a; pure (2,()))

def action (h : Runtime SoroM Unit) (m : WasmDecode.Module) (a : Address) (w : Nat) : SoroM Nat := do
  enter "authorized_fn_c" [.text "Address" a]
  play h (invoke m name [w]) ()

theorem transfer (hp : p = reviewed) (c : Represents h a w) :
    action h (image name) a w =
      (do CheckedBytes.invoke host p "authorized_fn_c" [.address a]; pure 2) := by
  rw [action,agreement h name w _ c.tag c.call,agrees hp]
  simp [entry_authorized_fn_c,f_authorized_fn_c,enter,requireAuth]
end AuthorizationAgreement
