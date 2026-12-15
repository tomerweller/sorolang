import CheckedInvocation
import examples.deep_contract_auth.a

namespace ScopeSource
open Soro Soro_ContractA
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def addr (a : Address) := Val.text "Address" a
def sym (s : String) := Val.text "Symbol" s
def enter (entry : String) (scope : List Val) : SoroM Unit :=
  modify fun s => {s with
    entry, scope, pending := [], active := if s.ancestors.isEmpty then [] else s.active}
def current : SoroM Address := do return (← get).self
def child (b principal c : Address) : SoroM Unit := do
  ordinary (← dispatch "call:B.authorized_fn_b" [addr b,addr principal,addr c]
    (fun s => s.hooks.call_B_authorizedₘfnₘb s.toHostState b principal c))

def reviewed : CheckedInvocation.Program :=
  ⟨"call_b",false,["contract_b_address","contract_c_address"],[
    .bind "ctx" (.put (.put (.put (.record "ContractContext")
      "contract" "Address" (.var "contract_c_address"))
      "fn_name" "Symbol" (.symbol "authorized_fn_c"))
      "args" "Vec<Val>" (.cons .current .empty)),
    .grant (.cons (.cons (.symbol "Contract") (.cons
      (.put (.put (.record "SubContractInvocation") "context" "ContractContext" (.var "ctx"))
        "sub_invocations" "Vec<Val>" .empty) .empty)) .empty),
    .call "B.authorized_fn_b" (.var "contract_b_address") .current (.var "contract_c_address")]⟩

def host : CheckedInvocation.Host SoroM where
  enter := enter
  current := current
  grant := authorizeCalls
  call n b a c := if n = "B.authorized_fn_b" then child b a c else throw .decode
  invalid := throw .decode

def source (p : CheckedInvocation.Program) (b c : Address) :=
  CheckedInvocation.invoke host p "call_b" [b,c]

def ctx (c a : Address) : Val := .dict [
  (sym "args",.vector [addr a]),(sym "contract",addr c),(sym "fn_name",sym "authorized_fn_c")]
def tree (context : Val) : List Val := [.vector [sym "Contract",.dict [
  (sym "context",context),(sym "sub_invocations",.vector [])]]]

theorem agrees (hp : p = reviewed) (b c : Address) :
    source p b c = entry_call_b b c := by
  subst p
  have empty : (Val.dict []).fields = some [] := rfl
  have single (k : String) (v : Val) : (CheckedInvocation.fields [(k,v)]).fields = some [(k,v)] := by
    simp [CheckedInvocation.fields,Val.fields,Val.dict,Val.vector,Val.elements,List.mapM,List.mapM.loop]
  have two (x y : Val) : (CheckedInvocation.fields [("fn_name",x),("contract",y)]).fields =
      some [("contract",y),("fn_name",x)] := by
    simp [CheckedInvocation.fields,Val.fields,Val.dict,Val.vector,Val.elements,List.mapM,List.mapM.loop]
  simp [source,CheckedInvocation.invoke,CheckedInvocation.body,CheckedInvocation.eval,
    reviewed,host,enter,current,child,addr,entry_call_b,f_call_b,List.lookup,empty,single,two,
    Val.elements]
  simp [CheckedInvocation.fields,R_SubContractInvocation.toVal,R_ContractContext.toVal,
    Val.dict,Val.vector,List.mergeSort]
end ScopeSource
