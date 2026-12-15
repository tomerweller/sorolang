import BalanceRegistry
import EmptyHook
namespace BalanceHook
set_option synthInstance.maxSize 512
structure Entry where
  main : CheckedRemoval.Function
  registry : Nat × CheckedRemoval.Function
  effect : Nat × CheckedRemoval.Function
  fields : List (String × String)
  cls : Nat
  key : String
  invalid : Nat
  missing : Nat
  overflow : Nat
  underflow : Nat
  exceeded : Nat
  deriving DecidableEq
def reviewed (create : Bool) (r e : Nat) : Entry :=
  let name := if create then "on_created" else "on_destroyed"
  let who := if create then "to" else "from"
  let token := ("value","token","Address",0)
  let amount := ("value","amount","i128",0)
  let id := ("value","id","Address",0)
  let before := ("value","before","i128",0)
  let after := ("value","next","i128",0)
  let params := [("token","Address"),("id","Address"),("amount","i128")]
  let start := [("stmt","let","before",1),("call","@get_id_balance","i128",2),token,id]
  let save := [("stmt","write","holdings",3),token,id]
  let debit := ("debit",params,start ++
    [("stmt","check","MathUnderflow",1),("compare","<=","bool",2),amount,before] ++ save ++
    [("checked","-","i128",2),before,amount])
  let credit := ("credit",params ++ [("exempt","bool")],start ++
    [("stmt","check","MathOverflow",1),("compare","<=","bool",2),amount,
     ("checked","-","i128",2),("value","170141183460469231731687303715884105727i128","i128",0),before,
     ("stmt","let","next",1),("checked","+","i128",2),before,amount,
     ("stmt","check","MaxBalanceExceeded",1),("logic","||","bool",2),("value","exempt","bool",0),
     ("compare","<=","bool",2),after,("call","@get_max_balance","i128",1),token] ++ save ++ [after])
  ⟨(name,[(who,"AccountSnapshot"),("amount","i128"),("token","Address")],
    [("stmt","let","id",1),("external","Registry.stored_identity","Address",2),
     ("call","@registry","Address",2),token,amount,("field",".address","Address",1),
     ("value",who,"AccountSnapshot",0),("stmt","do","",1)] ++
    (if create then [("call","@credit","void",4),token,id,amount,("value","false","bool",0)]
     else [("call","@debit","void",3),token,id,amount])),
    (r,"registry",[("token","Address"),("amount","i128")],
     [("stmt","auth","",1),("call","@get_compliance_address","Address",1),token,
      ("stmt","check","InvalidAmount",1),("compare",">=","bool",2),amount,("value","0i128","i128",0),
      ("stmt","let","irs",1),("require","IdentityRegistryNotSet","Address",1),
      ("read","#registries","Option<Address>",1),token,("stmt","extend","registries",3),token,
      ("value","501120","u32",0),("value","518400","u32",0),("stmt","return","",1),
      ("value","irs","Address",0)]),
    (e,if create then credit else debit),(EmptyHook.reviewed name).fields,1,"Registry",390,396,391,392,393⟩
end BalanceHook
