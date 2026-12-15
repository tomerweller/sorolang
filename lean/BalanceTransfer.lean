import BalanceHook
import BalanceEntry
namespace BalanceTransfer
set_option synthInstance.maxSize 512
structure Entry where
  main : CheckedRemoval.Function
  registry : Nat × CheckedRemoval.Function
  recovered : Nat × CheckedRemoval.Function
  move : Nat × CheckedRemoval.Function
  fields : List (String × String)
  cases : List (String × List String)
  deriving DecidableEq
def reviewed (r h m : Nat) : Entry :=
  let token := ("value","token","Address",0)
  let amount := ("value","amount","i128",0)
  let kind := ("value","kind","TransferKind",0)
  let irs := ("value","irs","Address",0)
  let src := ("value","source","Address",0)
  let dst := ("value","dest","Address",0)
  let account := ("value","account","Address",0)
  let addr := ("field",".address","Address",1)
  let fromArg := ("value","from","AccountSnapshot",0)
  let stored := ("external","Registry.stored_identity","Address",2)
  let resolve := fun name =>
    let opt := ("value",name,"Option<Address>",0)
    [("branch","if:","Address",3),("builtin","@is_some","bool",1),opt,
      ("builtin","@unwrap","Address",1),opt]
  let main := ("on_transfer",[("from","AccountSnapshot"),("to","AccountSnapshot"),
    ("amount","i128"),("kind","TransferKind"),("token","Address")],
    [("stmt","let","irs",1),("call","@registry","Address",2),token,amount,
     ("stmt","let","dest",1),stored,irs,addr,("value","to","AccountSnapshot",0),
     ("stmt","let","found",1),("attempt","Registry.stored_identity","Option<Address>",2),
     irs,addr,fromArg,("stmt","let","source",1)] ++ resolve "found" ++
    [("call","@recovered","Address",2),irs,addr,fromArg,("stmt","$if","",1),
     ("compare","!=","bool",2),src,dst,("stmt","do","",1),("call","@move_balance","void",5),
     token,src,dst,amount,kind,("stmt","$end","",0)])
  let recover := (h,"recovered",[("irs","Address"),("account","Address")],
    [("stmt","let","wallet",1),("external","Registry.get_recovered_to","Option<Address>",2),
     irs,account,("stmt","return","",1),stored,irs] ++ resolve "wallet" ++ [account])
  let arm := fun label value => [("branch",label,"bool",1),("value",value,"bool",0)]
  let move := (m,"move_balance",[("token","Address"),("source","Address"),("dest","Address"),
    ("amount","i128"),("kind","TransferKind")],
    [("stmt","do","",1),("call","@debit","void",3),token,src,amount,
     ("stmt","let","exempt",1),("match","match:","bool",5),kind] ++
    arm "Standard" "false" ++ arm "Delegated" "false" ++ arm "Forced" "true" ++
    arm "Recovery" "true" ++ [("stmt","do","",1),("call","@credit","void",4),
    token,dst,amount,("value","exempt","bool",0)])
  ⟨main,(BalanceHook.reviewed true r 0).registry,recover,move,
    (EmptyHook.reviewed "").fields,(TransferKind.reviewed 0).cases⟩
end BalanceTransfer
