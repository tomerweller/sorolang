import GrantImage
namespace CheckedGrant
open WasmExpr (U)
open CheckedRemoval (Source)
set_option synthInstance.maxSize 512

structure Entry where
  main : CheckedRemoval.Function
  gate : Option CheckedRemoval.Function
  grant : CheckedRemoval.Function
  append : CheckedRemoval.Function
  group : CheckedRemoval.Function
  slots : List (String × Nat × String × String × List String)
  key : CheckedTransfer.Fields
  event : CheckedTransfer.Fields
  unauthorized : Nat
  full : Nat
  deriving DecidableEq

def reviewed : Entry :=
  let shared := CheckedRemoval.reviewed false
  let args := shared.main.2.1
  let a := ("value","account","Address",0)
  let r := ("value","role","Symbol",0)
  let c := ("value","caller","Address",0)
  let n := ("value","n","u32",0)
  let zero := ("value","0","u32",0)
  let roles := ("value","roles","Vec<Symbol>",0)
  let start := ("stmt","$if","",1)
  let stop := ("stmt","$end","",0)
  let invoke := ("stmt","do","",1)
  ⟨("grant_role",args,[invoke,("call","@$roles_authorize","void",2),c,r,invoke,
      ("call","@$roles_grant","void",3),a,r,c]),shared.gate,
    ("$roles_grant",args,[start,("logic","!","bool",1),("builtin","@is_some","bool",1),
      ("call","@has_role","Option<u32>",2),a,r,invoke,("call","@$roles_append","void",3),a,r,c,stop]),
    ("$roles_append",args,[("stmt","let","n",1),("default","@read_or","u32",2),
      ("read","#$roles_sizes","Option<u32>",1),r,zero,start,("compare","==","bool",2),n,zero,
      invoke,("call","@$roles_new_group","void",1),r,stop,("stmt","write","$roles_members",2),
      ("construct","@RoleAccountKey","RoleAccountKey",2),r,n,a,("stmt","write","$roles_ranks",3),
      a,r,n,("stmt","write","$roles_sizes",2),r,("checked","+","u32",2),n,
      ("value","1","u32",0),("stmt","emit","",4),("value","'role_granted'","Symbol",0),
      r,a,("construct","@RoleChange","RoleChange",1),c]),
    ("$roles_new_group",[("role","Symbol")],[("stmt","let","roles",1),
      ("call","@get_existing_roles","Vec<Symbol>",0),("stmt","check","MaxRolesExceeded",1),
      ("compare","<","bool",2),("builtin","@len","u32",1),roles,("value","256","u32",0),
      ("stmt","write","$roles_groups",1),("builtin","@push","Vec<Symbol>",2),roles,r]),
    shared.slots,shared.key,shared.event,shared.unauthorized,2010⟩

structure Effects (m : Type → Type) where
  full : m Unit
  overflow : m Unit
  log : String → String → String → m Unit

variable {m : Type → Type} [Monad m]
def group (s : Source m) (e : Effects m) (r : String) : m Unit := do
  let xs ← s.groups
  if xs.val.length < 256 then s.setGroups (xs.val ++ [r]) else e.full
def store (s : Source m) (e : Effects m) (a r c : String) (w : Option U) : m Unit := do
  let some next := w | e.overflow
  s.setSize r next
  e.log r a c
def grow (s : Source m) (e : Effects m) (a r c : String) (n : U) :=
  store s e a r c (WasmExpr.arith .add n 1)
def insert (s : Source m) (e : Effects m) (a r c : String) (n : U) : m Unit := do
  s.setMember r n (some a)
  s.setRank a r (some n)
  grow s e a r c n
def start (s : Source m) (e : Effects m) (a r c : String) (n : U) : m Unit := do
  if n.val = 0 then group s e r
  insert s e a r c n
def append (s : Source m) (e : Effects m) (a r c : String) : m Unit := do
  start s e a r c ((← s.size r).getD 0)
def grant (s : Source m) (e : Effects m) (a r c : String) : m Unit := do
  if (← s.rank a r).isSome then pure () else append s e a r c
def eval (s : Source m) (e : Effects m) (table : Entry) (a r c : String) : m Unit := do
  if table.gate.isSome then CheckedRemoval.gate s c r
  grant s e a r c
end CheckedGrant
