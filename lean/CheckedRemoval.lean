import RemovalImage
namespace CheckedRemoval
open WasmExpr (U)
set_option synthInstance.maxSize 512
abbrev Function := String × CheckedTransfer.Fields × CheckedTransfer.Body
structure Entry where
  main : Function
  gate : Option Function
  shared : Function
  move : Function
  erase : Function
  slots : List (String × Nat × String × String × List String)
  key : CheckedTransfer.Fields
  event : CheckedTransfer.Fields
  unauthorized : Nat
  absent : Nat
  empty : Nat
  deriving DecidableEq

def reviewed (own : Bool) : Entry :=
  let a := ("value","account","Address",0)
  let r := ("value","role","Symbol",0)
  let c := ("value","caller","Address",0)
  let old := ("value","manager","Option<Symbol>",0)
  let i := ("value","index","Option<u32>",0)
  let j := ("value","index","u32",0)
  let n := ("value","n","u32",0)
  let last := ("value","last","u32",0)
  let zero := ("value","0","u32",0)
  let moved := ("value","moved","Address",0)
  let roles := ("value","roles","Vec<Symbol>",0)
  let unwrap := ("builtin","@unwrap","u32",1)
  let present := ("builtin","@is_some","bool",1)
  let has := ("call","@has_role","Option<u32>",2)
  let key := ("construct","@RoleAccountKey","RoleAccountKey",2)
  let start := ("stmt","$if","",1)
  let stop := ("stmt","$end","",0)
  let invoke := ("stmt","do","",1)
  let revoke := ("call","@$roles_revoke","void",3)
  let auth := ("stmt","auth","",1)
  let chief := ("read","$roles_chief","Option<Address>",0)
  let args := [("account","Address"),("role","Symbol"),("caller","Address")]
  let main : Function := if own then
      ("renounce_role",args.tail,[auth,c,invoke,revoke,c,r,c])
    else ("revoke_role",args,[invoke,("call","@$roles_authorize","void",2),c,r,invoke,revoke,a,r,c])
  let gate : Function := ("$roles_authorize",[("caller","Address"),("role","Symbol")],
    [auth,c,("stmt","let","manager",1),("call","@get_role_admin","Option<Symbol>",1),r,
     ("stmt","let","delegated",1),("logic","&&","bool",2),present,old,present,has,c,
     ("builtin","@unwrap","Symbol",1),old,("stmt","check","UnauthorizedRole",1),
     ("logic","||","bool",2),("value","delegated","bool",0),("logic","&&","bool",2),
     ("builtin","@present","bool",1),chief,("compare","==","bool",2),c,
     ("require","trap","Address",1),chief])
  ⟨main,if own then none else some gate,
   ("$roles_revoke",args,
    [("stmt","let","index",1),has,a,r,("stmt","check","RoleNotHeld",1),present,i,
     ("stmt","let","n",1),("default","@read_or","u32",2),
     ("read","#$roles_sizes","Option<u32>",1),r,zero,("stmt","check","RoleIsEmpty",1),
     ("compare",">","bool",2),n,zero,("stmt","let","last",1),("checked","-","u32",2),
     n,("value","1","u32",0),start,("compare","!=","bool",2),unwrap,i,last,
     invoke,("call","@$roles_move_last","void",3),r,unwrap,i,last,stop,
     ("stmt","delete","$roles_members",1),key,r,last,("stmt","delete","$roles_ranks",2),a,r,
     ("stmt","write","$roles_sizes",2),r,last,start,("compare","==","bool",2),last,zero,
     invoke,("call","@$roles_erase_group","void",1),r,stop,("stmt","emit","",4),
     ("value","'role_revoked'","Symbol",0),r,a,("construct","@RoleChange","RoleChange",1),c]),
   ("$roles_move_last",[("role","Symbol"),("index","u32"),("last","u32")],
    [("stmt","let","moved",1),("require","trap","Address",1),
     ("read","#$roles_members","Option<Address>",1),key,r,last,
     ("stmt","write","$roles_members",2),key,r,j,moved,("stmt","write","$roles_ranks",3),moved,r,j]),
   ("$roles_erase_group",[("role","Symbol")],
    [("stmt","let","roles",1),("call","@get_existing_roles","Vec<Symbol>",0),
     ("stmt","let","index",1),("builtin","@index_of","Option<u32>",2),roles,r,
     start,present,i,("stmt","write","$roles_groups",1),
     ("builtin","@remove","Vec<Symbol>",2),roles,unwrap,i,stop]),
   [("$roles_members",1,"RoleAccounts","Address",["RoleAccountKey"]),
    ("$roles_ranks",1,"HasRole","u32",["Address","Symbol"]),
    ("$roles_sizes",1,"RoleAccountsCount","u32",["Symbol"]),
    ("$roles_groups",1,"#ExistingRoles","Vec<Symbol>",[]),("$roles_chief",2,"#Admin","Address",[])],
   [("role","Symbol"),("index","u32")],[("caller","Address")],2000,2007,2008⟩

structure Source (m : Type → Type) where
  auth : String → m Unit
  manager : String → m (Option String)
  rank : String → String → m (Option U)
  present : m Bool
  admin : m (Option String)
  size : String → m (Option U)
  member : String → U → m (Option String)
  setMember : String → U → Option String → m Unit
  setRank : String → String → Option U → m Unit
  setSize : String → U → m Unit
  groups : m {xs : List String // xs.length < 2^32}
  removeAt : List String → Nat → m (List String)
  setGroups : List String → m Unit
  log : String → String → String → m Unit
  fail : Nat → m Unit
  trap : m Unit

variable {m : Type → Type} [Monad m]
def fallback (s : Source m) (c : String) : m Unit := do
  if ← s.present then
    let some old ← s.admin | s.trap
    if c == old then pure () else s.fail 2000
  else s.fail 2000

def gate (s : Source m) (c r : String) : m Unit := do
  s.auth c
  let some manager ← s.manager r | fallback s c
  if (← s.rank c manager).isSome then pure () else fallback s c

def move (s : Source m) (r : String) (i last : U) : m Unit := do
  let some a ← s.member r last | s.trap
  s.setMember r i (some a)
  s.setRank a r (some i)

def erase (s : Source m) (r : String) : m Unit := do
  let xs ← s.groups
  let some i := xs.val.findIdx? (· == r) | pure ()
  s.setGroups (← s.removeAt xs.val i)

def finish (s : Source m) (a r c : String) (last : U) : m Unit := do
  s.setMember r last none
  s.setRank a r none
  s.setSize r last
  if last.val = 0 then erase s r
  s.log r a c

def pred (n : U) : U := ⟨n.val-1,by omega⟩
def remove (s : Source m) (a r c : String) : m Unit := do
  let some i ← s.rank a r | s.fail 2007
  let n := (← s.size r).getD 0
  if n.val = 0 then s.fail 2008 else
    let last := pred n
    if i.val ≠ last.val then move s r i last
    finish s a r c last

def eval (s : Source m) (e : Entry) (a r c : String) : m Unit := do
  if e.gate.isSome then gate s c r else s.auth c
  remove s (if e.gate.isSome then a else c) r c
end CheckedRemoval
