import PointRuntime
namespace PointSource
open WasmDecode WasmExecution PointBody
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512

abbrev Nodes := List (String × String × String × Nat)
abbrev Function := String × List (String × String) × Nodes
structure Entry where
  caller : Function
  index : Nat
  validate : Function
  identity : Nat
  offCurve : Nat
  gate : Nat × Function
  cls : Nat
  key : String
  registered : List (String × String)
  rotated : List (String × String)
  unauthorized : Nat
  duplicate : Nat
  missing : Nat
  deriving DecidableEq

def caller (rotate : Bool) : Function :=
  let point := if rotate then "new_point" else "point"
  let id := ("value","auditor_id","u32",0)
  let p := ("value",point,"Bytes64",0)
  let guard : Nodes := if rotate then
    [("stmt","let","old",1),("require","AuditorNotRegistered","Bytes64",1)]
    else [("stmt","check","AuditorAlreadyRegistered",1),("logic","!","bool",1),
          ("builtin","@present","bool",1)]
  let event : Nodes := if rotate then
    [("value","'auditor_rotated'","Symbol",0),id,("construct","@Rotated","Rotated",2),
     ("value","old","Bytes64",0),p]
    else [("value","'auditor_registered'","Symbol",0),id,("construct","@Registered","Registered",1),p]
  (if rotate then "rotate_key" else "register_key",
   [("auditor_id","u32"),(point,"Bytes64"),("operator","Address")],
   [("stmt","do","",1),("call","@authorize","void",1),("value","operator","Address",0)] ++
   guard ++ [("read","#entries","Option<Bytes64>",1),id,("stmt","do","",1),
    ("call","@validate","void",1),p,("stmt","write","entries",2),id,p,("stmt","emit","",3)] ++ event)

def coordinate (name lo hi : String) : Nodes :=
  [("stmt","let",name,1),("builtin","@from_be","u256",1),("builtin","@slice","Bytes",3),
   ("builtin","@bytes","Bytes",1),("value","point","Bytes64",0),("value",lo,"u32",0),
   ("value",hi,"u32",0)]
def reviewed (rotate : Bool) (idx : Nat) : Entry :=
  let val := fun (n : String) => ("value",n,"u256",0)
  let mul := ("builtin","@bn_fr_mul","u256",2)
  let test := fun (op : String) => ("compare",op,"bool",2)
  let bad := ("stmt","check","PointNotOnCurve",1)
  ⟨caller rotate,idx,("validate",[("point","Bytes64")],
   coordinate "x" "0" "32" ++ coordinate "y" "32" "64" ++
   [("stmt","let","zero",1),val "0u256",("stmt","let","r",1),
    val (toString PointRuntime.modulus ++ "u256"),("stmt","let","b",1),val "17u256",
    ("stmt","check","IdentityPoint",1),("logic","||","bool",2),
    test "!=",val "x",val "zero",test "!=",val "y",val "zero",
    bad,("logic","&&","bool",2),test "<",val "x",val "r",test "<",val "y",val "r",
    bad,test "==",mul,val "y",val "y",("builtin","@bn_fr_sub","u256",2),
    mul,mul,val "x",val "x",val "x",val "b"]),3302,3303,
    (5,"authorize",[("operator","Address")],[("stmt","check","UnauthorizedRole",1),
      ("builtin","@is_some","bool",1),("call","@has_role","Option<u32>",2),
      ("value","operator","Address",0),("value","'manager'","Symbol",0),
      ("stmt","auth","",1),("value","operator","Address",0)]),
    1,"Key",[("point","Bytes64")],[("old_point","Bytes64"),("new_point","Bytes64")],
    2000,3300,3301⟩

-- Check both call edges separately. This is evidence for the callee only.
def decode (idx : Nat) (bs md : Bytes) : Option ExportSlice.Leaf := do
  let d ← ExportSlice.directory md bs
  let j := d.imports.length+idx
  let edge := fun (name : String) (offset : Nat) => do
    let leaf ← d.lookup (← d.exports.lookup name.toUTF8.toList)
    guard (leaf.arity == 3 && leaf.code.2[offset]? == some (16,j))
  edge "register_key" 39
  edge "rotate_key" 51
  d.lookup j

def accepts (leaf : ExportSlice.Leaf) :=
  let is := leaf.imports
  is[0]? == some slice && is[1]? == some fromBE && is[2]? == some parts &&
  is[3]? == some WideCompare.cmp && is[4]? == some PointGuards.fail &&
  is[5]? == some mul && is[6]? == some sub &&
  leaf.arity == 1 && leaf.code == (15,PointBody.body ++ [(11,0)])
def trace (leaf : ExportSlice.Leaf) (point : Nat) : Trace := Id.run do
  let (11,0)::rev := leaf.code.2.reverse | return .invalid
  return run leaf.imports 124 rev.reverse [] (fun j => [point][j]?.getD 0)
theorem start (leaf : ExportSlice.Leaf) (point : Nat) (xs : Ops)
    (eq : leaf.code = (15,xs ++ [(11,0)])) :
    trace leaf point = run leaf.imports 124 xs [] (fun j => [point][j]?.getD 0) := by
  simp [trace,eq]
theorem sound {leaf : ExportSlice.Leaf} (ok : accepts leaf = true) (point : Nat) :
    trace leaf point = requests point := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,_⟩,code⟩ := ok
  have links : Links leaf.imports := ⟨a,b,c,d,e,f,g⟩
  exact (start leaf point _ code).trans (run_body links (fun j => [point][j]?.getD 0))
end PointSource
