import ListedRuntime
import ControllerWrite
import WasmFrames
namespace RegistryWrite
open WasmDecode WasmExecution
open RemovalImage (frame frame_run)
open RemovalCallers (addr addr_run)
open CheckedView (call const_run)
open RankFrames (load)
open CheckedRole (localArgs)
open ListedWrite (gate guarded guardOps guard_run)
open ControllerWrite (nested)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 512
structure Entry where
  write : ControllerWrite.Entry
  auth : Nat × CheckedRemoval.Function
  deriving DecidableEq
def reviewed (g : Nat) (idx : Option Nat) : Entry :=
  let a := ("value","token","Address",0)
  let b := ("value","irs","Address",0)
  let args := [("token","Address"),("irs","Address")]
  let store := fun slot => [("stmt","write",slot,2),a,b]
  let rest := if idx.isSome then
    [("stmt","do","",1),("call","@$countries_set_registry","void",2),a,b] else store "registries"
  ⟨⟨("set_identity_registry_storage",args ++ [("operator","Address")],
     [("stmt","do","",1),("call","@authorize","void",1),("value","operator","Address",0)] ++ rest),
     idx.map (fun j => (j,"$countries_set_registry",args,store "$countries_registries")),
     1,"Registry",2000⟩,(ListedWrite.reviewed true g 0).gate⟩
def key := WasmExpr.shortSymbol "Registry"
structure Image where
  shared : RemovalImage.Image
  main : Body
  auth : Body
  g : Nat
  extra : Option (Nat × Body)
def decode (g : Nat) (idx : Option Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let s ← RemovalImage.decode bs md
  let n := d.imports.length
  let main ← d.lookup (← d.exports.lookup "set_identity_registry_storage".toUTF8.toList)
  let auth ← d.lookup (n+g)
  guard (main.arity == 3 && auth.arity == 1)
  let extra ← idx.mapM fun j => do
    let aux ← d.lookup (n+j)
    guard (aux.arity == 2)
    return (n+j,aux.code)
  let slots := s.slots.set (n+g) gate
  let slots := match extra with
    | none => slots
    | some (j,_) => slots.set j nested
  return ⟨{s with slots := slots},main.code,auth.code,n+g,extra⟩
def save (p : RemovalEffects.Links) : Ops :=
  [(66,key),(32,0),(16,p.pair),(32,1),(66,1),(16,p.put),(26,0),(66,2)]
def rest (i : Image) : Ops := match i.extra with
  | none => save i.shared.p
  | some (j,_) => [(32,0),(32,1),(16,j),(26,0),(66,2)]
def ops (i : Image) := addr 0 ++ (addr 1 ++ (addr 2 ++ (32,2)::(16,i.g)::(26,0)::rest i))
def accepts (i : Image) :=
  let s := i.shared
  RemovalImage.linked s.slots s.p s.q && s.slots[i.g]? == some gate &&
  WasmKeyMemory.check s.pair.imports 2 s.pair.body == some s.pair.ptr &&
  i.auth == (0,guardOps s ++ [(11,0)]) && i.main == (0,ops i ++ [(11,0)]) &&
  match i.extra with
  | none => true
  | some (j,b) => s.slots[j]? == some nested && b == (0,save s.p ++ [(11,0)])
def stored (a b : Nat) := IndexedFrames.withKey key a fun k =>
  .request SetterFrames.write [k,b,1] fun _ => .result 2
def resolved (i : Image) : Trace → Trace
  | .request fn args k =>
    if fn = nested then match i.extra with
      | none => .invalid
      | some (_,body) => (frame i.shared body 10 args).continueWith k
    else .request fn args fun w => resolved i (k w)
  | t => t
def main (i : Image) (a b x : Nat) := resolved i (frame i.shared i.main 31 [a,b,x])
def requests (a b x : Nat) := Trace.request gate [x] fun _ => stored a b
variable {i : Image} {a b x : Nat}
theorem saved {is : List Import} {p : RemovalEffects.Links} (h : RemovalEffects.Linked is p) (l : Locals) :
    run is 10 (save p) [] l = stored (l 0) (l 1) := by
  rw [save,const_run _ 9,load _ 8,call h.pair 7 _ _ _ rfl,stored,IndexedFrames.withKey]
  apply congrArg (Trace.request _ _)
  funext k
  rw [load _ 6,const_run _ 5,call h.put 4 _ _ _ rfl]
  rfl
structure Runs (i : Image) (a b x : Nat) : Prop where
  valid : CheckedRole.Valid i.shared.pair
  entry : main i a b x = requests a b x
  auth : frame i.shared i.auth 22 [x] = guarded x
  aux : ∀ j body, i.extra = some (j,body) → frame i.shared body 10 [a,b] = stored a b
theorem sound (ok : accepts i = true) (ha : a &&& 255 = 77) (hb : b &&& 255 = 77)
    (hx : x &&& 255 = 77) : Runs i a b x := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨links,g⟩,valid⟩,auth⟩,entry⟩,extra⟩ := ok
  obtain ⟨p,q⟩ := RemovalImage.links links
  have aux (j body) (e : i.extra = some (j,body)) : frame i.shared body 10 [a,b] = stored a b := by
    simp only [e,Bool.and_eq_true,beq_iff_eq] at extra
    rw [frame_run _ _ _ _ _ _ extra.2]
    exact saved p (localArgs [a,b])
  refine ⟨valid,?_,?_,aux⟩
  · let l := localArgs [a,b,x]
    rw [main,frame_run _ _ _ _ _ _ entry,ops,addr_run _ 24 0 l _ ha,addr_run _ 18 1 l _ hb,
      addr_run _ 12 2 l _ hx,load _ 12,call g 11 _ _ _ rfl,resolved,requests]
    rw [ite_eq_right (show gate ≠ nested by decide)]
    apply congrArg (Trace.request _ _)
    funext _
    rw [SetterFrames.drop_run _ 10,rest]
    cases e : i.extra with
    | none =>
      rw [saved p]
      rfl
    | some pair =>
      obtain ⟨j,body⟩ := pair
      simp only [e,Bool.and_eq_true,beq_iff_eq] at extra
      rw [load _ 9,load _ 8,call extra.1 7 _ _ _ rfl,resolved,ite_eq_left rfl,e]
      change (frame i.shared body 10 [a,b]).continueWith _ = _
      rw [aux j body e]
      rfl
  · rw [frame_run _ _ _ _ _ _ auth]
    exact guard_run _ p q.auth (localArgs [x])
end RegistryWrite
