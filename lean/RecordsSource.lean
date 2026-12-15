import CheckedIndexedRecord
import WasmExpr
import examples.records.records

namespace RecordsSource
open Soro Soro_Records CheckedIndexedRecord
open WasmExpr (U pack)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def schema : CheckedPair.Schema := ⟨"Entry","amount","status","entries",0,"entries"⟩
def reviewed : Program := ⟨schema,"Status","Open","Closed",[
  ⟨"save",false,["id","amount"],false,[
    .greater (.word "amount") (.lit 0) "Empty" 2,
    .write "entries" (.word "id") "Entry" (.word "amount") "Status" "Open",
    .extend "entries" (.word "id") (.lit 50) (.lit 100),
    .emit "entry" (.word "id") (.word "amount")]⟩,
  ⟨"amount",true,["id"],true,[
    .require "entry" "entries" (.word "id") "Missing" 1,
    .cases "entry" "status" "Open" (.field "entry" "amount") "Closed" (.lit 0)]⟩,
  ⟨"remove",false,["id"],false,[.delete "entries" (.word "id")]⟩]⟩

def enter (entry : String) (args : List Int) : SoroM Unit := modify fun s => {s with
  entry, scope := args.map (.number "u32" ·), pending := [],
  active := if s.ancestors.isEmpty then [] else s.active}
def loc (i : Int) : Location := ⟨0,"entries",[.number "u32" i]⟩
def load (i : Int) : SoroM (Option R_Entry) :=
  storageRead (loc i) (fun s => s.s_entries i) false (some fun raw => do
    let fields ← raw.fields
    let x ← fields.lookup "amount"
    let y ← fields.lookup "status"
    return ⟨← (match x with
      | .number "u32" a => if inRange 32 false a then some a else none
      | _ => none), ← (match y.elements with
      | some [.text "Symbol" "Open"] => some R_Status.c_Open
      | some [.text "Symbol" "Closed"] => some R_Status.c_Closed
      | _ => none)⟩)
def store (i : Int) (v : Option R_Entry) : SoroM Unit := do
  storageWrite (loc i) (v.map R_Entry.toVal)
  modify fun s => {s with s_entries := fun k => if k == i then v else s.s_entries k}
def log (topic : String) (i x : Int) : SoroM Unit :=
  modifyLog [.text "Symbol" topic,.number "u32" i] (.number "u32" x)
def host : Host SoroM R_Entry where
  enter := enter
  read s i := if s = schema then load i else throw .decode
  write s i v := if s = schema then store i v else throw .decode
  extend s i t r := if s = schema then renew (loc i) t r else throw .decode
  emit := log
  make x b := ⟨x,if b then .c_Open else .c_Closed⟩
  value := R_Entry.f_amount
  first r := r.f_status == .c_Open
  fail e n := if e = "Missing" ∧ n = errorCode .err_Missing then throw (.contract .err_Missing)
    else if e = "Empty" ∧ n = errorCode .err_Empty then throw (.contract .err_Empty)
    else throw .decode
  invalid := throw .decode

theorem valid (n : U) : inRange 32 false n.val = true := by simp [inRange]; omega
def encode : Option Int → Nat
  | none => 2
  | some x => pack x.toNat
def source (p : Program) (name : String) (args : List Int) : SoroM Nat := do
  return encode (← invoke host p name args)

theorem save (hp : p = reviewed) (i x : U) :
    source p "save" [i.val,x.val] = (do entry_save i.val x.val; pure 2) := by
  subst p
  by_cases pos : x = 0 <;>
    simp [source,invoke,body,eval,reviewed,host,schema,enter,store,loc,log,encode,errorCode,
      List.lookup,entry_save,f_save,valid,pos] <;> rfl

theorem remove (hp : p = reviewed) (i : U) :
    source p "remove" [i.val] = (do entry_remove i.val; pure 2) := by
  subst p
  simp [source,invoke,body,eval,reviewed,host,schema,enter,store,loc,encode,
    entry_remove,f_remove,valid]

theorem amount (hp : p = reviewed) (i : U) :
    source p "amount" [i.val] = (do return pack (← entry_amount i.val).toNat) := by
  subst p
  simp [source,invoke,body,eval,reviewed,host,schema,enter,errorCode,List.lookup,
    entry_amount,f_amount,valid]
  congr 1
  funext _
  apply congrArg (fun f => load i.val >>= f)
  funext old
  cases old with
  | none => rfl
  | some r => cases r with | mk x tag => cases tag <;> rfl
end RecordsSource
