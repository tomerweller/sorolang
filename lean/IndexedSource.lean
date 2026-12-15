import CheckedIndexed
import WasmExpr
import examples.tallies.tallies

namespace IndexedSource
open Soro Soro_Tallies
open WasmExpr (U pack)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def cell : CheckedIndexed.Cell := ⟨"totals",1,"Counter"⟩
def reviewed : CheckedIndexed.Program := ⟨[cell],[
  ⟨"total",true,true,"user",[],[.ret (.readOr "totals" "user" (.lit 0))]⟩,
  ⟨"increment",true,false,"user",["value"],[
    .auth "user",.bind "next" (.add (.call "total" "user") (.word "value")),
    .write "totals" "user" (.word "next"),.ret (.word "next")]⟩]⟩
def loc (a : Address) : Location := ⟨1,"Counter",[.text "Address" a]⟩
def readTotal (a : Address) : SoroM (Option Int) :=
  storageRead (loc a) (fun s => s.s_totals a) false (some fun raw => match raw with
    | .number "u32" v => if inRange 32 false v then some v else none
    | _ => none)
def writeTotal (a : Address) (n : Int) : SoroM Unit := do
  storageWrite (loc a) (some (.number "u32" n))
  modify fun s => {s with s_totals := fun k => if k == a then some n else s.s_totals k}
def auth (a : Address) : SoroM Unit := do authorize a false (← get).scope
def enter (entry : String) (scope : List Val) : SoroM Unit :=
  modify fun s => {s with
    entry, scope, pending := [], active := if s.ancestors.isEmpty then [] else s.active}
def host : CheckedIndexed.Host SoroM where
  enter := enter
  auth := auth
  read c a := if c = cell then readTotal a else throw .decode
  write c a n := if c = cell then writeTotal a n else throw .decode
  checked := checked 32 false
  invalid := throw .decode

theorem valid (x : U) : inRange 32 false x.val = true := by simp [inRange]; omega

theorem total_source (hp : p = reviewed) (a : Address) :
    CheckedIndexed.invoke host p "total" a [] = entry_total a := by
  subst p
  simp [CheckedIndexed.invoke,CheckedIndexed.findEntry,CheckedIndexed.body,
    CheckedIndexed.eval,CheckedIndexed.resolve,reviewed,host,cell,entry_total,f_total,
    enter,readTotal,loc]
  congr 1
  funext _
  apply congrArg (fun f => readTotal a >>= f)
  funext old
  cases old <;> rfl

theorem increment_source (hp : p = reviewed) (a : Address) (n : U) :
    CheckedIndexed.invoke host p "increment" a [n.val] = entry_increment a n.val := by
  subst p
  simp [CheckedIndexed.invoke,CheckedIndexed.findEntry,CheckedIndexed.body,
    CheckedIndexed.eval,CheckedIndexed.localCall,CheckedIndexed.resolve,reviewed,host,cell,
    valid,entry_increment,f_increment,f_total,enter,auth,writeTotal,readTotal,loc]
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext _
  apply congrArg (fun f => readTotal a >>= f)
  funext old
  cases old <;> rfl
end IndexedSource
