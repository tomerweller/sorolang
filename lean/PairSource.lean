import CheckedPair
import WasmExpr
import examples.custom_types.custom_types

namespace PairSource
open Soro Soro_Custom
open WasmExpr (U)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def schema : CheckedPair.Schema := ⟨"State","count","last_incr","state",2,"STATE"⟩
def reviewed : CheckedPair.Program := ⟨schema,[
  ⟨"get_state",true,[],true,[.ret (.readOr "state" (.pair "State" (.lit 0) (.lit 0)))]⟩,
  ⟨"increment",false,["incr"],false,[
    .bind "next" (.add (.field (.call "get_state") "count") (.word "incr")),
    .write "state" (.pair "State" (.word "next") (.word "incr")),
    .ret (.word "next")]⟩]⟩

def enter (entry : String) (args : List Int) : SoroM Unit := modify fun s => {s with
  entry, scope := args.map (.number "u32" ·), pending := [],
  active := if s.ancestors.isEmpty then [] else s.active}

def decode : Val → Option Int
  | .number "u32" x => if inRange 32 false x then some x else none
  | _ => none
def readState : SoroM (Option R_State) :=
  storageRead ⟨2,"STATE",[]⟩ (fun s => s.s_state) false (some fun raw => do
    let fields ← raw.fields
    let x ← fields.lookup "count"
    let y ← fields.lookup "last_incr"
    return ⟨← decode x,← decode y⟩)
def writeState (r : R_State) : SoroM Unit := do
  storageWrite ⟨2,"STATE",[]⟩ (some r.toVal)
  modify fun s => {s with s_state := some r}
def host : CheckedPair.Host SoroM R_State where
  enter := enter
  read s := if s = schema then readState else throw .decode
  write s r := if s = schema then writeState r else throw .decode
  make := R_State.mk
  first := R_State.f_count
  second := R_State.f_last_incr
  checked := checked 32 false
  invalid := throw .decode

theorem valid (n : U) : inRange 32 false n.val = true := by simp [inRange]; omega

theorem local_read : CheckedPair.getter host reviewed "get_state" = f_get_state := by
  simp [CheckedPair.getter,CheckedPair.find,CheckedPair.eval,reviewed,host,schema,f_get_state]
  apply congrArg (fun f => readState >>= f)
  funext v
  cases v <;> rfl

theorem getter (hp : p = reviewed) :
    CheckedPair.invoke host p "get_state" [] = (do return .inl (← entry_get_state)) := by
  subst p
  simp only [CheckedPair.invoke,local_read]
  simp [CheckedPair.find,reviewed,entry_get_state,enter,host]

theorem increment (hp : p = reviewed) (n : U) :
    CheckedPair.invoke host p "increment" [n.val] =
      (do return .inr (← entry_increment n.val)) := by
  subst p
  have find : CheckedPair.find reviewed "increment" = some
      ⟨"increment",false,["incr"],false,[
        .bind "next" (.add (.field (.call "get_state") "count") (.word "incr")),
        .write "state" (.pair "State" (.word "next") (.word "incr")),
        .ret (.word "next")]⟩ := rfl
  simp [CheckedPair.invoke,find,CheckedPair.body,CheckedPair.eval,local_read]
  simp [reviewed,host,schema,entry_increment,valid,enter,f_increment,writeState,List.lookup]
  <;> rfl
end PairSource
