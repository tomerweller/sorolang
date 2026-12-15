import WasmFlags
import WasmHost
import CheckedSource
import examples.pause.pause

namespace FlagAgreement
open Soro Soro_Pause WasmExecution WasmFlags
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def getterName := "paused".toUTF8.toList
def setterName := "set".toUTF8.toList
theorem distinct : getterName ≠ setterName := by decide +kernel
def key := WasmExpr.shortSymbol "PAUSED"
def module := image getterName setterName key false
def spec := WasmHost.contractMeta [
  ⟨getterName,[],true,[],.done,.boolRead ⟨"PAUSED",2,false,false⟩ false⟩,
  ⟨setterName,[],true,[(getterName,.boolean)],.done,.unit⟩] [] []

def reviewed : CheckedSource.Flags :=
  ⟨⟨[⟨"flag",2,"PAUSED",false⟩],
    [⟨"paused",true,[],true,[.ret (.readOr "flag" (.flag false))]⟩,
     ⟨"set",false,["paused"],false,[.write "flag" (.localVar "paused")]⟩],[]⟩⟩

def load (loc : Location) : SoroM (Option Bool) :=
  storageRead loc (fun s => s.s_flag) false (some fun raw => match raw with
    | .boolean b => some b
    | _ => none)

def save (loc : Location) (b : Bool) : SoroM Unit := do
  storageWrite loc (some (.boolean b))
  modify fun s => {s with s_flag := some b}

def host : CheckedSource.Host SoroM where
  enter name args := modify fun s => {s with
    entry := name, scope := args.map (fun n => .boolean (n == 1)), pending := [],
    active := if s.ancestors.isEmpty then [] else s.active}
  guardArg n := do if n ≠ 0 ∧ n ≠ 1 then throw .decode
  read c := do return (← load ⟨c.durability,c.key,[]⟩).map fun b => (b.toNat : Int)
  write c n := save ⟨c.durability,c.key,[]⟩ (n == 1)
  renew _ _ := throw .decode
  renewCell _ _ _ := throw .decode
  emit _ _ := throw .decode
  reject _ := throw .decode
  checked _ := throw .decode
  trap := throw .trap
  invalid := throw .decode

def access : Access SoroM where
  load k := if k = key then load ⟨2,"PAUSED",[]⟩ else throw .decode
  save k b := if k = key then save ⟨2,"PAUSED",[]⟩ b else throw .decode
  invalid := throw .decode

def source (p : CheckedSource.Flags) (name : String) (args : List Int) : SoroM Nat := do
  match ← CheckedSource.invoke host p.program name args with
  | some x => pure x.toNat
  | none => pure 2

theorem fallback (v : Option Bool) :
    CheckedSource.fallback (v.map fun b => (b.toNat : Int)) (pure 0 : SoroM Int) =
      pure ((v.getD false).toNat : Int) := by cases v <;> rfl

theorem read_default (v : Option Bool) : readM v (pure false) = pure (v.getD false) := by
  cases v <;> rfl

theorem get_source (hp : p = reviewed) :
    source p "paused" [] = (do let b ← entry_paused; pure b.toNat) := by
  subst p
  simp [source,CheckedSource.invoke,reviewed,CheckedSource.body,CheckedSource.eval,
    CheckedSource.expression,CheckedSource.findCell,host,entry_paused,f_paused,read_default,
    bind_assoc,fallback] <;> rfl

theorem set_source (hp : p = reviewed) (b : Bool) :
    source p "set" [b.toNat] = (do entry_set b; pure 2) := by
  subst p
  cases b <;> simp [source,CheckedSource.invoke,reviewed,CheckedSource.body,CheckedSource.eval,
    CheckedSource.expression,CheckedSource.findCell,host,entry_set,f_set,save,bind_assoc] <;> rfl

def getAction (m : WasmDecode.Module) : SoroM Nat := do
  host.enter "paused" []
  play (runtime access) (invoke m getterName []) none

def setAction (m : WasmDecode.Module) (b : Bool) : SoroM Nat := do
  host.enter "set" [b.toNat]
  play (runtime access) (invoke m setterName [b.toNat]) none

theorem get_ok (hp : p = reviewed) : getAction module = source p "paused" [] := by
  rw [get_source hp,getAction,module,get_run,load_ok]
  simp [entry_paused,f_paused,read_default,access,load,host] <;> rfl

theorem set_ok (hp : p = reviewed) (b : Bool) : setAction module b = source p "set" [b.toNat] := by
  rw [set_source hp,setAction,module,set_run _ _ distinct,save_ok]
  cases b <;> simp [entry_set,f_set,access,save,host]
end FlagAgreement
