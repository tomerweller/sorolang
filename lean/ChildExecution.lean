import SourceAgreement
import WasmAccess
import WasmHost

namespace ChildExecution
open Soro Soro_Child WasmExecution WasmAccess WasmStorage
open WasmExpr (pack U)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def ctor := "__constructor".toUTF8.toList
def value := "value".toUTF8.toList
def key := WasmExpr.shortSymbol "value"
def image : WasmDecode.Module :=
  ⟨links,[1,0],[(ctor,3),(value,4)],[(0,setter key),(2,getter key)]⟩
def metadata := WasmHost.metadata (
  WasmHost.Entry.spec ⟨ctor,[],true,[(value,.u32)],.done,.unit⟩ ++
  WasmHost.Entry.spec ⟨value,[],true,[],.done,.result (.num (.slot 0))⟩)

theorem init_start (w : Nat) : invoke image ctor [w] =
    run links (setter key).length (setter key).dropLast [] (fun i => [w][i]?.getD 0) := by
  have h : image.exports.lookup ctor = some 3 := by decide +kernel
  unfold invoke
  rw [h]
  rfl

theorem init_run (x : U) : invoke image ctor [pack x.val] = writeTrace key (pack x.val) := by
  rw [init_start,write_run,tag]
  rfl

theorem value_run : invoke image value [] = readTrace key := by
  have h : image.exports.lookup value = some 4 := by decide +kernel
  refine Eq.trans ?_ (read_run key)
  unfold invoke
  rw [h]
  rfl

def cell : CheckedSource.Cell := ⟨"stored",2,"value",false⟩
def typed : Option Int → SoroM (Option U)
  | none => pure none
  | some x =>
    if h : 0 ≤ x ∧ x < 2^32 then pure (some ⟨x.toNat,by omega⟩) else throw .decode

def runtime : WasmStorage.Host SoroM where
  read k := if k = key then ChildSource.host.read cell >>= typed else throw .decode
  write k x := if k = key then ChildSource.host.write cell x else throw .decode
  renew := fun _ _ => throw .decode
  overflow := throw .trap
  invalid := throw .decode

def encoded (p : CheckedSource.Program) (name : String) (args : List Int) : SoroM Nat := do
  match ← CheckedSource.invoke ChildSource.host p name args with
  | none => pure 2
  | some n => pure (pack n.toNat)

def action (m : WasmDecode.Module) (name : String) (args : List U) : SoroM Nat := do
  ChildSource.host.enter name (args.map fun a => a.val)
  handle runtime (invoke m name.toUTF8.toList (args.map fun a => pack a.val)) none

theorem constructor (hp : p = ChildSource.program) (x : U) :
    action image "__constructor" [x] = encoded p "__constructor" [x.val] := by
  have valid : inRange 32 false x.val = true := by unfold inRange; simp; omega
  change (do ChildSource.host.enter "__constructor" [x.val]
             handle runtime (invoke image ctor [pack x.val]) none) = _
  rw [init_run,handle_write,encoded,(ChildSource.agrees hp).1]
  simp only [runtime,↓reduceIte,entry___constructor,valid,Bool.not_true,Bool.false_eq_true,
    f___constructor,bind_assoc,pure_bind,ChildSource.host,cell,List.map_cons,List.map_nil]
  rfl

def raw (a : SoroM α) (s : State) := (ExceptT.run a).run s
def pre : SoroM (Option Int) := do
  ChildSource.host.enter "value" []
  ChildSource.host.read cell
def Valid (s : State) :=
  ∀ n t, raw pre s = (.ok (some n),t) → 0 ≤ n ∧ n < 2^32

theorem getter (hp : p = ChildSource.program) (s : State) (valid : Valid s) :
    raw (action image "value" []) s = raw (encoded p "value" []) s := by
  let f := fun v => typed v >>= required runtime
  let g := fun v => (readM v (throw .trap) : SoroM Int) >>= fun n => pure (pack n.toNat)
  have eqn : raw (pre >>= f) s = raw (pre >>= g) s := by
    unfold raw
    rw [ExceptT.run_bind,StateT.run_bind]
    conv => rhs; rw [ExceptT.run_bind,StateT.run_bind]
    cases he : (ExceptT.run pre).run s with
    | mk result t =>
      cases result with
      | error _ => rfl
      | ok v =>
        change raw (f v) t = raw (g v) t
        cases v with
        | none => rfl
        | some n =>
          simp only [f,g,typed,dite_eq_left (valid n t he),pure_bind,required,readM]
  change raw (do ChildSource.host.enter "value" []
                 handle runtime (invoke image value []) none) s = _
  rw [value_run,handle_read,encoded,(ChildSource.agrees hp).2]
  simp only [runtime,↓reduceIte,entry_value,f_value,bind_assoc,pure_bind,bind_pure]
  simp only [pre,f,g,bind_assoc] at eqn
  exact eqn
end ChildExecution
