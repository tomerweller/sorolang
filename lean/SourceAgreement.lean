import CheckedSource
import examples.counter.counter
import examples.deployer.contract
import CounterExecution

-- These reviewed source tables are independent of the serialized witness.
-- Check every export, including the constructor, against the shared model.
namespace CounterSource
open Soro Soro_Counter

theorem read_eq (x : Option Int) (k : SoroM Int) :
    CheckedSource.fallback x k = readM x k := by cases x <;> rfl

def program : CheckedSource.Program :=
  ⟨[⟨"count",2,"COUNTER",false⟩],
   [⟨"increment",false,[],true,[
    .bind "next" (.add (.readOr "count" (.lit 0)) (.lit 1)),
    .write "count" (.localVar "next"),.renew (.lit 50) (.lit 100),.ret (.localVar "next")]⟩],[]⟩

def host : CheckedSource.Host SoroM where
  enter name args := modify fun s => {s with
    entry := name, scope := args.map (.number "u32" ·), pending := [],
    active := if s.ancestors.isEmpty then [] else s.active}
  guardArg x := do if !(inRange 32 false x) then throw .decode
  read c := storageRead ⟨c.durability,c.key,[]⟩ (fun s => s.s_count) false
    (some fun raw => match raw with
      | .number "u32" a => if inRange 32 false a then some a else none
      | _ => none)
  write c x := do
    storageWrite ⟨c.durability,c.key,[]⟩ (some (.number "u32" x))
    modify fun s => {s with s_count := some x}
  renew := renewInstance
  renewCell _ _ _ := throw .decode
  emit _ _ := throw .decode
  reject _ := throw .decode
  checked := checked 32 false
  trap := throw .trap
  invalid := throw .decode

theorem agrees {p} (hp : p = program) :
    CheckedSource.invoke host p "increment" [] =
      (entry_increment >>= fun n => pure (some n)) := by
  subst p
  simp [CheckedSource.invoke,program,CheckedSource.body,CheckedSource.eval,CheckedSource.expression,
    CheckedSource.findCell,host,entry_increment,f_increment,bind_assoc,read_eq]
  <;> rfl

def encodedSource (p : CheckedSource.Program) : SoroM Nat := do
  let some n ← CheckedSource.invoke host p "increment" [] | throw .decode
  pure (CounterExecution.encoded n)

theorem composed {p} (hp : p = program) (d : CounterExecution.Decodes bytes)
    (s : State) (wf : CounterExecution.WellFormed s) :
    CounterExecution.raw (CounterExecution.action bytes) s =
      CounterExecution.raw (encodedSource p) s := by
  rw [CounterExecution.agreement d s wf]
  simp only [encodedSource, agrees hp, bind_assoc, pure_bind]
end CounterSource

namespace ChildSource
open Soro Soro_Child

theorem read_eq (x : Option Int) (k : SoroM Int) :
    CheckedSource.fallback x k = readM x k := by cases x <;> rfl

def program : CheckedSource.Program :=
  ⟨[⟨"stored",2,"value",false⟩],
   [⟨"__constructor",false,["value"],false,[.write "stored" (.localVar "value")]⟩,
    ⟨"value",true,[],true,[.ret (.required "stored")]⟩],[]⟩

def host : CheckedSource.Host SoroM where
  enter name args := modify fun s => {s with
    entry := name, scope := args.map (.number "u32" ·), pending := [],
    active := if s.ancestors.isEmpty then [] else s.active}
  guardArg x := do if !(inRange 32 false x) then throw .decode
  read c := storageRead ⟨c.durability,c.key,[]⟩ (fun s => s.s_stored) false
    (some fun raw => match raw with
      | .number "u32" a => if inRange 32 false a then some a else none
      | _ => none)
  write c x := do
    storageWrite ⟨c.durability,c.key,[]⟩ (some (.number "u32" x))
    modify fun s => {s with s_stored := some x}
  renew := renewInstance
  renewCell _ _ _ := throw .decode
  emit _ _ := throw .decode
  reject _ := throw .decode
  checked := checked 32 false
  trap := throw .trap
  invalid := throw .decode

theorem agrees {p} (hp : p = program) :
    (∀ n, CheckedSource.invoke host p "__constructor" [n] =
      (entry___constructor n >>= fun _ => pure none)) ∧
    CheckedSource.invoke host p "value" [] =
      (entry_value >>= fun n => pure (some n)) := by
  subst p
  constructor
  · intro n
    cases hn : inRange 32 false n <;>
      simp [CheckedSource.invoke,program,CheckedSource.body,CheckedSource.eval,CheckedSource.expression,
        CheckedSource.findCell,host,entry___constructor,f___constructor,hn]
    <;> rfl
  · simp [CheckedSource.invoke,program,CheckedSource.body,CheckedSource.eval,CheckedSource.expression,
      CheckedSource.findCell,host,entry_value,f_value,read_eq]
    <;> rfl
end ChildSource
