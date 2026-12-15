import CheckedSource
import EventAgreement

namespace EventSource
open Soro Soro_Events EventAgreement
set_option maxHeartbeats 3000000

def reviewed : CheckedSource.Program :=
  ⟨[⟨"count",2,"COUNTER",false⟩],
   [⟨"increment",false,[],true,[
    .bind "next" (.add (.readOr "count" (.lit 0)) (.lit 1)),
    .write "count" (.localVar "next"),
    .emit ["COUNTER","increment"] (.localVar "next"),.ret (.localVar "next")]⟩],[]⟩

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
  emit topics n := modifyLog (topics.map (.text "Symbol" ·)) (.number "u32" n)
  reject _ := throw .decode
  renew := renewInstance
  renewCell _ _ _ := throw .decode
  checked := checked 32 false
  trap := throw .trap
  invalid := throw .decode

theorem read_eq (x : Option Int) (k : SoroM Int) :
    CheckedSource.fallback x k = readM x k := by cases x <;> rfl

theorem agrees (hp : p = reviewed) :
    CheckedSource.invoke host p "increment" [] =
      (entry_increment >>= fun n => pure (some n)) := by
  subst p
  simp [CheckedSource.invoke,reviewed,CheckedSource.body,CheckedSource.eval,CheckedSource.expression,
    CheckedSource.findCell,host,entry_increment,f_increment,bind_assoc,read_eq]
  <;> rfl

def encoded (p : CheckedSource.Program) : SoroM Nat := do
  let some n ← CheckedSource.invoke host p "increment" [] | throw .decode
  pure (WasmExpr.pack n.toNat)

theorem composed (hp : p = reviewed) (c : Conditions h v) (s : State) (wf : Valid s) :
    ByteStorage.raw (action h module) s = ByteStorage.raw (encoded p) s := by
  rw [transfer c s wf]
  simp only [encoded,agrees hp,bind_assoc,pure_bind]
end EventSource
