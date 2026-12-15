import CheckedGuard
import examples.increment_with_pause.increment_with_pause

namespace GuardSource
open Soro Soro_IncrementWithPause
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def guardCell : CheckedBytes.Cell := ⟨"guard",2,"PAUSE",.address⟩
def countCell : CheckedSource.Cell := ⟨"count",2,"COUNTER",false⟩
def reviewed : CheckedGuard.Program := ⟨[guardCell],[countCell],[
  ⟨"__constructor",false,.address "pause" [.write "guard" "pause"]⟩,
  ⟨"increment",false,.word [⟨"guard","Pause.paused",1⟩] [
    .bind "next" (.add (.readOr "count" (.lit 0)) (.lit 1)),
    .write "count" (.localVar "next"),.renew (.lit 50) (.lit 100),.ret (.localVar "next")]⟩]⟩

def enter (entry : String) (scope : List Val) : SoroM Unit :=
  modify fun s => {s with
    entry, scope, pending := [], active := if s.ancestors.isEmpty then [] else s.active}
def readGuard : SoroM (Option Address) :=
  storageRead ⟨2,"PAUSE",[]⟩ (fun s => s.s_guard) false
    (some fun raw => match raw with | .text "Address" a => some a | _ => none)
def storeGuard (a : Address) : SoroM Unit := do
  storageWrite ⟨2,"PAUSE",[]⟩ (some (.text "Address" a))
  modify fun s => {s with s_guard := some a}
def child (a : Address) : SoroM Bool := do
  ordinary (← dispatch "call:Pause.paused" [.text "Address" a]
    (fun s => s.hooks.call_Pause_paused s.toHostState a))
def addresses : CheckedAddress.Host SoroM where
  enter := enter
  read c := if c = guardCell then readGuard else throw .decode
  write c a := if c = guardCell then storeGuard a else throw .decode
  auth _ := throw .decode
  upgrade _ := throw .decode
  deploy _ _ _ := throw .decode
  trap := throw .trap
  invalid := throw .decode
def words : CheckedSource.Host SoroM where
  enter name args := enter name (args.map (.number "u32" ·))
  guardArg _ := throw .decode
  read c := storageRead ⟨c.durability,c.key,[]⟩ (fun s => s.s_count) false
    (some fun raw => match raw with
      | .number "u32" a => if inRange 32 false a then some a else none
      | _ => none)
  write c x := do
    storageWrite ⟨c.durability,c.key,[]⟩ (some (.number "u32" x))
    modify fun s => {s with s_count := some x}
  emit _ _ := throw .decode
  reject code := if code = errorCode .err_Paused then throw (.contract .err_Paused)
    else throw .decode
  renew := renewInstance
  renewCell _ _ _ := throw .decode
  checked := checked 32 false
  trap := throw .trap
  invalid := throw .decode
def host : CheckedGuard.Host SoroM where
  address := addresses
  word := words
  call method a := if method = "Pause.paused" then child a else throw .decode

theorem constructor (hp : p = reviewed) (a : Address) :
    CheckedGuard.invoke host p "__constructor" [.address a] =
      (do entry___constructor a; pure none) := by
  subst p
  simp [CheckedGuard.invoke,CheckedAddress.invoke,CheckedAddress.body,CheckedAddress.resolve,
    CheckedBytes.accepts,CheckedBytes.Input.val,reviewed,host,addresses,guardCell,enter,storeGuard,
    entry___constructor,f___constructor]

theorem read_eq (x : Option Int) (k : SoroM Int) :
    CheckedSource.fallback x k = readM x k := by cases x <;> rfl

theorem check_bind (b : Bool) (k : Unit → SoroM α) :
    ((if b then throw (.contract .err_Paused) else pure ()) >>= k) =
      if b then throw (.contract .err_Paused) else k () := by cases b <;> rfl

theorem check_map (b : Bool) (f : α → β) (k : SoroM α) :
    (f <$> (if b then throw (.contract .err_Paused) else k)) =
      if b then throw (.contract .err_Paused) else f <$> k := by cases b <;> rfl

theorem increment (hp : p = reviewed) :
    CheckedGuard.invoke host p "increment" [] =
      (do let n ← entry_increment; pure (some n)) := by
  subst p
  simp [CheckedGuard.invoke,CheckedGuard.check,CheckedAddress.resolve,CheckedSource.body,
    CheckedSource.eval,CheckedSource.expression,CheckedSource.findCell,reviewed,host,addresses,
    guardCell,countCell,words,entry_increment,f_increment,enter,read_eq,errorCode,List.forM]
  congr 1
  funext _
  apply congrArg (fun f => readGuard >>= f)
  funext v
  cases v with
  | none => rfl
  | some a => simp [child,readM,check_bind,check_map] <;> rfl
end GuardSource
