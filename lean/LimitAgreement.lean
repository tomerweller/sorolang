import WasmLimit
import WasmHost
import CheckedSource
import ByteStorage
import examples.errors.errors

namespace LimitAgreement
open Soro Soro_Limited WasmExecution WasmLimit
open WasmExpr (pack U shortSymbol)
open ByteStorage (raw)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def name := "increment".toUTF8.toList
def key := shortSymbol "COUNTER"
def module := image name key 5 1
def spec := WasmHost.metadata (WasmHost.errors [("LimitReached".toUTF8.toList,1)] ++
  WasmHost.Entry.spec ⟨name,[],true,[],.done,.result (.num (.slot 0))⟩)

def reviewed : CheckedSource.Program :=
  ⟨[⟨"count",2,"COUNTER",false⟩],
   [⟨"increment",false,[],true,[
    .bind "next" (.add (.readOr "count" (.lit 0)) (.lit 1)),
    .checkLe (.localVar "next") (.lit 5) 1,
    .write "count" (.localVar "next"),.ret (.localVar "next")]⟩],[]⟩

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
  emit _ _ := throw .decode
  reject code := if code = errorCode .err_LimitReached then throw (.contract .err_LimitReached)
    else throw .decode
  renew := renewInstance
  renewCell _ _ _ := throw .decode
  checked := checked 32 false
  trap := throw .trap
  invalid := throw .decode

theorem read_eq (x : Option Int) (k : SoroM Int) :
    CheckedSource.fallback x k = readM x k := by cases x <;> rfl

theorem choose_bind (b : Prop) [Decidable b] (f g : SoroM α) (k : α → SoroM β) :
    ((if b then f else g) >>= k) = if b then f >>= k else g >>= k := by split <;> rfl

theorem choose_map (b : Prop) [Decidable b] (f g : SoroM α) (k : α → β) :
    (k <$> (if b then f else g)) = if b then k <$> f else k <$> g := by split <;> rfl

theorem agrees (hp : p = reviewed) :
    CheckedSource.invoke host p "increment" [] =
      (entry_increment >>= fun n => pure (some n)) := by
  subst p
  simp [CheckedSource.invoke,reviewed,CheckedSource.body,CheckedSource.eval,CheckedSource.expression,
    CheckedSource.findCell,host,entry_increment,f_increment,bind_assoc,read_eq,errorCode,
    choose_map]
  <;> rfl

def cell : CheckedSource.Cell := ⟨"count",2,"COUNTER",false⟩
def typed : Option Int → SoroM (Option U)
  | none => pure none
  | some x =>
    if h : 0 ≤ x ∧ x < 2^32 then pure (some ⟨x.toNat,by omega⟩) else throw .decode

def write (n : Nat) := host.write cell n
def failed : SoroM (Nat × Option U) := throw (.contract .err_LimitReached)
abbrev Conditions (h : Host SoroM) :=
  Laws h key 1 (host.read cell >>= typed) write (throw .arithmetic) failed

def sourceTail (v : Option Int) : SoroM Nat := do
  let x ← readM v (pure 0)
  let y ← checked 32 false (x+1)
  if !(decide (y ≤ 5)) then throw (.contract .err_LimitReached)
  host.write cell y
  pure (pack y.toNat)

def targetTail (v : Option Int) : SoroM Nat := do
  let old ← typed v
  finish 5 write (throw .arithmetic) failed (old.getD 0)

theorem tail (v : Option Int) (hv : ∀ x, v = some x → 0 ≤ x ∧ x < 2^32) :
    targetTail v = sourceTail v := by
  cases v with
  | none => rfl
  | some x =>
    have hx := hv x rfl
    have nonneg : 0 ≤ x+1 := by omega
    simp only [targetTail,typed,dite_eq_left hx,pure_bind,Option.getD,finish,
      sourceTail,readM,checked]
    by_cases good : x+1 < 2^32
    · have bound : x.toNat+1 < 2^32 := by omega
      have cast : ((x.toNat+1 : Nat) : Int) = x+1 := by omega
      have toNat : (x+1).toNat = x.toNat+1 := by omega
      have ok : inRange 32 false (x+1) = true := decide_eq_true (And.intro nonneg good)
      simp only [bound,toNat,ok,↓reduceIte,Bool.not_true,Bool.false_eq_true,pure_bind]
      by_cases small : x+1 ≤ 5
      · simp only [small,show x.toNat+1 ≤ 5 by omega,↓reduceIte,decide_true,
          Bool.not_true,Bool.false_eq_true,write,cast]
      · simp only [small,show ¬ x.toNat+1 ≤ 5 by omega,↓reduceIte,decide_false,Bool.not_false]
        rfl
    · have bound : ¬ x.toNat+1 < 2^32 := by omega
      have bad : inRange 32 false (x+1) = false :=
        decide_eq_false (show ¬ (0 ≤ x+1 ∧ x+1 < 2^32) by omega)
      simp only [bound,bad,↓reduceIte,Bool.not_false]
      rfl

def pre : SoroM (Option Int) := do host.enter "increment" []; host.read cell
def Valid (s : State) :=
  ∀ x u, raw pre s = (.ok (some x),u) → 0 ≤ x ∧ x < 2^32
def action (h : Host SoroM) (m : WasmDecode.Module) : SoroM Nat := do
  host.enter "increment" []
  play h (invoke m name []) none
def encoded (p : CheckedSource.Program) : SoroM Nat := do
  let some n ← CheckedSource.invoke host p "increment" [] | throw .decode
  pure (pack n.toNat)

theorem src (hp : p = reviewed) : encoded p = (pre >>= sourceTail) := by
  rw [encoded,agrees hp]
  unfold sourceTail
  simp only [entry_increment,f_increment,pre,host,bind_assoc,pure_bind,List.map_nil,choose_bind]
  rfl

theorem dst (c : Conditions h) : action h module = (pre >>= targetTail) := by
  rw [action,module,WasmLimit.agreement c]
  unfold targetTail
  simp only [pre,bind_assoc]

theorem composed (hp : p = reviewed) (c : Conditions h) (s : State) (wf : Valid s) :
    raw (action h module) s = raw (encoded p) s := by
  rw [src hp,dst c]
  unfold raw
  rw [ExceptT.run_bind,StateT.run_bind]
  conv => rhs; rw [ExceptT.run_bind,StateT.run_bind]
  cases he : (ExceptT.run pre).run s with
  | mk result t =>
    cases result with
    | error _ => rfl
    | ok old =>
      change raw (targetTail old) t = raw (sourceTail old) t
      rw [tail old (by intro x hx; subst old; exact wf x t he)]
end LimitAgreement
