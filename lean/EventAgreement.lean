import WasmEventRequests
import examples.events.events
import ByteStorage

namespace EventAgreement
open Soro Soro_Events WasmEventRequests WasmExecution
open WasmExpr (pack U shortSymbol)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def name := "increment".toUTF8.toList
def key := shortSymbol "COUNTER"
def topic := shortSymbol "increment"
def module := image name key key topic
def spec :=
  let n := fun (s : String) => s.toUTF8.toList
  WasmHost.metadata (WasmHost.SingleEvent.spec
    ⟨n "IncrementEvent",[n "COUNTER",name],n "count",[],[]⟩ ++ WasmHost.Entry.spec
    ⟨name,n "Increment increments an internal counter, and returns the value.",true,
      [],.done,.result (.num (.slot 0))⟩)

def cell : Location := ⟨2,"COUNTER",[]⟩
def enter : SoroM Unit := modify fun s => {s with
  entry := "increment", scope := [], pending := [],
  active := if s.ancestors.isEmpty then [] else s.active}

def readCell : SoroM (Option Int) :=
  storageRead cell (fun s => s.s_count) false (some fun raw => match raw with
    | .number "u32" x => if inRange 32 false x then some x else none
    | _ => none)

def writeCell (x : Int) : SoroM Unit := do
  storageWrite cell (some (.number "u32" x))
  modify fun s => {s with s_count := some x}

def record (x : Int) : SoroM Unit :=
  modifyLog [.text "Symbol" "COUNTER",.text "Symbol" "increment"] (.number "u32" x)

def typed : Option Int → SoroM (Option U)
  | none => pure none
  | some x =>
    if h : 0 ≤ x ∧ x < 2^32 then pure (some ⟨x.toNat,by omega⟩) else throw .decode

abbrev Conditions (h : Host SoroM) (v : Vectors) :=
  Laws h v key key topic (readCell >>= typed) (fun x => writeCell x) (fun x => record x)
    (throw .arithmetic)

def sourceTail (v : Option Int) : SoroM Nat := do
  let x ← readM v (pure 0)
  let y ← checked 32 false (x+1)
  writeCell y
  record y
  pure (pack y.toNat)

def targetTail (v : Option Int) : SoroM Nat := do
  let old ← typed v
  finish (fun n => writeCell n) (fun n => record n) (throw .arithmetic) (old.getD 0)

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
      simp only [bound,cast,toNat,ok,↓reduceIte,Bool.not_true,Bool.false_eq_true,pure_bind]
    · have bound : ¬ x.toNat+1 < 2^32 := by omega
      have bad : inRange 32 false (x+1) = false :=
        decide_eq_false (show ¬ (0 ≤ x+1 ∧ x+1 < 2^32) by omega)
      simp only [bound,bad,↓reduceIte,Bool.not_false]
      rfl

open ByteStorage (raw)
def pre : SoroM (Option Int) := do enter; readCell
def Valid (s : State) :=
  ∀ x u, raw pre s = (.ok (some x),u) → 0 ≤ x ∧ x < 2^32
def action (h : Host SoroM) (m : WasmDecode.Module) : SoroM Nat := do
  enter
  play h (invoke m name []) none

theorem src : (entry_increment >>= fun x => pure (pack x.toNat)) = (pre >>= sourceTail) := by
  unfold sourceTail
  simp only [entry_increment,f_increment,pre,writeCell,record,bind_assoc,pure_bind]
  rfl

theorem dst (c : Conditions h v) : action h module = (pre >>= targetTail) := by
  have eqn := WasmEventRequests.agreement c name
  rw [action,module,eqn]
  unfold targetTail
  simp only [pre,bind_assoc]

theorem transfer (c : Conditions h v) (s : State) (wf : Valid s) :
    raw (action h module) s = raw (entry_increment >>= fun x => pure (pack x.toNat)) s := by
  rw [src,dst c]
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
end EventAgreement
