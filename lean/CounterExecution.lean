import WasmStorage
import examples.counter.counter

namespace CounterExecution
open Soro Soro_Counter WasmStorage
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def name := "increment".toUTF8.toList
def key := WasmExpr.shortSymbol "COUNTER"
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

def typed : Option Int → SoroM (Option WasmExpr.U)
  | none => pure none
  | some x =>
    if h : 0 ≤ x ∧ x < 2^32 then pure (some ⟨x.toNat,by omega⟩) else throw .decode

def host : WasmStorage.Host SoroM where
  read := fun k => if k = key then readCell >>= typed else throw .decode
  write := fun k n => if k = key then writeCell n else throw .decode
  renew := fun t r => renewInstance t r
  overflow := throw .arithmetic
  invalid := throw .decode

def encoded (x : Int) := WasmExpr.pack x.toNat

def action (bytes : WasmDecode.Bytes) : SoroM Nat := do
  enter
  handle host (WasmExecution.execute bytes name []) none

def sourceTail (v : Option Int) : SoroM Nat := do
  let x ← readM v (pure 0)
  let y ← checked 32 false (x+1)
  writeCell y
  renewInstance 50 100
  pure (encoded y)

theorem source :
    (entry_increment >>= fun n => pure (encoded n)) =
      (do enter; let v ← readCell; sourceTail v) := by
  simp only [entry_increment,f_increment,sourceTail,writeCell,bind_assoc,pure_bind]
  rfl

def targetTail (v : Option Int) : SoroM Nat := do
  let x ← typed v
  checkedUpdate host key 50 100 (x.getD 0).val

theorem target (h : WasmDecode.parse bytes = some (updateModule name key 50 100)) :
    action bytes = (do enter; let v ← readCell; targetTail v) := by
  rw [action,(preservation host h).2]
  simp only [updateAction,host,↓reduceIte,bind_assoc,targetTail]

theorem tail (v : Option Int) (hv : ∀ x, v = some x → 0 ≤ x ∧ x < 2^32) :
    targetTail v = sourceTail v := by
  cases v with
  | none => rfl
  | some x =>
    have hx := hv x rfl
    have nonneg : 0 ≤ x+1 := by omega
    simp only [targetTail,typed,dite_eq_left hx,pure_bind,Option.getD,checkedUpdate,
      sourceTail,readM,checked,host,↓reduceIte,encoded]
    by_cases good : x+1 < 2^32
    · have bound : x.toNat+1 < 2^32 := by omega
      have cast : ((x.toNat+1 : Nat) : Int) = x+1 := by omega
      have toNat : (x+1).toNat = x.toNat+1 := by omega
      have ok : inRange 32 false (x+1) = true := decide_eq_true (And.intro nonneg good)
      simp only [bound,cast,toNat,ok,↓reduceIte,Bool.not_true,Bool.false_eq_true,pure_bind]
      rfl
    · have bound : ¬ x.toNat+1 < 2^32 := by omega
      have bad : inRange 32 false (x+1) = false :=
        decide_eq_false (show ¬ (0 ≤ x+1 ∧ x+1 < 2^32) by omega)
      simp only [bound,bad,↓reduceIte,Bool.not_false]
      rfl

-- Equality before rollback retains the attempted trace even on failure.
def raw (a : SoroM α) (s : State) := (ExceptT.run a).run s

theorem raw_bind (a : SoroM α) (f : α → SoroM β) (s : State) :
    raw (a >>= f) s = match raw a s with
      | (.ok x,t) => raw (f x) t
      | (.error e,t) => (.error e,t) := by
  unfold raw
  rw [ExceptT.run_bind,StateT.run_bind]
  cases (ExceptT.run a).run s with
  | mk r t => cases r <;> rfl

def WellFormed (s : State) : Prop :=
  ∀ x u, raw (do enter; readCell) s = (.ok (some x),u) → 0 ≤ x ∧ x < 2^32

theorem agreement (h : WasmDecode.parse bytes = some (updateModule name key 50 100))
    (s : State) (wf : WellFormed s) :
    raw (action bytes) s = raw (entry_increment >>= fun n => pure (encoded n)) s := by
  rw [target h,source]
  let pre : SoroM (Option Int) := do enter; readCell
  have eqn : raw (pre >>= targetTail) s = raw (pre >>= sourceTail) s := by
    rw [raw_bind,raw_bind pre sourceTail]
    cases he : raw pre s with
    | mk result u =>
      cases result with
      | error e => rfl
      | ok v =>
        exact congrArg (fun a => raw a u) (tail v (by intro x hx; subst v; exact wf x u he))
  simpa only [pre,bind_assoc] using eqn

-- The prestate is restored on error, but the failed execution's trace
-- remains available for comparison, including a write before TTL failure.
theorem rollback (a : SoroM α) (s u : State) (e : Failure)
    (failed : raw a s = (.error e,u)) :
    step a s = (.error e,s) ∧ SoroM.attempted a s = u.trace.drop s.trace.length := by
  unfold raw at failed
  unfold step SoroM.run Proof.outcome SoroM.attempted
  rw [failed]
  exact ⟨rfl,rfl⟩

def Decodes (bytes : WasmDecode.Bytes) :=
  WasmDecode.parse bytes = some (updateModule name key 50 100)

def Preserves (bytes : WasmDecode.Bytes) : Prop :=
  WasmExecution.Terminates (fun _ _ _ => True) (WasmExecution.execute bytes name []) ∧
  ∀ s, WellFormed s →
    SoroM.attempted (action bytes) s = SoroM.attempted entry_increment s ∧
    (∀ x u, raw entry_increment s = (.ok x,u) →
      step (action bytes) s = (.ok (encoded x),u)) ∧
    ∀ e u, raw entry_increment s = (.error e,u) →
      raw (action bytes) s = (.error e,u) ∧ step (action bytes) s = (.error e,s)

theorem transfer (h : Decodes bytes) : Preserves bytes := by
  refine ⟨(preservation host h).1,?_⟩
  intro s wf
  have eqn := agreement h s wf
  rw [raw_bind] at eqn
  refine ⟨?_,?_,?_⟩
  · change (raw (action bytes) s).2.trace.drop s.trace.length =
      (raw entry_increment s).2.trace.drop s.trace.length
    rw [eqn]
    cases raw entry_increment s with
    | mk result u => cases result <;> rfl
  · intro x u ok
    rw [ok] at eqn
    have success : raw (action bytes) s = (.ok (encoded x),u) := eqn
    unfold raw at success
    unfold step SoroM.run Proof.outcome
    rw [success]
  · intro e u failed
    rw [failed] at eqn
    exact ⟨eqn,(rollback _ _ _ _ eqn).1⟩

-- Failure injection at the host boundary is independent of reachability
-- in the current shared model (a successful read can preclude archival).
def tx (h : WasmStorage.Host SoroM) (bytes : WasmDecode.Bytes) :=
  handle h (WasmExecution.execute bytes name []) none

theorem failure_paths (d : Decodes bytes) (h : WasmStorage.Host SoroM)
    (s u : State) (v : Option WasmExpr.U) (read : raw (h.read key) s = (.ok v,u)) :
    let n := (v.getD 0).val + 1
    (¬ n < 2^32 → raw (tx h bytes) s = raw h.overflow u) ∧
    (n < 2^32 → ∀ e z,
      (raw (h.write key n) u = (.error e,z) ∨
        ∃ w, raw (h.write key n) u = (.ok (),w) ∧ raw (h.renew 50 100) w = (.error e,z)) →
      step (tx h bytes) s = (.error e,s) ∧
      SoroM.attempted (tx h bytes) s = z.trace.drop s.trace.length) := by
  let n := (v.getD 0).val + 1
  have eqn : raw (tx h bytes) s = raw (checkedUpdate h key 50 100 (v.getD 0).val) u := by
    rw [tx,(preservation h d).2,updateAction,raw_bind,read]
  constructor
  · intro large
    rw [eqn,checkedUpdate,ite_eq_right large]
  · intro small e z fault
    apply rollback
    rw [eqn,checkedUpdate,ite_eq_left small,raw_bind]
    rcases fault with bad | ⟨w,ok,bad⟩
    · rw [bad]
    · rw [ok]
      change raw (h.renew 50 100 >>= fun _ => pure (WasmExpr.pack n)) w = _
      rw [raw_bind,bad]

end CounterExecution
