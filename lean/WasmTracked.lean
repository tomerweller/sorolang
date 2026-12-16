import WasmExecution

namespace WasmExecution
variable {m : Type → Type} [Monad m]

-- The VM still has a single unreachable trap. This adapter permits a
-- logical failure label to depend on the preceding host requests.
def playTracked (h : Runtime m σ) (trap : σ → m Nat) : Trace → σ → m Nat
  | .result w, _ => pure w
  | .trap, s => trap s
  | .invalid, _ | .exhausted, _ => h.invalid
  | .request fn args k, s => do
    let (w,t) ← h.call fn args s
    playTracked h trap (k w) t

theorem constant_trap (h : Runtime m σ) (t : Trace) (s : σ) :
    playTracked h (fun _ => h.trap) t s = play h t s := by
  induction t generalizing s with
  | request fn args k ih => simp only [playTracked,play,ih]
  | _ => rfl
end WasmExecution
