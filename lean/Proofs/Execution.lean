import SoroHost

namespace Soro.Proof

variable {s : σ} {m : Action σ ε α}

theorem bind_rule {f : α → Action σ ε β} {p : β → σ → Prop}
    (h : Ensures s m (fun x t => Ensures t (f x) p)) : Ensures s (m >>= f) p := by
  intro x t run
  unfold outcome at run
  rw [ExceptT.run_bind, StateT.run_bind] at run
  cases e : (ExceptT.run m).run s with
  | mk r u =>
    rw [e] at run
    cases r with
    | error => contradiction
    | ok y => exact h y u (by unfold outcome; rw [e]) x t run

theorem modify_rule {f : σ → σ} {p : Unit → σ → Prop}
    (h : p () (f s)) : Ensures s (modify f : Action σ ε Unit) p := by
  intro x t run
  change Except.ok ((),f s) = Except.ok (ε := ε) (x,t) at run
  cases run; exact h

theorem get_rule {p : σ → σ → Prop}
    (h : p s s) : Ensures s (get : Action σ ε σ) p := by
  intro x t run
  change Except.ok (s,s) = Except.ok (ε := ε) (x,t) at run
  cases run; exact h

theorem pure_rule {a : α} {p : α → σ → Prop}
    (h : p a s) : Ensures s (pure a : Action σ ε α) p := by
  intro x t run
  change Except.ok (a,s) = Except.ok (ε := ε) (x,t) at run
  cases run; exact h

theorem throw_rule {e : ε} {p : α → σ → Prop} : Ensures s (throw e) p := by
  intro x t run
  change Except.error e = Except.ok (x,t) at run
  contradiction

theorem if_rule {c : Prop} [Decidable c] {a b : Action σ ε α}
    {p : α → σ → Prop} (yes : c → Ensures s a p) (no : ¬c → Ensures s b p) :
    Ensures s (if c then a else b) p := by split <;> solve_by_elim

macro "soro_steps" : tactic => `(tactic|
  with_reducible repeat' first
  | apply bind_rule
  | apply pure_rule
  | apply get_rule
  | apply modify_rule
  | apply throw_rule
  | (apply if_rule <;> intro))

-- Give the generated rule and the verified method at the call site. Lean
-- infers the caller state, arguments, result type and continuation.
macro "soro_call " rule:ident " using " law:term : tactic => `(tactic|
  (try dsimp only
   refine $rule _ ($law) ?_))

def Preserves (inv : σ → Prop) (action : Action σ ε α) :=
  ∀ s, inv s → Ensures s action (fun _ t => inv t)

theorem Preserves.bind {inv : σ → Prop} {next : α → Action σ ε β}
    (a : Preserves inv m) (b : ∀ x, Preserves inv (next x)) :
    Preserves inv (m >>= next) := by
  intro s hs
  apply bind_rule
  exact fun x t ok => b x t (a s hs x t ok)

theorem Preserves.commit {inv : σ → Prop} (a : Preserves inv m) (hs : inv s) :
    inv (match outcome m s with | .ok (_,t) => t | .error _ => s) := by
  split
  · exact a s hs _ _ (by assumption)
  · exact hs

-- Authorization can consume credentials, but cannot edit contract storage.
theorem auth_effect {frame : Frame} {who : Address} {sc : Bool} {args : List Val} {w : World}
    (h : Auth.check frame who sc args = some w) :
    w.cells = frame.cells ∧
    w.history = frame.history ++ [.auth frame.self frame.entry who sc args] ∧
    w.installed = frame.installed ∧ w.assets = frame.assets := by
  unfold Auth.check at h
  split at h <;> simp [Option.bind_eq_some_iff, guard] at h
  all_goals grind

end Soro.Proof
