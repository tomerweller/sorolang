set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

-- An adjacent proof can supply a theorem but cannot discharge a claim by
-- postulating it. Check transitive dependencies, including imported axioms.
private def checkNative (name : Lean.Name) : Lean.CoreM Unit := do
  let axioms ← Lean.collectAxioms name
  for ax in axioms do
    unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "unexpected axiom {ax} in {name}"
  IO.println s!"checked {name}"

private theorem read_rule {s : State} {loc : Location} {read : State → Option α}
    {presence : Bool} {decode : Option (Val → Option α)} {p : Option α → State → Prop}
    (standalone : s.linked = false)
    (h : ∀ w, p (if loc.durability == 0 && expired s loc then none else read s)
      {s with trace := s.trace ++ [.read loc], toWorld := w}) :
    Ensures s (storageRead loc read presence decode) p := by
  unfold storageRead recordObs
  apply bind_rule
  apply get_rule
  dsimp only
  rw [standalone]
  soro_steps
  all_goals specialize h {s.toWorld with history := s.history ++ [.read loc]}
  all_goals rw [Bool.and_comm] at h; split at h <;> first | exact h | contradiction

private theorem default_rule {s : State} {v : Option α} {d : α} {p : α → State → Prop}
    (h : p (v.getD d) s) : Ensures s (readM v (pure d)) p := by
  cases v <;> apply pure_rule <;> exact h

private theorem require_rule {s : State} {a : Option α} {e : Failure} {p : α → State → Prop}
    (h : ∀ x, a = some x → p x s) : Ensures s (readM a (throw e)) p := by
  cases a with
  | none => apply throw_rule
  | some x => apply pure_rule; exact h x rfl

private theorem renew_rule {s : State} {loc : Location} {a b : Int} {p : Unit → State → Prop}
    (h : ∀ w ttl, p () {s with trace := s.trace ++ [.extend loc a b], toWorld := w, liveUntil := ttl}) :
    Ensures s (renew loc a b) p := by
  unfold renew recordObs
  soro_steps
  split <;> soro_steps
  all_goals exact h _ _

private theorem write_rule {s : State} {loc : Location} {v : Option Val} {p : Unit → State → Prop}
    (h : ∀ w ttl ac, p () {s with trace := s.trace ++ [.write loc v], toWorld := w, liveUntil := ttl, access := ac}) :
    Ensures s (storageWrite loc v) p := by
  unfold storageWrite recordObs
  soro_steps
  exact h _ _ _

-- No token law is assumed. The child may return any value and replace
-- the entire shared world; it cannot rewrite the caller's local auth log.
private theorem external_rule {s : State} {name : String} {args : List Val}
    {call : State → Reply α} {next : α → SoroM β} {p : β → State → Prop}
    (h : ∀ x w pending, Ensures {(observed s name args) with
      toWorld := w, pending := pending} (next x) p) :
    Ensures s (dispatch name args call >>= fun r => ordinary r >>= next) p := by
  refine ordinary_rule {pre := fun _ => True, post := fun _ _ _ => True, frame := fun _ _ => True} ?_ ?_
  · cases call (observed s name args) <;> simp [Method.holds]
  · exact fun x w pending _ _ => h x w pending

macro "native_steps" : tactic => `(tactic| (
  intros
  with_reducible repeat' first
    | (refine external_rule ?_; intro x w pending)
    | apply bind_rule
    | apply pure_rule
    | apply get_rule
    | apply modify_rule
    | apply throw_rule
    | (apply if_rule <;> intro)
    | (apply authorize_rule; intro w auth)
    | (apply read_rule; (first | assumption | rfl); intro w)
    | apply default_rule
    | (apply require_rule; intro x hx)
    | (apply renew_rule; intro w ttl)
    | (apply write_rule; intro w ttl ac)
  all_goals simp_all [observed, inRange]
  all_goals grind))
