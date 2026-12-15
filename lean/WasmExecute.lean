import WasmControl

namespace WasmExecute
open WasmExpr WasmDecode WasmControl

-- Find the next else/end at the current nesting level. Conditions are
-- consumed from the operand stack; the interpreter has no branch witness.
def skip : Nat → Ops → Ops
  | _,[] => []
  | d,(i,_)::xs =>
    if i = 4 then skip (d+1) xs
    else if i = 11 then if d = 0 then xs else skip (d-1) xs
    else if i = 5 ∧ d = 0 then xs else skip d xs

def after (k : Machine) : Outcome → Outcome
  | .ok s l => k s l
  | .trap => .trap
  | .invalid => .invalid

-- Fuel bounds interpreter recursion, not the host budget. A call reads
-- the decoded table, executes with fresh locals and restores the caller.
def exec (fs : Table) : Nat → Ops → Machine
  | _,[],s,l => .ok s l
  | 0,_::_,_,_ => .invalid
  | n+1,(i,j)::c,s,l =>
    if i = 16 then
      match fs[j]?,s with
      | some (_,body),y::x::rest =>
        after (exec fs n c) (resume rest l (exec fs n body [] (frame x y)))
      | _,_ => .invalid
    else if i = 4 then
      match s with
      | v::rest => exec fs n (if v = 0 then skip 0 c else c) rest l
      | [] => .invalid
    else if i = 5 then exec fs n (skip 0 c) s l
    else if i = 11 then exec fs n c s l
    else next (exec fs n c) (i,j) s l

def Stable (fs : Table) (c : Ops) (s : List Nat) (l : Locals) (out : Outcome) :=
  ∃ bound, ∀ n, bound ≤ n → exec fs n c s l = out

def Continues (fs : Table) (tail : Ops) (r out : Outcome) : Prop :=
  match r with
  | .ok s l => Stable fs tail s l out
  | .trap => out = .trap
  | .invalid => out = .invalid

def Prefix (fs : Table) (c : Ops) (s : List Nat) (l : Locals) (r : Outcome) :=
  ∀ tail out, Continues fs tail r out → Stable fs (c ++ tail) s l out

-- The only structured instruction inside a straight-line block is
-- if-unreachable-end. Separate it from the ordinary numeric instructions.
inductive Flat : Ops → Prop
  | nil : Flat []
  | op (h : i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 11 ∧ i ≠ 16) (t : Flat c) : Flat ((i,v)::c)
  | guard (t : Flat c) : Flat ((4,64)::(0,0)::(11,0)::c)

theorem Flat.append (x : Flat a) (y : Flat b) : Flat (a ++ b) := by
  induction x with
  | nil => exact y
  | op h _ ih => exact .op h ih
  | guard _ ih => exact .guard ih

theorem flat (h : Linear c) : Flat c := by
  induction h with
  | seq _ _ ia ib => exact ia.append ib
  | bits op =>
    cases op <;> simp only [bitOps] <;>
      repeat first | exact .nil | apply Flat.op; decide
  | alu op i =>
    cases op <;> simp only [arithmeticOps,opcode] <;>
      repeat first | exact .nil | apply Flat.guard | apply Flat.op; decide
  | get | const | unpack | guard =>
    try unfold u32Guard
    repeat first | exact .nil | apply Flat.guard | apply Flat.op; decide

theorem skip_flat (h : Flat c) (d : Nat) (tail : Ops) :
    skip d (c ++ tail) = skip d tail := by
  induction h with
  | nil => rfl
  | guard _ ih => exact ih
  | op h _ ih =>
    simp [skip,h.1,h.2.1,h.2.2.1,ih]

theorem skip_balanced (h : Balanced c) (d : Nat) (tail : Ops) :
    skip d (c ++ tail) = skip d tail := by
  induction h generalizing d tail with
  | linear h => exact skip_flat (flat h) d tail
  | call => cases d <;> rfl
  | seq _ _ ia ib => rw [List.append_assoc, ia, ib]
  | branch op _ _ ia ib =>
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    cases op <;> simp [comparison,skip,ia,ib]

theorem next_after (k : Machine) (i : Instruction) (s : List Nat) (l : Locals) :
    next k i s l = after k (next Outcome.ok i s l) := by
  unfold next
  split <;> first | rfl | split <;> rfl

theorem stable_step {f : Nat → Outcome} (h : ∀ n, exec fs (n+1) c s l = f n)
    (tail : ∃ b, ∀ n, b ≤ n → f n = out) : Stable fs c s l out := by
  obtain ⟨b,hb⟩ := tail
  refine ⟨b+1,?_⟩
  rintro (_|n) hn
  · omega
  · rw [h]; exact hb n (by omega)

theorem flat_prefix (fs : Table) (h : Flat c) (s : List Nat) (l : Locals) :
    Prefix fs c s l (block c s l) := by
  induction h generalizing s l with
  | nil => intro tail out cont; exact cont
  | @op i c v h _ ih =>
    intro tail out cont
    have eq : block ((i,v)::c) s l = next (block c) (i,v) s l := by
      rw [block.eq_3 _ _ (fun _ _ _ eq _ => h.1 (congrArg Prod.fst eq))]
    rw [eq,next_after] at cont
    apply stable_step (f := fun n => after (exec fs n (c ++ tail)) (next Outcome.ok (i,v) s l))
    · intro n; simp [exec,h.1,h.2.1,h.2.2.1,h.2.2.2,← next_after]
    · cases e : next Outcome.ok (i,v) s l <;> rw [e] at cont
      · exact ih _ _ tail out cont
      · exact ⟨0,fun _ _ => Eq.symm cont⟩
      · exact ⟨0,fun _ _ => Eq.symm cont⟩
  | @guard c _ ih =>
    intro tail out cont
    cases s with
    | nil => exact ⟨1,by rintro (_|n) hn; omega; exact Eq.symm cont⟩
    | cons a s =>
      by_cases ha : a = 0
      · subst a
        exact stable_step (f := fun n => exec fs n (c ++ tail) s l) (fun _ => rfl)
          (ih s l tail out cont)
      · simp [block,ha,Continues] at cont
        refine ⟨2,?_⟩
        rintro (_|_|n) hn
        · omega
        · omega
        · simp [exec,ha,next,cont]

theorem end_stable (h : Stable fs c s l out) :
    Stable fs ((11,0)::c) s l out :=
  stable_step (f := fun n => exec fs n c s l) (fun _ => rfl) h

theorem else_stable (h : Stable fs tail s l out) (b : Balanced c) :
    Stable fs ((5,0)::(c ++ (11,0)::tail)) s l out := by
  apply stable_step (f := fun n => exec fs n tail s l) _ h
  intro n
  change exec fs n (skip 0 (c ++ (11,0)::tail)) s l = _
  rw [skip_balanced b]
  rfl

theorem cmp_step (op : Cmp) (h : cmp (comparison op) x y = some v)
    (k : Machine) (s : List Nat) (l : Locals) :
    next k (comparison op,0) (y::x::s) l = k (v.toNat::s) l := by
  cases op <;> cases v <;> simp [cmp,comparison] at h <;>
    simp [next,comparison,h] <;> split <;> first | rfl | omega

theorem prefix_of_runs (h : Runs fs c s l r) : Prefix fs c s l r := by
  induction h with
  | straight h => exact flat_prefix _ (flat h) _ _
  | seq _ _ ia ib =>
    intro tail out cont
    rw [List.append_assoc]
    exact ia _ _ (ib tail out cont)
  | stop _ _ ia =>
    intro tail out cont
    rw [List.append_assoc]
    exact ia _ _ cont
  | @call j n body x y r stack locals lookup _ ih =>
    intro tail out cont
    have sub : Stable fs (body ++ [(11,0)]) [] (frame x y) r := by
      apply ih
      cases r with
      | ok s l => exact end_stable (c := []) ⟨0,fun m _ => by cases m <;> rfl⟩
      | trap | invalid => rfl
    obtain ⟨bound,sub⟩ := sub
    have rest : ∃ k, ∀ m, k ≤ m → after (exec fs m tail) (resume stack locals r) = out := by
      cases e : resume stack locals r <;> rw [e] at cont
      · exact cont
      · exact ⟨0,fun _ _ => Eq.symm cont⟩
      · exact ⟨0,fun _ _ => Eq.symm cont⟩
    obtain ⟨k,rest⟩ := rest
    refine ⟨max bound k + 1,?_⟩
    rintro (_|m) hm
    · omega
    · simp only [List.cons_append,List.nil_append,exec,↓reduceIte,lookup]
      rw [sub m (by omega)]
      exact rest m (by omega)
  | @branch x y v a b s l r op test yes no _ ih =>
    intro tail out cont
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    apply stable_step (f := fun n =>
      exec fs n ((4,126)::(a ++ (5,0)::(b ++ (11,0)::tail))) (v.toNat::s) l)
    · intro n
      rw [← cmp_step op test (exec fs n ((4,126)::(a ++ (5,0)::(b ++ (11,0)::tail)))) s l]
      cases op <;> rfl
    cases v with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at ih
      apply stable_step (f := fun n => exec fs n (b ++ (11,0)::tail) s l)
      · intro n
        change exec fs n (skip 0 (a ++ (5,0)::(b ++ (11,0)::tail))) s l = _
        rw [skip_balanced yes]
        rfl
      apply ih
      cases r with
      | ok => exact end_stable cont
      | trap | invalid => exact cont
    | true =>
      simp only [↓reduceIte] at ih
      apply stable_step (f := fun n => exec fs n (a ++ (5,0)::(b ++ (11,0)::tail)) s l)
      · intro n; rfl
      apply ih
      cases r with
      | ok => exact else_stable cont no
      | trap | invalid => exact cont

theorem stable_of_runs (h : Runs fs c s l r) : Stable fs c s l r := by
  have p := prefix_of_runs h [] r
  rw [List.append_nil] at p
  apply p
  cases r with
  | ok => exact ⟨0,fun m _ => by cases m <;> rfl⟩
  | trap | invalid => rfl

theorem deterministic (a : Runs fs c s l x) (b : Runs fs c s l y) : x = y := by
  obtain ⟨i,hi⟩ := stable_of_runs a
  obtain ⟨j,hj⟩ := stable_of_runs b
  exact (hi (max i j) (by omega)).symm.trans (hj (max i j) (by omega))

def observe : Outcome → Result
  | .ok s _ => .ok s
  | .trap => .trap
  | .invalid => .invalid

def execute (wasm name : WasmExpr.Bytes) (x y fuel : Nat) : Result :=
  match WasmDecode.parse wasm with
  | none => .invalid
  | some m =>
    match m.exports with
    | [(exported,j)] =>
      if exported = name ∧ m.imports = [] ∧ m.arities[j]? = some 2 then
        match m.bodies[j]? with
        | some (_,body) => observe (exec m.bodies fuel body [] (frame x y))
        | none => .invalid
      else .invalid
    | _ => .invalid

def Converges (wasm name : WasmExpr.Bytes) (x y : Nat) (result : Result) : Prop :=
  result ≠ .invalid ∧ ∃ bound, ∀ n, bound ≤ n → execute wasm name x y n = result

theorem converges (h : Invokes wasm name x y r) : Converges wasm name x y r := by
  obtain ⟨m,parsed,imports,arities,j,locals,c,exports,body,out,run,agree⟩ := h
  have arity : m.arities[j]? = some 2 := by
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp body
    simp [arities, lt]
  have stable : Stable m.bodies (c ++ [(11,0)]) [] (frame x y) out := by
    apply prefix_of_runs run
    cases out with
    | ok => exact end_stable (c := []) ⟨0, fun n _ => by cases n <;> rfl⟩
    | trap | invalid => rfl
  obtain ⟨k,hk⟩ := stable
  have correct : r ≠ .invalid ∧ observe out = r := by
    cases r <;> cases out <;> simp [Agrees,observe] at agree ⊢
    exact agree.1.symm
  refine ⟨correct.1,k,?_⟩
  intro n enough
  simp only [execute,parsed,exports,imports,arity,and_self,↓reduceIte,body,hk n enough,correct.2]

theorem unique (a : Invokes wasm name x y r) (b : Invokes wasm name x y t) : r = t := by
  obtain ⟨_,i,hi⟩ := converges a
  obtain ⟨_,j,hj⟩ := converges b
  exact (hi (max i j) (by omega)).symm.trans (hj (max i j) (by omega))

def Verified (wasm name : WasmExpr.Bytes) (x y : Nat) (r : Result) : Prop :=
  Invokes wasm name x y r ∧ Converges wasm name x y r ∧
  ∀ t, Invokes wasm name x y t → r = t

theorem verify (h : Invokes wasm name x y r) : Verified wasm name x y r :=
  ⟨h,converges h,fun _ => unique h⟩

end WasmExecute
