import WasmExpr

/- Finite derivations over decoded function bodies. The function table
   contains only two-argument, one-result functions and no imports.
   Branches and calls are interpreted at their actual instruction indices. -/
namespace WasmControl
open WasmExpr WasmDecode

abbrev Table := List WasmDecode.Body

def frame (a b : Nat) : Locals := fun i => if i = 0 then a else if i = 1 then b else 0

def cmp (op : UInt8) (a b : Nat) : Option Bool :=
  match op with
  | 81 => some (decide (a = b))
  | 82 => some (decide (a ≠ b))
  | 84 => some (decide (a < b))
  | 86 => some (decide (a > b))
  | 88 => some (decide (a ≤ b))
  | 90 => some (decide (a ≥ b))
  | _ => none

def resume (s : List Nat) (l : Locals) : Outcome → Outcome
  | .ok [v] _ => .ok (v::s) l
  | .trap => .trap
  | _ => .invalid

-- Restrict the fragments admitted at sequence boundaries. In particular
-- an unreachable instruction cannot hide an unmatched else or end.
inductive Linear : Ops → Prop
  | get (i) : Linear [(32,i)]
  | const (n) : Linear [(66,n)]
  | unpack : Linear [(66,32),(136,0)]
  | guard (i) : Linear (u32Guard i)
  | alu (op i) : Linear (arithmeticOps op i)
  | bits (op) : Linear (bitOps op)
  | seq : Linear a → Linear b → Linear (a ++ b)

inductive Balanced : Ops → Prop
  | linear : Linear c → Balanced c
  | call (j) : Balanced [(16,j)]
  | seq : Balanced a → Balanced b → Balanced (a ++ b)
  | branch (op : Cmp) : Balanced a → Balanced b →
      Balanced ([(comparison op,0),(4,126)] ++ a ++ [(5,0)] ++ b ++ [(11,0)])

inductive Runs (fs : Table) : Ops → List Nat → Locals → Outcome → Prop
  | straight (h : Linear c) : Runs fs c s l (block c s l)
  | seq (left : Runs fs a s l (.ok t m)) (right : Runs fs b t m r) :
      Runs fs (a ++ b) s l r
  | stop (left : Runs fs a s l .trap) (right : Balanced b) : Runs fs (a ++ b) s l .trap
  | call (lookup : fs[j]? = some (n,c ++ [(11,0)])) (sub : Runs fs c [] (frame x y) r) :
      Runs fs [(16,j)] (y::x::s) l (resume s l r)
  | branch (op : Cmp) (test : cmp (comparison op) x y = some v) (yes : Balanced a) (no : Balanced b)
      (arm : Runs fs (if v then a else b) s l r) :
      Runs fs ([(comparison op,0),(4,126)] ++ a ++ [(5,0)] ++ b ++ [(11,0)]) (y::x::s) l r

theorem balanced (base : Nat) (c : Code) : Balanced (instructions base c) := by
  induction c with
  | seq _ _ il ir => exact .seq il ir
  | branch _ _ _ il ir => exact .branch _ il ir
  | getFirst | getSecond => exact .linear (.get _)
  | const _ => exact .linear (.const _)
  | arithmetic _ _ => exact .linear (.alu _ _)
  | bits op => exact .linear (.bits op)
  | unpack => exact .linear .unpack
  | call _ | enter _ _ _ _ => exact .call _

def linked (fs : Table) (base : Nat) (hs : List Op) : Code → Bool
  | .seq a b | .branch _ a b => linked fs base hs a && linked fs base hs b
  | .enter j n body =>
    fs[j]? == some (n,instructions base body ++ [(11,0)]) && linked fs base hs body
  | .call j => match hs[j]? with
    | some op => fs[base+j]? == some (helperBody op)
    | none => false
  | _ => true

def Agrees (x y : Nat) : Result → Outcome → Prop
  | .ok t, .ok s l => t = s ∧ l 0 = x ∧ l 1 = y
  | .trap, .trap => True
  | _, _ => False

def Executes (fs : Table) (c : Ops) (s : List Nat) (l : Locals) (r : Result) :=
  ∃ out, Runs fs c s l out ∧ Agrees (l 0) (l 1) r out

theorem arithmetic (fs : Table) (op : Op) (i a b : Nat) (s : List Nat) (l : Locals) :
    Executes fs (arithmeticOps op (i+2)) (b::a::s) l (fast op (i+2) a b s) := by
  refine ⟨_, .straight (.alu op (i+2)), ?_⟩
  rw [arithmetic_execution, fast, checkedWord]
  cases alu op a b with
  | none => trivial
  | some v =>
    cases h : box v <;> simp [h, push, Agrees, update]

theorem helper_run (fs : Table) (j a b : Nat) (s : List Nat) (l : Locals) (op : Op)
    (lookup : fs[j]? = some (helperBody op)) :
    Executes fs [(16,j)] (b::a::s) l (fast op 2 (a >>> 32) (b >>> 32) s) := by
  obtain ⟨out,h,agree⟩ := arithmetic fs op 0 (a >>> 32) (b >>> 32) [] (frame a b)
  have start : Runs fs [(32,0),(66,32),(136,0),(32,1),(66,32),(136,0)] [] (frame a b)
      (.ok [b >>> 32,a >>> 32] (frame a b)) :=
    .straight (.seq (.seq (.get 0) .unpack) (.seq (.get 1) .unpack))
  refine ⟨_, .call lookup (.seq start h), ?_⟩
  unfold fast at agree ⊢
  cases e : checkedWord op (a >>> 32) (b >>> 32) <;> rw [e] at agree <;>
    cases out <;> simp [push, Agrees] at agree
  · trivial
  · rw [← agree.1]; exact ⟨rfl,rfl,rfl⟩

theorem simulate (fs : Table) (base : Nat) (hs : List Op) (c : Code)
    (links : linked fs base hs c = true) (s : List Nat) (l : Locals)
    (valid : runCode fast hs (l 0) (l 1) c s ≠ .invalid) :
    Executes fs (instructions base c) s l (runCode fast hs (l 0) (l 1) c s) := by
  induction c generalizing s l with
  | getFirst => exact ⟨_, .straight (.get 0), rfl,rfl,rfl⟩
  | getSecond => exact ⟨_, .straight (.get 1), rfl,rfl,rfl⟩
  | const n => exact ⟨_, .straight (.const n), rfl,rfl,rfl⟩
  | unpack =>
    match s with
    | [] => exact False.elim (valid rfl)
    | _::_ => exact ⟨_, .straight .unpack, rfl,rfl,rfl⟩
  | arithmetic op i =>
    match s with
    | _::_::_ => exact arithmetic fs op i _ _ _ _
    | [] | [_] => exact False.elim (valid rfl)
  | bits op =>
    match s with
    | _::_::_ => cases op <;> exact ⟨_, .straight (.bits _), rfl,rfl,rfl⟩
    | [] | [_] => exact False.elim (valid rfl)
  | call j =>
    match s with
    | b::a::s =>
      simp only [linked] at links
      cases h : hs[j]? <;> simp [h] at links
      simp only [runCode, h]
      exact helper_run fs _ a b s l _ links
    | [] | [_] => exact False.elim (valid rfl)
  | enter j n body ih =>
    match s with
    | b::a::s =>
      simp [linked] at links
      simp only [runCode] at valid ⊢
      have ok : runCode fast hs a b body [] ≠ .invalid := by
        intro eq; rw [eq] at valid; exact valid rfl
      obtain ⟨out,sub,agree⟩ := ih links.2 [] (frame a b) ok
      refine ⟨_, .call links.1 sub, ?_⟩
      change Agrees a b (runCode fast hs a b body []) out at agree
      cases h : runCode fast hs a b body [] <;> rw [h] at valid agree <;>
        cases out <;> simp [Agrees] at agree
      · obtain ⟨rfl,_,_⟩ := agree
        split at valid <;> try contradiction
        rename_i eq
        cases eq
        exact ⟨rfl,rfl,rfl⟩
      · trivial
    | [] | [_] => exact False.elim (valid rfl)
  | seq a b ia ib =>
    simp [linked] at links
    simp only [runCode] at valid ⊢
    have ok : runCode fast hs (l 0) (l 1) a s ≠ .invalid := by
      intro eq; rw [eq] at valid; exact valid rfl
    obtain ⟨out,left,agree⟩ := ia links.1 s l ok
    cases h : runCode fast hs (l 0) (l 1) a s <;> rw [h] at valid agree <;>
      cases out <;> simp [Agrees] at agree
    · obtain ⟨rfl,hx,hy⟩ := agree
      rw [← hx, ← hy] at valid
      obtain ⟨r,right,agree⟩ := ib links.2 _ _ valid
      rw [hx,hy] at agree
      exact ⟨_, .seq left right, agree⟩
    · exact ⟨_, .stop left (balanced base b), trivial⟩
  | branch op yes no iy ino =>
    match s with
    | b::a::s =>
      simp [linked] at links
      have eq : cmp (comparison op) a b = some (test op a b) := by cases op <;> rfl
      simp only [runCode] at valid ⊢
      split at valid <;> rename_i h
      · obtain ⟨out,arm,agree⟩ := iy links.1 s l valid
        refine ⟨out, .branch op eq (balanced base yes) (balanced base no) ?_, ?_⟩
        · rw [ite_eq_left h]; exact arm
        · rw [ite_eq_left h]; exact agree
      · obtain ⟨out,arm,agree⟩ := ino links.2 s l valid
        refine ⟨out, .branch op eq (balanced base yes) (balanced base no) ?_, ?_⟩
        · rw [ite_eq_right h]; exact arm
        · rw [ite_eq_right h]; exact agree
    | [] | [_] => exact False.elim (valid rfl)

def Invokes (wasm name : WasmExpr.Bytes) (x y : Nat) (result : Result) : Prop :=
  ∃ m : WasmDecode.Module, WasmDecode.parse wasm = some m ∧
    m.imports = [] ∧ m.arities = List.replicate m.bodies.length 2 ∧
    ∃ j n code, m.exports = [(name,j)] ∧ m.bodies[j]? = some (n,code ++ [(11,0)]) ∧
      Executes m.bodies code [] (frame x y) result

def resolved (m : WasmExpr.Module) (name : WasmExpr.Bytes) : Bool :=
  let d := m.decoded name
  d.arities == List.replicate d.bodies.length 2 &&
  d.bodies[m.before.length]? == some (m.locals,
    (u32Guard 0 ++ u32Guard 1 ++ instructions m.base m.code) ++ [(11,0)]) &&
  linked d.bodies m.base m.hs m.code

theorem invoke_correct {wasm name : WasmExpr.Bytes} {m : WasmExpr.Module}
    (parsed : WasmDecode.parse wasm = some (m.decoded name))
    (links : resolved m name = true) (x y : Nat)
    (valid : invoke m.hs m.code x y ≠ .invalid) :
    Invokes wasm name x y (invoke m.hs m.code x y) := by
  simp only [resolved, Bool.and_eq_true, beq_iff_eq] at links
  refine ⟨_,parsed,rfl,links.1.1,_,_,_,rfl,links.1.2,?_⟩
  let fs := (m.decoded name).bodies
  let l := frame x y
  have g (i : Nat) : Runs fs (u32Guard i) [] l
      (if l i % 2^32 = 4 then .ok [] l else .trap) := by
    rw [← guard_execution]
    exact .straight (.guard i)
  have first := g 0
  have second := g 1
  change Runs _ _ _ _ (if x % 2^32 = 4 then .ok [] l else .trap) at first
  change Runs _ _ _ _ (if y % 2^32 = 4 then .ok [] l else .trap) at second
  rw [invoke_eq] at valid ⊢
  by_cases hx : x % 2^32 = 4
  · rw [ite_eq_left hx] at first
    by_cases hy : y % 2^32 = 4
    · rw [ite_eq_left hy] at second
      rw [ite_eq_left ⟨hx,hy⟩] at valid ⊢
      obtain ⟨r,run,agree⟩ := simulate fs m.base m.hs m.code links.2 [] l valid
      exact ⟨r,.seq (.seq first second) run,agree⟩
    · rw [ite_eq_right hy] at second
      rw [ite_eq_right (by omega)]
      exact ⟨_,.stop (.seq first second) (balanced _ _),trivial⟩
  · rw [ite_eq_right hx] at first
    rw [ite_eq_right (by omega)]
    exact ⟨_,.stop (.stop first (.linear (.guard 1))) (balanced _ _),trivial⟩

end WasmControl
