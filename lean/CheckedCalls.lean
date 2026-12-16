import WasmExpr

namespace CheckedCalls
open WasmExpr

-- The source table has references, not copies of callee bodies. The outer
-- Option distinguishes an unresolved call or exhausted derivation from
-- an arithmetic trap, which is a completed evaluation (some none).
inductive Term where
  | first | second | lit (v : U)
  | bin (op : Op) (l r : Term)
  | bits (op : Bits) (l r : Term)
  | branch (c : Cmp) (l r yes no : Term)
  | call (index : Nat) (l r : Term)
  | repeatCall (index : Nat)
  deriving DecidableEq

def erase : Expr → Term
  | .first => .first
  | .second => .second
  | .lit v => .lit v
  | .bin op l r => .bin op (erase l) (erase r)
  | .bits op l r => .bits op (erase l) (erase r)
  | .branch c l r y n => .branch c (erase l) (erase r) (erase y) (erase n)
  | .applyFn j l r _ => .call j (erase l) (erase r)

def linked (table : List Term) : Expr → Bool
  | .first | .second | .lit _ => true
  | .bin _ l r | .bits _ l r => linked table l && linked table r
  | .branch _ l r y n => linked table l && linked table r && linked table y && linked table n
  | .applyFn j l r b =>
    table[j]? == some (erase b) && linked table l && linked table r && linked table b

abbrev Outcome := Option (Option U)

def operands (left right : Outcome) (k : U → U → Outcome) : Outcome :=
  match left with
  | none => none
  | some none => some none
  | some (some a) => match right with
    | none => none
    | some none => some none
    | some (some b) => k a b

def iterate (step : U → U → Outcome) : Nat → Nat → U → Outcome
  | 0,_,a => some (some a)
  | n+1,i,a => do
    let result ← step a ⟨i % 2^32, Nat.mod_lt _ (by decide)⟩
    match result with
    | none => some none
    | some v => iterate step n (i+1) v

def run (table : List Term) : Nat → U → U → Term → Outcome
  | 0,_,_,_ => none
  | _+1,x,_,.first => some (some x)
  | _+1,_,y,.second => some (some y)
  | _+1,_,_,.lit v => some (some v)
  | n+1,x,y,.repeatCall j => do
    let body ← table[j]?
    iterate (fun a i => run table n a i body) x.val 0 y
  | n+1,x,y,.bin op l r =>
    operands (run table n x y l) (run table n x y r) fun a b => some (arith op a b)
  | n+1,x,y,.bits op l r =>
    operands (run table n x y l) (run table n x y r) fun a b => some (some (bitValue op a b))
  | n+1,x,y,.branch c l r yes no =>
    operands (run table n x y l) (run table n x y r) fun a b =>
      run table n x y (if test c a.val b.val then yes else no)
  | n+1,x,y,.call j l r =>
    operands (run table n x y l) (run table n x y r) fun a b => do
      let body ← table[j]?
      run table n a b body

def depth : Expr → Nat
  | .first | .second | .lit _ => 1
  | .bin _ l r | .bits _ l r => 1 + max (depth l) (depth r)
  | .branch _ l r y n => 1 + max (max (depth l) (depth r)) (max (depth y) (depth n))
  | .applyFn _ l r b => 1 + max (max (depth l) (depth r)) (depth b)

theorem resolves (table : List Term) (e : Expr) (h : linked table e = true)
    (x y : U) (fuel : Nat) (bound : depth e ≤ fuel) :
    run table fuel x y (erase e) = some (eval x y e) := by
  induction e generalizing x y fuel <;> cases fuel <;> simp only [depth] at bound
  all_goals try omega
  case first.succ | second.succ | lit.succ => rfl
  case bin.succ op l r il ir n | bits.succ op l r il ir n =>
    simp only [linked, Bool.and_eq_true] at h
    rw [erase, run, il h.1 x y n (by omega), ir h.2 x y n (by omega), eval]
    cases eval x y l <;> cases eval x y r <;> rfl
  case applyFn.succ j l r b il ir ib n =>
    simp only [linked, Bool.and_eq_true, beq_iff_eq] at h
    rw [erase, run, il h.1.1.2 x y n (by omega), ir h.1.2 x y n (by omega), eval]
    cases eval x y l <;> cases eval x y r <;> try rfl
    simp only [operands, h.1.1.1, Option.bind_eq_bind, Option.bind_some]
    exact ib h.2 _ _ n (by omega)
  case branch.succ c l r yes no il ir iy ino n =>
    simp only [linked, Bool.and_eq_true] at h
    rw [erase, run, il h.1.1.1 x y n (by omega), ir h.1.1.2 x y n (by omega), eval]
    cases eval x y l <;> cases eval x y r <;> try rfl
    simp only [operands, Option.bind_eq_bind, Option.bind_some]
    split
    · exact iy h.1.2 x y n (by omega)
    · exact ino h.2 x y n (by omega)

end CheckedCalls
