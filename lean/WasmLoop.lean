import WasmControl

namespace WasmLoop
open WasmExpr WasmControl

-- A bounded loop with a two-argument u32 callback. Slots 2, 3 and 4
-- hold the immutable limit, accumulator and tagged index respectively.
def loopOps (j : Nat) : Ops :=
  u32Guard 0 ++ u32Guard 1 ++
  [(32,0),(33,2),(32,1),(33,3),(66,4),(33,4),(2,64),(3,64),
   (32,4),(32,2),(90,0),(13,1),(32,3),(32,4),(16,j),(33,3),
   (32,4),(66,4294967296),(124,0),(33,4),(12,0),(11,0),(11,0),(32,3),(11,0)]

def loopBytes (j : Nat) : Bytes :=
  sized ([1,3,126,32,0,167,65,4,71,4,64,0,11,32,1,167,65,4,71,4,64,0,11,
    32,0,33,2,32,1,33,3,66,4,33,4,2,64,3,64,32,4,32,2,90,13,1,32,3,32,4,16] ++
    leb j ++ [33,3,32,4] ++ const64 (2^32) ++ [124,33,4,12,0,11,11,32,3,11])

def binary (name a b : Bytes) (hs : List Op) (before after : List Expr) (j : Nat) : Bytes :=
  let base := before.length + 1 + after.length
  let priv := fun e => functionBytes base (slots hs e) (lower hs e 0) false
  moduleBytes name a b before.length
    (before.map priv ++ [loopBytes j] ++ after.map priv ++ hs.map helper)

-- A derivation contains one back-edge per completed callback. An exit
-- takes br_if 1; a failed callback propagates without a back-edge.
inductive Iter (fs : Table) (j limit : Nat) : Nat → Nat → Result → Prop
  | done (ge : idx ≥ limit) : Iter fs j limit idx acc (.ok [acc])
  | trap (lt : idx < limit)
      (call : Runs fs [(16,j)] [idx,acc] (frame limit acc) .trap) :
      Iter fs j limit idx acc .trap
  | more (lt : idx < limit)
      (call : Runs fs [(16,j)] [idx,acc] (frame limit acc) (.ok [v] (frame limit acc)))
      (rest : Iter fs j limit ((idx+2^32)%2^64) v r) :
      Iter fs j limit idx acc r

def fold (e : Expr) : Nat → Nat → U → Option U
  | 0, _, a => some a
  | n+1, i, a => do
    let idx : U := ⟨i % 2^32, Nat.mod_lt _ (by decide)⟩
    fold e n (i+1) (← eval a idx e)

structure Callback (fs : Table) (base j : Nat) (hs : List Op) (e : Expr) : Prop where
  body : fs[j]? = some (slots hs e, instructions base (lower hs e 0) ++ [(11,0)])
  links : linked fs base hs (lower hs e 0) = true

theorem call_correct (fs : Table) (base j : Nat) (hs : List Op) (e : Expr)
    (cb : Callback fs base j hs e) (a i : U) (l : WasmDecode.Locals) :
    Runs fs [(16,j)] [pack i.val,pack a.val] l
      (match eval a i e with
       | none => .trap
       | some v => .ok [pack v.val] l) := by
  have eq := expression hs a i e 0 []
  have ok : runCode fast hs (pack a.val) (pack i.val) (lower hs e 0) [] ≠ .invalid := by
    rw [eq]; cases eval a i e <;> intro h <;> cases h
  obtain ⟨out,run,agree⟩ := simulate fs base hs _ cb.links [] (frame (pack a.val) (pack i.val)) ok
  change Agrees _ _ (runCode fast hs (pack a.val) (pack i.val) _ []) out at agree
  rw [eq] at agree
  cases h : eval a i e <;> rw [h] at agree <;> cases out <;>
    simp [push, encoded, Agrees] at agree
  · exact .call cb.body run
  · rw [← agree.1] at run
    exact .call cb.body run

theorem loop_correct (fs : Table) (base j : Nat) (hs : List Op) (e : Expr)
    (cb : Callback fs base j hs e) (limit : U) (n i : Nat) (a : U)
    (bound : i+n = limit.val) :
    Iter fs j (pack limit.val) (pack i) (pack a.val) (push (encoded (fold e n i a)) []) := by
  induction n generalizing i a with
  | zero =>
    exact .done (by unfold pack; omega)
  | succ n ih =>
    have lt : pack i < pack limit.val := by unfold pack; omega
    have inc : (pack i + 2^32) % 2^64 = pack (i+1) := by unfold pack; omega
    let idx : U := ⟨i % 2^32, Nat.mod_lt _ (by decide)⟩
    have call := call_correct fs base j hs e cb a idx (frame (pack limit.val) (pack a.val))
    rw [show idx.val = i by exact Nat.mod_eq_of_lt (by omega)] at call
    change Iter _ _ _ _ _ (push (encoded (do fold e n (i+1) (← eval a idx e))) [])
    cases h : eval a idx e <;> rw [h] at call
    · exact .trap lt call
    · refine .more lt call ?_
      rw [inc]
      exact ih _ _ (by omega)

def Invokes (wasm name : Bytes) (x y : Nat) (r : Result) : Prop :=
  ∃ m : WasmDecode.Module, WasmDecode.parse wasm = some m ∧ m.imports = [] ∧
    m.arities = List.replicate m.bodies.length 2 ∧
    ∃ index j, m.exports = [(name,index)] ∧ m.bodies[index]? = some (3,loopOps j) ∧
      (if x % 2^32 = 4 ∧ y % 2^32 = 4 then Iter m.bodies j x 4 y r else r = .trap)

end WasmLoop
