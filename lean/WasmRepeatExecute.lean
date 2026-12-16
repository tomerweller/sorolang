import WasmLoop
import WasmExecute

namespace WasmRepeatExecute
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open WasmExpr WasmDecode WasmControl WasmExecute WasmLoop

-- The bounded-repeat dialect has one outer block and one loop. Remember
-- the continuation immediately after loop; br 0 restarts that continuation.
-- br_if 1 exits both labels. Calls execute in the ordinary word machine.
def run (fs : Table) : Nat → Ops → Ops → Machine
  | _,_,[],s,l => .ok s l
  | 0,_,_::_,_,_ => .invalid
  | n+1,head,(2,64)::c,s,l => run fs n head c s l
  | n+1,_,(3,64)::c,s,l => run fs n c c s l
  | n+1,head,(4,64)::c,v::s,l => run fs n head (if v = 0 then skip 0 c else c) s l
  | n+1,head,(13,1)::c,v::s,l => run fs n head (if v = 0 then c else skip 1 c) s l
  | n+1,head,(12,0)::_,s,l => run fs n head head s l
  | n+1,head,(11,_)::c,s,l => run fs n head c s l
  | n+1,head,(16,j)::c,s,l =>
    after (run fs n head c) (exec fs n [(16,j)] s l)
  | n+1,head,i::c,s,l => next (run fs n head c) i s l

def body (j : Nat) : Ops :=
  [(32,4),(32,2),(90,0),(13,1),(32,3),(32,4),(16,j),(33,3),
   (32,4),(66,4294967296),(124,0),(33,4),(12,0),(11,0),(11,0),(32,3),(11,0)]

-- Only a callee's result reaches the caller. In particular, the temporary
-- locals in the calling loop are not accessible from inside the callback.
def reframe (m : Locals) : Outcome → Outcome
  | .ok s _ => .ok s m
  | .trap => .trap
  | .invalid => .invalid

theorem change_caller (h : Stable fs [(16,j)] [i,a] l r) (m : Locals) :
    Stable fs [(16,j)] [i,a] m (reframe m r) := by
  obtain ⟨k,h⟩ := h
  refine ⟨k+1,?_⟩
  rintro (_|n) hn
  · omega
  rw [← h (n+1) (by omega)]
  cases n <;> simp only [exec,↓reduceIte] <;> split <;> try rfl
  all_goals
    unfold resume
    split <;> rfl

def Reaches (fs : Table) (j : Nat) (l : Locals) (r : Result) : Prop :=
  ∃ k, ∀ n, k ≤ n → observe (run fs n (body j) (body j) [] l) = r

private theorem back_edge (fs : Table) (head tail : Ops) (n v delta : Nat) (l : Locals) :
    run fs (n+6) head
      ((33,3)::(32,4)::(66,delta)::(124,0)::(33,4)::(12,0)::tail) [v] l =
      run fs n head head [] (update (update l 3 v) 4 ((l 4 + delta) % 2^64)) := by
  rfl

private theorem advance (l : Locals) (v delta modulus idx : Nat) (hi : l 4 = idx) :
    let m := update (update l 3 v) 4 ((l 4 + delta) % modulus)
    m 2 = l 2 ∧ m 4 = (idx + delta) % modulus ∧ m 3 = v := by
  subst idx
  exact ⟨rfl,rfl,rfl⟩

theorem iterations (h : Iter fs j limit i a r) (l : Locals)
    (hl : l 2 = limit) (hi : l 4 = i) (ha : l 3 = a) : Reaches fs j l r := by
  induction h generalizing l with
  | done ge =>
    refine ⟨7,?_⟩
    intro n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm]
    change observe (run fs (n+3) _ (if (if l 4 ≥ l 2 then 1 else 0 : Nat) = 0
      then (body j).drop 4 else skip 1 ((body j).drop 4)) [] l) = _
    rw [hi,hl,ite_eq_left ge,ite_eq_right (by decide)]
    cases n <;> exact congrArg (fun x => Result.ok [x]) ha
  | @trap idx acc lt call =>
    obtain ⟨k,cb⟩ := change_caller (stable_of_runs call) l
    refine ⟨k+7,?_⟩
    intro n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_right_comm]
    change observe (run fs (k+n+3) (body j) (if (if l 4 ≥ l 2 then 1 else 0 : Nat) = 0
      then (body j).drop 4 else skip 1 ((body j).drop 4)) [] l) = _
    rw [hi,hl,ite_eq_right (show ¬ idx ≥ limit by omega),ite_eq_left rfl]
    change observe (after _ (exec fs (k+n) [(16,j)] [l 4,l 3] l)) = _
    rw [hi,ha,cb (k+n) (by omega)]
    rfl
  | @more idx acc v r lt call _ ih =>
    obtain ⟨k,cb⟩ := change_caller (stable_of_runs call) l
    let m := update (update l 3 v) 4 ((l 4 + 2^32) % 2^64)
    have adv := advance l v (2^32) (2^64) idx hi
    obtain ⟨b,rest⟩ := ih m (adv.1.trans hl) adv.2.1 adv.2.2
    refine ⟨k+b+13,?_⟩
    intro n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_right_comm]
    change observe (run fs (k+b+n+9) (body j) (if (if l 4 ≥ l 2 then 1 else 0 : Nat) = 0
      then (body j).drop 4 else skip 1 ((body j).drop 4)) [] l) = _
    rw [hi,hl,ite_eq_right (show ¬ idx ≥ limit by omega),ite_eq_left rfl]
    change observe (after _ (exec fs (k+b+n+6) [(16,j)] [l 4,l 3] l)) = _
    rw [hi,ha,cb (k+b+n+6) (by omega)]
    change observe (run fs (k+b+n+6) (body j)
      [(33,3),(32,4),(66,4294967296),(124,0),(33,4),(12,0),(11,0),(11,0),(32,3),(11,0)] [v] l) = _
    rw [back_edge]
    exact rest (k+b+n) (by omega)

def execute (wasm name : WasmExpr.Bytes) (x y fuel : Nat) : Result :=
  match WasmDecode.parse wasm with
  | none => .invalid
  | some m =>
    match m.exports with
    | [(exported,j)] =>
      if exported = name ∧ m.imports = [] ∧ m.arities[j]? = some 2 then
        match m.bodies[j]? with
        | some (_,c) => observe (run m.bodies fuel [] c [] (frame x y))
        | none => .invalid
      else .invalid
    | _ => .invalid

private theorem guard_step (fs : Table) (n i : Nat) (tail : Ops) (l : Locals) :
    run fs (n+6) [] (u32Guard i ++ tail) [] l =
      if l i % 2^32 = 4 then run fs (n+1) [] tail [] l else .trap := by
  change run fs (n+1) [] (if (if l i % 2^32 = 4 then 0 else 1 : Nat) = 0
    then skip 0 ((0,0)::(11,0)::tail) else (0,0)::(11,0)::tail) [] l = _
  split <;> rfl

theorem converges (h : WasmLoop.Invokes wasm name x y r) :
    ∃ k, ∀ n, k ≤ n → execute wasm name x y n = r := by
  obtain ⟨m,parsed,imports,arities,index,j,exports,code,proof⟩ := h
  have arity : m.arities[index]? = some 2 := by
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp code
    simp [arities,lt]
  have init (n : Nat) : execute wasm name x y (n+18) =
      if x % 2^32 = 4 ∧ y % 2^32 = 4 then
        observe (run m.bodies n (body j) (body j) []
          (update (update (update (frame x y) 2 x) 3 y) 4 4))
      else .trap := by
    simp only [execute,parsed,exports,imports,arity,and_self,↓reduceIte,code,loopOps,List.append_assoc]
    rw [guard_step]
    change observe (if x % 2^32 = 4 then _ else _) = _
    by_cases hx : x % 2^32 = 4
    · rw [ite_eq_left hx,guard_step]
      change observe (if y % 2^32 = 4 then _ else _) = _
      by_cases hy : y % 2^32 = 4
      · rw [ite_eq_left hy,ite_eq_left ⟨hx,hy⟩]
        rfl
      · rw [ite_eq_right hy,ite_eq_right (by omega)]
        rfl
    · rw [ite_eq_right hx,ite_eq_right (by omega)]
      rfl
  split at proof
  · rename_i tags
    obtain ⟨k,rest⟩ := iterations proof (update (update (update (frame x y) 2 x) 3 y) 4 4)
      rfl rfl rfl
    refine ⟨k+18,?_⟩
    intro n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_right_comm,init,ite_eq_left tags]
    exact rest _ (by omega)
  · rename_i bad
    refine ⟨18,?_⟩
    intro n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm,init,ite_eq_right bad,proof]

def Verified (wasm name : WasmExpr.Bytes) (x y : Nat) (r : Result) : Prop :=
  WasmLoop.Invokes wasm name x y r ∧
  (∃ k, ∀ n, k ≤ n → execute wasm name x y n = r) ∧
  ∀ t, WasmLoop.Invokes wasm name x y t → r = t

theorem verify (h : WasmLoop.Invokes wasm name x y r) : Verified wasm name x y r := by
  refine ⟨h,converges h,?_⟩
  intro t ht
  obtain ⟨i,hi⟩ := converges h
  obtain ⟨j,hj⟩ := converges ht
  exact (hi (max i j) (by omega)).symm.trans (hj (max i j) (by omega))

end WasmRepeatExecute
