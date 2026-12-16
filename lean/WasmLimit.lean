import WasmIncrement

namespace WasmLimit
open WasmExecution WasmDecode WasmIncrement
open WasmExpr (pack U)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def reject : Import := ([120],[53],1)
def imports := reads [reject,WasmStorage.put]
def errorWord (code : Nat) := code * 2^32 + 3
def store (k : Nat) : Ops := [(66,k),(32,3),(66,2),(16,3),(26,0),(32,3)]
def guardOps (limit code k : Nat) : Ops :=
  [(34,3),(66,pack limit),(88,0),(69,0),(4,64),(66,errorWord code),(16,2),
   (0,0),(11,0)] ++ store k
def image (name : Bytes) (k limit code : Nat) : Module :=
  ⟨imports,[0],[(name,4)],[(4,WasmStorage.readOps k ++ compute ++ guardOps limit code k ++ [(11,0)])]⟩

def commit (limit code k w : Nat) : Trace :=
  if w ≤ pack limit then .request WasmStorage.put [k,w,2] fun _ => .result w
  else .request reject [errorWord code] fun _ => .trap

theorem store_run (fuel k : Nat) (l : Locals) :
    run imports (fuel+7) (store k) [] l =
      .request WasmStorage.put [k,l 3,2] fun _ => .result (l 3) := by rfl

theorem guard_run (limit code k fuel : Nat) (l : Locals) (w : Nat) :
    run imports (fuel+23) (guardOps limit code k) [w] l = commit limit code k w := by
  refine Eq.trans (b := if (if (if w ≤ pack limit then 1 else 0 : Nat) = 0 then 1 else 0 : Nat) = 0
    then run imports (fuel+18) (store k) [] (update l 3 w)
    else .request reject [errorWord code] fun _ => .trap) ?_ ?_
  · rfl
  rw [store_run (fuel+11),commit]
  by_cases ok : w ≤ pack limit <;> simp [ok,update]

theorem execution (name : Bytes) (k limit code : Nat) :
    invoke (image name k limit code) name [] = requests k (commit limit code k) := by
  have lookup : ([(name,4)] : List Export).lookup name = some 4 := by simp
  unfold invoke image
  rw [lookup]
  exact run_stack (fuel := 23) (rest := [reject,WasmStorage.put])
    (tail := guardOps limit code k) (next := commit limit code k)
    k (fun _ => 0) (guard_run limit code k)

theorem terminates (k limit code : Nat) :
    Terminates (fun _ _ _ => True) (requests k (commit limit code k)) := by
  have step (w : Nat) : Terminates (fun _ _ _ => True) (inc (commit limit code k) w) := by
    unfold inc commit
    dsimp only
    repeat' first | exact .trap | exact .result | apply Terminates.request; intro v _ | split
  unfold requests
  repeat' first | exact .trap | apply step | apply Terminates.request; intro v _ | split

abbrev Host (m : Type → Type) := Runtime m (Option U)

variable {m : Type → Type} [Monad m] [LawfulMonad m]

structure Laws (h : Host m) (k code : Nat) (read : m (Option U))
    (store : Nat → m Unit) (overflow : m Nat) (failed : m (Nat × Option U)) : Prop where
  trap : h.trap = overflow
  has : h.call WasmStorage.hasKey [k,2] none =
    (do let old ← read; pure (old.isSome.toNat,old))
  fetch : ∀ x : U, h.call WasmStorage.fetch [k,2] (some x) = pure (pack x.val,none)
  put : ∀ x, x < 2^32 → h.call WasmStorage.put [k,pack x,2] none =
    (do store x; pure (2,none))
  fail : h.call reject [errorWord code] none = failed

variable {h : Host m} {read : m (Option U)} {writeCell : Nat → m Unit}
  {overflow : m Nat} {failed : m (Nat × Option U)}

def finish (limit : Nat) (writeCell : Nat → m Unit) (overflow : m Nat)
    (failed : m (Nat × Option U)) (x : U) : m Nat :=
  if x.val+1 < 2^32 then
    if x.val+1 ≤ limit then do writeCell (x.val+1); pure (pack (x.val+1))
    else failed >>= fun _ => overflow
  else overflow

theorem inc_ok (c : Laws h k code read writeCell overflow failed) (limit : Nat) (x : U) :
    play h (inc (commit limit code k) (pack x.val)) none =
      finish limit writeCell overflow failed x := by
  rw [inc_pack,finish]
  split
  · rename_i hx
    have le : pack (x.val+1) ≤ pack limit ↔ x.val+1 ≤ limit := by unfold pack; omega
    simp only [commit,le]
    split
    · simp only [play,c.put _ hx,bind_assoc,pure_bind]
    · simp only [play,c.fail,c.trap]
  · exact c.trap

theorem agreement (c : Laws h k code read writeCell overflow failed) (name : Bytes) (limit : Nat) :
    play h (invoke (image name k limit code) name []) none =
      (do let old ← read; finish limit writeCell overflow failed (old.getD 0)) := by
  rw [execution,requests,play,c.has]
  simp only [bind_assoc,pure_bind]
  apply congrArg (fun f => read >>= f)
  funext old
  cases old with
  | none =>
    simp only [Option.isSome_none,Bool.toNat_false,Nat.zero_mod,↓reduceIte,Option.getD]
    have e : 4 = pack (0 : U).val := rfl
    rw [e,inc_ok c]
  | some x =>
    have tag : pack x.val % 2^32 = 4 := by unfold pack; omega
    simp only [Option.isSome_some,Bool.toNat_true,show ¬ 1 % 2^32 = 0 by decide,
      ↓reduceIte,play,c.fetch,pure_bind,tag,Option.getD]
    exact inc_ok c limit x
end WasmLimit
