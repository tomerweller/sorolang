import WasmIncrement
import WasmByteRequests
import WasmHost

namespace WasmEventRequests
open WasmExecution WasmDecode WasmIncrement
open WasmByteRequests (vectorFn pushFn)
open WasmExpr (pack U)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def eventFn : Import := ([120],[49],2)
def extra := [vectorFn,pushFn,eventFn]
def emit (a b : Nat) : Ops :=
  [(16,3),(66,a),(16,4),(66,b),(16,4),(32,3),(16,5),(26,0),(32,3)]
def image (name : Bytes) (k a b : Nat) : Module :=
  ⟨links extra,[0],[(name,6)],[(4,WasmStorage.readOps k ++ bump ++ write k ++ emit a b ++ [(11,0)])]⟩

def publish (a b w : Nat) : Trace :=
  .request vectorFn [] fun v => .request pushFn [v,a] fun x =>
    .request pushFn [x,b] fun topics => .request eventFn [topics,w] fun _ => .result w

def commit (k a b w : Nat) : Trace :=
  .request WasmStorage.put [k,w,2] fun _ => publish a b w

theorem emit_run (fuel a b : Nat) (l : Locals) :
    run (links extra) (fuel+10) (emit a b) [] l = publish a b (l 3) := by rfl

theorem tail_run (k a b fuel : Nat) (l : Locals) :
    run (links extra) (fuel+22) (write k ++ emit a b) [] l = commit k a b (l 3) := by
  rw [write_run (fuel+17)]
  simp only [emit_run (fuel+7),commit]

theorem start (name : Bytes) (k a b : Nat) :
    invoke (image name k a b) name [] =
      run (links extra) 53 (WasmStorage.readOps k ++ (bump ++ (write k ++ emit a b))) [] (fun _ => 0) := by
  have lookup : ([(name,6)] : List Export).lookup name = some 6 := by simp
  unfold invoke image
  rw [lookup]
  rfl

theorem execution (name : Bytes) (k a b : Nat) :
    invoke (image name k a b) name [] = requests k (commit k a b) := by
  rw [start]
  exact run_all (fuel := 22) (rest := extra) (tail := write k ++ emit a b)
    (next := commit k a b) k (fun _ => 0) (tail_run k a b)

theorem terminates (k a b : Nat) :
    Terminates (fun _ _ _ => True) (requests k (commit k a b)) := by
  unfold requests
  have done (w : Nat) : Terminates (fun _ _ _ => True) (commit k a b w) := by
    unfold commit publish
    repeat' first | exact .result | apply Terminates.request; intro v _
  have step (w : Nat) : Terminates (fun _ _ _ => True) (inc (commit k a b) w) := by
    unfold inc
    dsimp only
    split <;> first | apply done | exact .trap
  repeat' first | exact .trap | apply step | apply Terminates.request; intro v _ | split

structure Vectors where
  empty : Nat
  first : Nat
  both : Nat

-- A single logical observation represents the event, independent of
-- the intermediate handles used to construct its topics.
variable {m : Type → Type} [Monad m] [LawfulMonad m]
abbrev Host (m : Type → Type) := Runtime m (Option U)
structure Laws (h : Host m) (v : Vectors) (k a b : Nat) (read : m (Option U))
    (store log : Nat → m Unit) (overflow : m Nat) : Prop where
  trap : h.trap = overflow
  has : h.call WasmStorage.hasKey [k,2] none =
    (do let old ← read; pure (old.isSome.toNat,old))
  fetch : ∀ x : U, h.call WasmStorage.fetch [k,2] (some x) = pure (pack x.val,none)
  put : ∀ x, x < 2^32 → h.call WasmStorage.put [k,pack x,2] none =
    (do store x; pure (2,none))
  start : h.call vectorFn [] none = pure (v.empty,none)
  pushA : h.call pushFn [v.empty,a] none = pure (v.first,none)
  pushB : h.call pushFn [v.first,b] none = pure (v.both,none)
  send : ∀ x, x < 2^32 → h.call eventFn [v.both,pack x] none =
    (do log x; pure (2,none))

variable {h : Host m} {read : m (Option U)} {store log : Nat → m Unit} {overflow : m Nat}

theorem commit_ok (c : Laws h v k a b read store log overflow) (x : Nat) (hx : x < 2^32) :
    play h (commit k a b (pack x)) none = (do store x; log x; pure (pack x)) := by
  simp only [commit,publish,play,c.put x hx,c.start,c.pushA,c.pushB,c.send x hx,bind_assoc,pure_bind]

def finish (store log : Nat → m Unit) (overflow : m Nat) (x : U) : m Nat :=
  if x.val+1 < 2^32 then do store (x.val+1); log (x.val+1); pure (pack (x.val+1))
  else overflow

theorem inc_ok (c : Laws h v k a b read store log overflow) (x : U) :
    play h (inc (commit k a b) (pack x.val)) none = finish store log overflow x := by
  rw [inc_pack,finish]
  split
  · exact commit_ok c _ (by assumption)
  · exact c.trap

theorem agreement (c : Laws h v k a b read store log overflow) (name : Bytes) :
    play h (invoke (image name k a b) name []) none =
      (do let old ← read; finish store log overflow (old.getD 0)) := by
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
    exact inc_ok c x
end WasmEventRequests
