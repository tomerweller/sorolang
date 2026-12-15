import WideCompare
namespace PointGuards
open WasmExecution WasmDecode WideCompare
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def fail : Import := ([120],[53],1)
def errorWord (n : Nat) := n * 2^32 + 3
def reject (e : Nat) := Trace.request fail [errorWord e] fun _ => .trap
def ensure (op : UInt8) (err stop : Nat) (tail : Ops) : Ops :=
  [(op,0),(4,64),(66,errorWord err),(16,stop),(0,0),(11,0)] ++ tail
def check (t : Test) (a b : Nat) (k : Nat → Trace) := compareTrace t a b k k
def loadCmp (a b j fn : Nat) (t : Test) (tail : Ops) :=
  (32,a)::(32,b)::(ops t j fn ++ tail)

variable {is : List Import} {fn stop : Nat}

theorem cmp_run (link : is[fn]? = some cmp) (t : Test) (f j a b : Nat)
    (tail : Ops) (l : Locals) (next : Nat → Trace)
    (cont : ∀ extra w, run is (f+extra) tail [w] (saved l j a b) = next w) :
    run is (f+13) (ops t j fn ++ tail) [b,a] l = check t a b next := by
  rw [runs link t f j a b tail [] l,check]
  rw [funext (cont 2)]
  exact congrArg (compareTrace t a b next) (funext (cont 0))

theorem two (is : List Import) (f a b : Nat) (tail : Ops) (l : Locals) :
    run is (f+2) ((32,a)::(32,b)::tail) [] l = run is f tail [l b,l a] l := rfl
theorem wrap (is : List Import) (f v : Nat) (tail : Ops) (l : Locals) :
    run is (f+1) ((173,0)::tail) [v] l = run is f tail [v%2^32] l := rfl
theorem load_run (link : is[fn]? = some cmp) (t : Test) (f j a b : Nat)
    (tail : Ops) (l : Locals) (next : Nat → Trace)
    (cont : ∀ extra w, run is (f+extra) tail [w] (saved l j (l a) (l b)) = next w) :
    run is (f+15) (loadCmp a b j fn t tail) [] l = check t (l a) (l b) next := by
  rw [loadCmp,two is (f+13)]
  exact cmp_run link t f j _ _ tail l next cont

theorem ensure_step (is : List Import) (op : UInt8) (test : op = 69 ∨ op = 80)
    (f e stop w : Nat) (tail : Ops) (l : Locals) :
    run is (f+3) (ensure op e stop tail) [w] l =
      if w = 0 then run is f ((16,stop)::(0,0)::tail) [errorWord e] l
      else run is (f+1) tail [] l := by
  refine Eq.trans (b := if (if w = 0 then 1 else 0 : Nat) = 0 then run is (f+1) tail [] l
    else run is f ((16,stop)::(0,0)::tail) [errorWord e] l) ?_ ?_
  · rcases test with rfl|rfl <;> rfl
  by_cases eq : w = 0 <;> simp [eq]

theorem ensure_run (link : is[stop]? = some fail) (op : UInt8) (test : op = 69 ∨ op = 80)
    (f e w : Nat) (tail : Ops) (l : Locals) :
    run is (f+5) (ensure op e stop tail) [w] l =
      if w = 0 then reject e else run is (f+3) tail [] l := by
  rw [ensure_step is op test (f+2)]
  split
  · rw [run_succ,transition,link]; rfl
  · rfl

-- For the nonzero check the second coordinate runs only on false.
-- For the two range checks it runs only on true.
def choose (either : Bool) (j slot fn : Nat) (tail : Ops) : Ops :=
  let rhs := loadCmp 2 slot j fn (if either then .ne else .lt) [(173,0)]
  if either then [(4,126),(66,1),(5,0)] ++ rhs ++ (11,0)::tail
  else (4,126)::(rhs ++ [(5,0),(66,0),(11,0)] ++ tail)
def guardOps (either : Bool) (j slot fn stop err : Nat) (tail : Ops) :=
  loadCmp 1 slot j fn (if either then .ne else .lt)
    (choose either (j+2) slot fn (ensure 80 err stop tail))
def guardTrace (either : Bool) (x y z err : Nat) (next : Trace) :=
  let t := if either then Test.ne else .lt
  check t x z fun w =>
    if (w = 0) = (either = true) then check t y z fun v =>
      if v%2^32 = 0 then reject err else next
    else if either then next else reject err

theorem choose_step (is : List Import) (either : Bool) (f j slot fn w : Nat)
    (tail : Ops) (l : Locals) :
    run is (f+1) (choose either j slot fn tail) [w] l =
    if (w = 0) = (either = true) then run is f
      (loadCmp 2 slot j fn (if either then .ne else .lt) ((173,0)::tail)) [] l
    else run is f ((66,either.toNat)::tail) [] l := by
  cases either <;> simp only [choose,Bool.false_eq_true,↓reduceIte,eq_iff_iff,iff_false,iff_true]
  · rw [ite_not]; rfl
  · rfl

theorem guard_run (link : is[fn]? = some cmp) (abort : is[stop]? = some fail)
    (either : Bool) (f j slot err : Nat) (tail : Ops) (l : Locals) (next : Trace)
    (sep : slot < j) (low : 2 < j)
    (cont : ∀ extra (u : Locals), (∀ n, n < j → u n = l n) → run is (f+extra) tail [] u = next) :
    run is (f+37) (guardOps either j slot fn stop err tail) [] l =
      guardTrace either (l 1) (l 2) (l slot) err next := by
  let t := if either then Test.ne else .lt
  let u := saved l j (l 1) (l slot)
  have keep : ∀ n, n < j → u n = l n := by
    intro n hn
    simp [u,saved,update,show n ≠ j by omega,show n ≠ j+1 by omega]
  unfold guardOps guardTrace
  apply load_run link t (f+22)
  intro extra w
  rw [show f+22+extra = (f+extra+21)+1 by omega,choose_step]
  split
  · conv => rhs; rw [← keep 2 low,← keep slot sep]
    apply load_run link t (f+extra+6)
    intro more v
    let r := saved u (j+2) (u 2) (u slot)
    have kept : ∀ n, n < j → r n = l n := by
      intro n hn
      simp [r,saved,update,show n ≠ j+2 by omega,show n ≠ j+2+1 by omega,keep n hn]
    rw [show f+extra+6+more = f+(extra+more)+5+1 by omega]
    rw [wrap,ensure_run abort 80 (.inr rfl),Nat.add_assoc f,cont _ r kept]
  · rw [constant is (f+extra+20),ensure_run abort 80 (.inr rfl) (f+extra+15),show f+extra+15+3 = f+(extra+18) by omega,
      cont _ u keep]
    cases either <;> rfl
end PointGuards
