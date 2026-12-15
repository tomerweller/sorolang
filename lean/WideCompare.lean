import WasmExecution
namespace WideCompare
open WasmDecode WasmExecution
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

-- Equal-type unsigned integers use the immediate path only when neither
-- operand has the object bit. Object identifiers themselves are unordered.
inductive Test where
  | eq | ne | lt
  deriving DecidableEq

def cmp : Import := ([120],[48],2)
def direct : Test → UInt8
  | .eq => 81
  | .ne => 82
  | .lt => 84
def boxed : Test → UInt8
  | .lt => 83
  | t => direct t
def result (t : Test) (x y : Nat) : Nat :=
  match t with
  | .eq => if x = y then 1 else 0
  | .ne => if x = y then 0 else 1
  | .lt => if x < y then 1 else 0
def signedResult (t : Test) (w z : Nat) : Nat :=
  match t with
  | .lt => signedLT w z
  | t => result t w z
def reply (t : Test) (w : Nat) := signedResult t w 0

def ops (t : Test) (j fn : Nat) : Ops :=
  [(33,j+1),(34,j),(32,j+1),(132,0),(66,64),(131,0),(80,0),(4,127),
   (32,j),(32,j+1),(direct t,0),(5,0),(32,j),(32,j+1),(16,fn),(66,0),(boxed t,0),(11,0)]
def saved (l : Locals) (j a b : Nat) := update (update l (j+1) b) j a
def compareTrace (t : Test) (a b : Nat) (small large : Nat → Trace) : Trace :=
  if (a ||| b) &&& 64 = 0 then small (result t a b)
  else .request cmp [a,b] fun w => large (reply t w)

theorem branch (is : List Import) (t : Test) (fn f j a b : Nat)
    (tail : Ops) (s : List Nat) (l : Locals) :
    run is (f+10) (ops t j fn ++ tail) (b::a::s) l =
    if (if (a ||| b) &&& 64 = 0 then 1 else 0 : Nat) = 0 then
      run is f ((16,fn)::(66,0)::(boxed t,0)::tail) (b::a::s) (saved l j a b)
    else run is f ((direct t,0)::tail) (b::a::s) (saved l j a b) := by
  let u := saved l j a b
  refine Eq.trans (b := if (if (a ||| u (j+1)) &&& 64 = 0 then 1 else 0 : Nat) = 0 then
    run is f ((16,fn)::(66,0)::(boxed t,0)::tail) (u (j+1)::u j::s) u
    else run is f ((direct t,0)::tail) (u (j+1)::u j::s) u) ?_ ?_
  · cases t <;> rfl
  rw [show u (j+1) = b by simp [u,saved,update],show u j = a by simp [u,saved,update]]

theorem direct_run (is : List Import) (t : Test) (f a b : Nat)
    (tail : Ops) (s : List Nat) (l : Locals) :
    run is (f+1) ((direct t,0)::tail) (b::a::s) l =
      run is f tail (result t a b::s) l := by cases t <;> rfl
theorem constant (is : List Import) (f z : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    run is (f+1) ((66,z)::tail) s l = run is f tail (z::s) l := rfl
theorem signedStep (w z : Nat) (s : List Nat) (l : Locals) :
    next Outcome.ok (83,0) (z::w::s) l = .ok (signedLT w z::s) l := rfl
theorem reply_run (is : List Import) (t : Test) (f w z : Nat)
    (tail : Ops) (s : List Nat) (l : Locals) :
    run is (f+1) ((boxed t,0)::tail) (z::w::s) l =
      run is f tail (signedResult t w z::s) l := by
  cases t with
  | eq => exact direct_run is .eq f w z tail s l
  | ne => exact direct_run is .ne f w z tail s l
  | lt =>
    change run is (f+1) ((83,0)::tail) (z::w::s) l = run is f tail (signedLT w z::s) l
    rw [run_succ,transition,signedStep] <;> simp
theorem call_run {is : List Import} {fn : Nat} (link : is[fn]? = some cmp)
    (f a b : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    run is (f+1) ((16,fn)::tail) (b::a::s) l =
      .request cmp [a,b] fun w => run is f tail (w::s) l := by
  rw [run_succ,transition,link]
  simp [cmp]

theorem runs {is : List Import} {fn : Nat} (link : is[fn]? = some cmp)
    (t : Test) (f j a b : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    run is (f+13) (ops t j fn ++ tail) (b::a::s) l =
      compareTrace t a b
        (fun v => run is (f+2) tail (v::s) (saved l j a b))
        (fun v => run is f tail (v::s) (saved l j a b)) := by
  rw [branch is t fn (f+3),direct_run is t (f+2),call_run link (f+2),compareTrace]
  by_cases small : (a ||| b) &&& 64 = 0
  · simp [small]
  simp only [small,↓reduceIte]
  apply congrArg (Trace.request _ _)
  funext w
  rw [constant is (f+1)]
  exact reply_run is t f w 0 tail s _

def Represents (x word : Nat) : Prop :=
  word < 2^64 ∧ (word &&& 64 = 0 → word = x*256 + 12)
def Ordered (x y w : Nat) : Prop :=
  w < 2^64 ∧ (w = 0 ↔ x = y) ∧ (signed64 w < 0 ↔ x < y)
theorem small_eq (t : Test) (ha : Represents x a) (hb : Represents y b)
    (tag : (a ||| b) &&& 64 = 0) : result t a b = result t x y := by
  rw [Nat.and_or_distrib_right,Nat.or_eq_zero_iff] at tag
  rw [ha.2 tag.1,hb.2 tag.2]
  cases t <;> simp only [result] <;> split <;> split <;> omega
theorem large_eq (t : Test) (h : Ordered x y w) : reply t w = result t x y := by
  have zero : signed64 0 = 0 := by unfold signed64; rw [Int.bmod_def]; simp
  cases t <;> simp [reply,signedResult,signedLT,result,h.2.1,h.2.2,zero]

variable {m : Type → Type} [Monad m] [LawfulMonad m]
theorem agreement (h : Runtime m σ) (st : σ) (t : Test)
    (ha : Represents x a) (hb : Represents y b)
    (host : (a ||| b) &&& 64 ≠ 0 → ∃ w, Ordered x y w ∧ h.call cmp [a,b] st = pure (w,st))
    (small large : Nat → Trace) (next : Nat → m Nat)
    (hs : ∀ v, play h (small v) st = next v) (hl : ∀ v, play h (large v) st = next v) :
    play h (compareTrace t a b small large) st = next (result t x y) := by
  unfold compareTrace
  split
  · rename_i tag
    rw [hs,small_eq t ha hb tag]
  · rename_i tag
    obtain ⟨w,order,eq⟩ := host tag
    simp only [play,eq,pure_bind,hl,large_eq t order]
def CompareLaw (h : Runtime m σ) (st : σ) (x y a b : Nat) :=
  (a ||| b) &&& 64 ≠ 0 → ∃ w, Ordered x y w ∧ h.call cmp [a,b] st = pure (w,st)

theorem composed {is : List Import} {fn : Nat} (link : is[fn]? = some cmp)
    (t : Test) (j : Nat) (l : Locals) (h : Runtime m σ) (st : σ)
    (ha : Represents x a) (hb : Represents y b) (law : CompareLaw h st x y a b) :
    let tr := run is 14 (ops t j fn) [b,a] l
    Terminates (fun _ _ _ => True) tr ∧ play h tr st = pure (result t x y) := by
  have eq := runs link t 1 j a b [] [] l
  rw [List.append_nil] at eq
  dsimp only
  rw [eq]
  constructor
  · unfold compareTrace
    split
    · exact .result
    · exact .request fun _ _ => .result
  · exact agreement h st t ha hb law _ _ pure (fun _ => rfl) (fun _ => rfl)
end WideCompare
