import PointGuards
import WasmExpr
import ExportSlice
namespace PointBody
open WasmExecution WasmDecode WideCompare PointGuards
open WasmExpr (pack)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def slice : Import := ([98],[102],3)
def fromBE : Import := ([105],[97],1)
def parts : Import := ([105],[57],4)
def mul : Import := ([99],[117],2)
def sub : Import := ([99],[116],2)
def imports := [slice,fromBE,parts,cmp,fail,mul,sub]
def limbs := [3486998266802970665,13281191951274694749,2896914383306846353,4891460686036598785]
def fieldOps : Ops :=
  [(32,2),(32,2),(16,5),(32,1),(32,1),(16,5),(32,1),(16,5),(32,5),(16,6)] ++
    (ops .eq 14 3 ++ ensure 69 3303 4 [(66,2)])
def guards := guardOps true 6 3 3 4 3302 (guardOps false 10 4 3 4 3303 fieldOps)
def coordinate (lo hi j : Nat) (tail : Ops) : Ops :=
  [(32,0),(66,pack lo),(66,pack hi),(16,0),(16,1),(33,j)] ++ tail
def setup : Ops :=
  [(66,12),(33,3)] ++ limbs.map (fun w => (66,w)) ++ [(16,2),(33,4),(66,4364),(33,5)]
def body := coordinate 0 32 1 (coordinate 32 64 2 (setup ++ guards))
def equation (x y b : Nat) :=
  Trace.request mul [y,y] fun yy => .request mul [x,x] fun xx =>
  .request mul [xx,x] fun xxx => .request sub [xxx,b] fun rhs =>
    check .eq yy rhs fun w => if w = 0 then reject 3303 else .result 2
def checked (x y r : Nat) :=
  guardTrace true x y 12 3302 (guardTrace false x y r 3303 (equation x y 4364))
def read (point lo hi : Nat) (k : Nat → Trace) :=
  Trace.request slice [point,pack lo,pack hi] fun bytes => .request fromBE [bytes] k
def requests (point : Nat) :=
  read point 0 32 fun x => read point 32 64 fun y => .request parts limbs (checked x y)

variable {is : List Import}
structure Links (is : List Import) : Prop where
  cut : is[0]? = some slice
  decode : is[1]? = some fromBE
  modulus : is[2]? = some parts
  compare : is[3]? = some cmp
  abort : is[4]? = some fail
  product : is[5]? = some mul
  difference : is[6]? = some sub

theorem call {j : Nat} {fn : Import} (link : is[j]? = some fn) (f : Nat)
    (tail : Ops) (args rest : List Nat) (l : Locals) (arity : fn.2.2 = args.length) :
    run is (f+1) ((16,j)::tail) (args ++ rest) l =
      .request fn args.reverse fun w => run is f tail (w::rest) l := by
  rw [run_succ,transition,link]
  simp [arity]
theorem load (is : List Import) (f j : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    run is (f+1) ((32,j)::tail) s l = run is f tail (l j::s) l := rfl
theorem field_run (h : Links is) (f : Nat) (l : Locals) :
    run is (f+28) fieldOps [] l = equation (l 1) (l 2) (l 5) := by
  simp only [fieldOps,List.cons_append,List.nil_append,equation]
  rw [load is (f+27),load is (f+26)]
  refine Eq.trans (call h.product (f+25) _ [l 2,l 2] [] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext yy
  rw [load is (f+24),load is (f+23)]
  refine Eq.trans (call h.product (f+22) _ [l 1,l 1] [yy] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext xx
  rw [load is (f+21)]
  refine Eq.trans (call h.product (f+20) _ [l 1,xx] [yy] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext xxx
  rw [load is (f+19)]
  refine Eq.trans (call h.difference (f+18) _ [l 5,xxx] [yy] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext rhs
  apply cmp_run h.compare .eq (f+5)
  intro extra w
  rw [show f+5+extra = f+extra+5 by omega,ensure_run h.abort 69 (.inl rfl)]
  rfl

theorem guards_run (h : Links is) (f : Nat) (l : Locals)
    (zero : l 3 = 12) (b : l 5 = 4364) :
    run is (f+102) guards [] l = checked (l 1) (l 2) (l 4) := by
  unfold guards checked
  rw [← zero,← b]
  apply guard_run h.compare h.abort true (f+65) _ _ _ _ _ _ (by decide) (by decide)
  intro n u keep
  rw [show f+65+n = f+n+28+37 by omega,← keep 1 (by decide),← keep 2 (by decide),
    ← keep 4 (by decide),← keep 5 (by decide)]
  apply guard_run h.compare h.abort false (f+n+28) _ _ _ _ _ _ (by decide) (by decide)
  intro m v same
  rw [show f+n+28+m = f+n+m+28 by omega,field_run h (f+n+m),
    same 1 (by decide),same 2 (by decide),same 5 (by decide)]

theorem coordinate_run (h : Links is) (f lo hi j : Nat) (tail : Ops) (l : Locals) :
    run is (f+6) (coordinate lo hi j tail) [] l =
      read (l 0) lo hi fun x => run is f tail [] (update l j x) := by
  simp only [coordinate,List.cons_append,List.nil_append,read]
  rw [load is (f+5),constant is (f+4),constant is (f+3)]
  refine Eq.trans (call h.cut (f+2) _ [pack hi,pack lo,l 0] [] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext bytes
  exact call h.decode (f+1) ((33,j)::tail) [bytes] [] l rfl
theorem prepare (is : List Import) (f : Nat) (tail : Ops) (l : Locals) :
    run is (f+6) (setup ++ tail) [] l =
      run is f ((16,2)::(33,4)::(66,4364)::(33,5)::tail) limbs.reverse (update l 3 12) := rfl
theorem finishSetup (is : List Import) (f r : Nat) (tail : Ops) (l : Locals) :
    run is (f+3) ((33,4)::(66,4364)::(33,5)::tail) [r] l =
      run is f tail [] (update (update l 4 r) 5 4364) := rfl
theorem setup_run (h : Links is) (l : Locals) :
    run is 112 (setup ++ guards) [] l = .request parts limbs (checked (l 1) (l 2)) := by
  rw [prepare is 106]
  refine Eq.trans (call h.modulus 105 _ limbs.reverse [] (update l 3 12) rfl) ?_
  rw [List.reverse_reverse]
  apply congrArg (Trace.request _ _)
  funext r
  rw [finishSetup is 102,guards_run h 0 _ rfl rfl]
  rfl
theorem run_body (h : Links is) (l : Locals) :
    run is 124 body [] l = requests (l 0) := by
  rw [body,coordinate_run h 118,requests]
  apply congrArg (read _ _ _)
  funext x
  rw [coordinate_run h 112]
  apply congrArg (read _ _ _)
  funext y
  exact setup_run h _
end PointBody
