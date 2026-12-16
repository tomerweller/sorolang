import WasmByteRequests

namespace WasmByteSum
open WasmExecution WasmDecode WasmByteRequests
open WasmExpr (pack)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def reject : Import := ([120],[53],1)
def slice : Import := ([98],[102],3)
def fromWord : Import := ([105],[97],1)
def tryAdd : Import := ([105],[72],2)
def limbs : Import := ([105],[57],4)
def sub : Import := ([105],[111],2)
def toWord : Import := ([105],[98],1)
def concat : Import := ([98],[101],2)
def imports := [lengthFn,reject,slice,fromWord,tryAdd,limbs,sub,toWord,concat]
def name : Bytes := [101,120,101,99]
def max64 := 2^64-1
def upper (n : Nat) : Ops := [(32,0),(16,0),(66,pack n),(88,0),(69,0),(4,64),(0,0),(11,0)]
def lower (n code : Nat) : Ops := [(32,0),(16,0),(66,pack n),(90,0),(69,0),(4,64),
  (66,code*2^32+3),(16,1),(0,0),(11,0)]
def part (lo hi : Nat) : Ops := [(32,0),(66,pack lo),(66,pack hi),(16,2)]
def readOps (lo hi i : Nat) := part lo hi ++ [(16,3),(33,i)]
def correction : Ops := [(32,4),(66,max64),(66,max64),(66,max64),(66,max64),(16,5),
  (32,3),(16,6),(16,6),(66,268),(16,6)]
def addition : Ops := [(32,1),(34,3),(32,2),(34,4),(16,4),(34,5),(66,2),(81,0),(4,126)] ++
  correction ++ [(5,0),(32,5),(11,0),(16,7),(16,8)]
def joinOps := part 0 32 ++ addition
def body := tagOps 0 72 ++ (upper 128 ++ (lower 96 1 ++
  (readOps 32 64 1 ++ (readOps 64 96 2 ++ joinOps))))
def image : Module := ⟨imports,[1],[(name,9)],[(5,body ++ [(11,0)])]⟩

def finish (head z : Nat) : Trace :=
  .request toWord [z] fun bs => .request concat [head,bs] Trace.result
def correct (head x y : Nat) : Trace :=
  .request limbs [max64,max64,max64,max64] fun top =>
  .request sub [top,x] fun gap => .request sub [y,gap] fun rest =>
  .request sub [rest,268] (finish head)
def add (head x y : Nat) : Trace :=
  .request tryAdd [x,y] fun w => if w = 2 then correct head x y else finish head w
def read (a lo hi : Nat) (k : Nat → Trace) : Trace :=
  .request slice [a,pack lo,pack hi] fun bs => .request fromWord [bs] k
def sum (a : Nat) : Trace :=
  read a 32 64 fun x => read a 64 96 fun y =>
  .request slice [a,pack 0,pack 32] fun head => add head x y
def minimum (a n code : Nat) (next : Trace) : Trace :=
  .request lengthFn [a] fun w => if w ≥ pack n then next else
    .request reject [code*2^32+3] fun _ => .trap
def maximum (a n : Nat) (next : Trace) : Trace :=
  .request lengthFn [a] fun w => if w ≤ pack n then next else .trap

theorem add_run (fuel head : Nat) (l : Locals) :
    run imports (fuel+23) addition [head] l = add head (l 1) (l 2) := by
  refine Eq.trans (b := Trace.request tryAdd [l 1,l 2] fun w =>
    if (if w = 2 then 1 else 0 : Nat) = 0 then finish head w else correct head (l 1) (l 2)) ?_ ?_
  · rfl
  apply congrArg (Trace.request tryAdd [l 1,l 2])
  funext w
  by_cases h : w = 2 <;> simp [h]

theorem join_run (fuel : Nat) (l : Locals) :
    run imports (fuel+27) joinOps [] l =
      .request slice [l 0,pack 0,pack 32] fun head => add head (l 1) (l 2) := by
  refine Eq.trans (b := Trace.request slice [l 0,pack 0,pack 32] fun head =>
    run imports (fuel+23) addition [head] l) ?_ ?_
  · rfl
  simp only [add_run]

theorem read_run (fuel lo hi i : Nat) (tail : Ops) (l : Locals) :
    run imports (fuel+6) (readOps lo hi i ++ tail) [] l =
      read (l 0) lo hi (fun x => run imports fuel tail [] (update l i x)) := by rfl

theorem compareLower (fuel n : Nat) (tail : Ops) (l : Locals) :
    run imports (fuel+5) ([(32,0),(16,0),(66,pack n),(90,0),(69,0)] ++ tail) [] l =
      .request lengthFn [l 0] fun w => run imports fuel tail
        [if (if w ≥ pack n then 1 else 0 : Nat) = 0 then 1 else 0] l := by rfl

theorem reject_run (fuel code cond : Nat) (tail : Ops) (l : Locals) :
    run imports (fuel+4) ([(4,64),(66,code*2^32+3),(16,1),(0,0),(11,0)] ++ tail) [cond] l =
      if cond = 0 then run imports (fuel+3) tail [] l else
        .request reject [code*2^32+3] fun _ => .trap := by rfl

theorem lower_run (fuel n code : Nat) (tail : Ops) (l : Locals) :
    run imports (fuel+9) (lower n code ++ tail) [] l =
      minimum (l 0) n code (run imports (fuel+3) tail [] l) := by
  change run imports (fuel+9) ([(32,0),(16,0),(66,pack n),(90,0),(69,0)] ++
    ([(4,64),(66,code*2^32+3),(16,1),(0,0),(11,0)] ++ tail)) [] l = _
  rw [compareLower (fuel+4)]
  apply congrArg (Trace.request lengthFn [l 0])
  funext w
  rw [reject_run]
  by_cases ok : w ≥ pack n <;> simp [ok]

theorem upper_run (fuel n : Nat) (tail : Ops) (l : Locals) :
    run imports (fuel+7) (upper n ++ tail) [] l =
      maximum (l 0) n (run imports (fuel+1) tail [] l) := by
  refine Eq.trans (b := Trace.request lengthFn [l 0] fun w =>
    if (if (if w ≤ pack n then 1 else 0 : Nat) = 0 then 1 else 0 : Nat) = 0 then
      run imports (fuel+1) tail [] l else .trap) ?_ ?_
  · rfl
  apply congrArg (Trace.request lengthFn [l 0])
  funext w
  by_cases ok : w ≤ pack n <;> simp [ok]

theorem execution (a : Nat) (tag : a &&& 255 = 72) :
    invoke image name [a] = maximum a 128 (minimum a 96 1 (sum a)) := by
  let l : Locals := fun i => [a][i]?.getD 0
  refine Eq.trans (b := run imports 68 body [] l) ?_ ?_
  · rfl
  rw [body,tag_run 61,ite_eq_left (show l 0 &&& 255 = 72 from tag),
    upper_run 55,lower_run 47,read_run 44]
  simp only [read_run 38,join_run 11]
  rfl

theorem terminates (a : Nat) :
    Terminates (fun _ _ _ => True) (maximum a 128 (minimum a 96 1 (sum a))) := by
  unfold maximum minimum sum read add correct finish
  repeat' first | constructor <;> try intro w _ | split
end WasmByteSum
