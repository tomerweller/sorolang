import UnionTag
import SetterFrames
namespace LongUnionTag
open WasmExecution WasmDecode
open WasmExpr (pack)
open WideCompare (cmp saved)
open CountFrames (fromBytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- The long label itself is constructed at runtime. Either operand
-- carrying the object bit forces comparison through the host.
def ops (ptr len sym j fn : Nat) :=
  CountFrames.literal ptr len sym ++ WideCompare.ops .eq j fn
def test (ptr len w : Nat) (yes no : Trace) :=
  Trace.request fromBytes [pack ptr,pack len] fun label =>
    if (w ||| label) &&& 64 = 0 then if w = label then yes else no
    else .request cmp [w,label] fun r => if r = 0 then yes else no

theorem cases_run {is : List Import} {fn sym : Nat} (link : is[fn]? = some cmp)
    (literal : is[sym]? = some fromBytes) (ptr len f j w : Nat)
    (rest yes no tail : Ops) (l : Locals)
    (splitEq : arms 0 [] none rest = some (yes,no,tail))
    (hit miss : Trace)
    (left : ∀ label k, run is (f+k) (yes ++ tail) [] (saved l j w label) = hit)
    (right : ∀ label k, run is (f+k) (no ++ tail) [] (saved l j w label) = miss) :
    run is (f+17) (ops ptr len sym j fn ++ (4,126)::rest) [w] l =
      test ptr len w hit miss := by
  rw [ops,List.append_assoc,CountFrames.literal,List.cons_append,List.cons_append,
    List.cons_append,List.nil_append,WideCompare.constant is (f+16),WideCompare.constant is (f+15)]
  refine Eq.trans (SetterFrames.keep literal (f+14) _ [pack len,pack ptr] [w] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext label
  rw [WideCompare.branch is .eq fn (f+4)]
  simp only [WideCompare.direct,WideCompare.boxed]
  rw [UnionTag.selectArm is (f+2) w label rest yes no tail _ splitEq,
    WideCompare.call_run link (f+3),left label 2,right label 2]
  by_cases small : (w ||| label) &&& 64 = 0
  · simp [small]
  simp only [small,↓reduceIte]
  apply congrArg (Trace.request _ _)
  funext r
  rw [WideCompare.constant is (f+2),UnionTag.selectArm is f r 0 rest yes no tail _ splitEq]
  split
  · exact left label 0
  · exact right label 0
end LongUnionTag
