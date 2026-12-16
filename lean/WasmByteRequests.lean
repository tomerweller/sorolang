import WasmExecution
import WasmExpr

namespace WasmByteRequests
open WasmDecode WasmExecution
open WasmExpr (pack)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def lengthFn : Import := ([98],[56],1)
def vectorFn : Import := ([118],[95],0)
def pushFn : Import := ([118],[54],2)
def hasFn : Import := ([108],[48],2)
def putFn : Import := ([108],[95],3)
def getFn : Import := ([108],[49],2)

def lengthOps (i n : Nat) : Ops :=
  [(32,i),(16,0),(66,pack n),(82,0),(4,64),(0,0),(11,0)]
def tagOps (i tag : Nat) : Ops :=
  [(32,i),(66,255),(131,0),(66,tag),(82,0),(4,64),(0,0),(11,0)]
def contextOps := tagOps 2 75
def loadOps (n : Nat) : Ops := [(32,3),(66,2),(16,5),(34,4),(16,0),
  (66,pack n),(82,0),(4,64),(0,0),(11,0),(32,4)]
def sized (x n : Nat) (next : Trace) : Trace :=
  .request lengthFn [x] fun actual => if actual = pack n then next else .trap

theorem length_run (fuel i n : Nat) (l : Locals) (tail : Ops) (rest : List Import) :
    run (lengthFn::rest) (fuel+6) (lengthOps i n ++ tail) [] l =
      sized (l i) n (run (lengthFn::rest) (fuel+1) tail [] l) := by
  refine Eq.trans (b := Trace.request lengthFn [l i] fun w =>
    if (if w = pack n then 0 else 1 : Nat) = 0 then run (lengthFn::rest) (fuel+1) tail [] l
    else .trap) ?_ ?_
  · rfl
  unfold sized
  apply congrArg (Trace.request lengthFn [l i])
  funext w
  by_cases hw : w = pack n <;> simp [hw]

theorem tag_run (fuel i tag : Nat) (l : Locals) (tail : Ops) (fs : List Import) :
    run fs (fuel+7) (tagOps i tag ++ tail) [] l =
      if l i &&& 255 = tag then run fs (fuel+1) tail [] l else .trap := by
  refine Eq.trans (b := if (if l i &&& 255 = tag then 0 else 1 : Nat) = 0
    then run fs (fuel+1) tail [] l else .trap) ?_ ?_
  · rfl
  by_cases h : l i &&& 255 = tag <;> simp [h]

theorem context_run (fuel : Nat) (l : Locals) (tail : Ops) (fs : List Import) :
    run fs (fuel+7) (contextOps ++ tail) [] l =
      if l 2 &&& 255 = 75 then run fs (fuel+1) tail [] l else .trap :=
  tag_run fuel 2 75 l tail fs

def links (a b : Import) (rest : List Import) :=
  lengthFn::vectorFn::pushFn::a::b::getFn::rest

theorem load_run (fuel n : Nat) (l : Locals) (tail : Ops) (a b : Import) (rest : List Import) :
    run (links a b rest) (fuel+9) (loadOps n ++ tail) [] l =
      .request getFn [l 3,2] (fun pk =>
        sized pk n (run (links a b rest) fuel tail [pk] (update l 4 pk))) := by
  refine Eq.trans (b := Trace.request getFn [l 3,2] fun pk =>
    .request lengthFn [pk] fun w =>
      if (if w = pack n then 0 else 1 : Nat) = 0 then
        run (links a b rest) fuel tail [pk] (update l 4 pk) else .trap) ?_ ?_
  · rfl
  apply congrArg (Trace.request getFn [l 3,2])
  funext pk
  apply congrArg (Trace.request lengthFn [pk])
  funext w
  by_cases hw : w = pack n <;> simp [hw]

def selectOps (n : Nat) (tail : Ops) : Ops :=
  [(167,0),(4,126)] ++ loadOps n ++ [(5,0),(0,0),(11,0)] ++ tail

theorem select_run (fuel n w : Nat) (l : Locals) (tail : Ops) (a b : Import)
    (rest : List Import) :
    run (links a b rest) (fuel+11) (selectOps n tail) [w] l =
      if w % 2^32 = 0 then .trap else
        .request getFn [l 3,2] fun pk => sized pk n
          (run (links a b rest) fuel tail [pk] (update l 4 pk)) := by
  rw [← load_run]
  rfl
end WasmByteRequests
