import WasmAuthRequests
import WasmHost

namespace WasmOwner
open WasmDecode WasmExecution WasmByteRequests
open WasmAuthRequests (authFn)
open WasmExpr (pack)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def upgradeFn : Import := ([108],[54],1)
def imports := [vectorFn,pushFn,putFn,lengthFn,hasFn,getFn,authFn,upgradeFn]
def ctor : Bytes := [95,95,99,111,110,115,116,114,117,99,116,111,114]
def version : Bytes := [118,101,114,115,105,111,110]
def upgrade : Bytes := [117,112,103,114,97,100,101]
def keyOps (key : Nat) : Ops := [(16,0),(66,key),(16,1)]
def storeOps (key : Nat) : Ops := keyOps key ++ [(32,0),(66,2),(16,2),(26,0),(66,2)]
def sizeOps : Ops := [(32,0),(16,3),(66,pack 32),(82,0),(4,64),(0,0),(11,0)]
def presentOps (key : Nat) : Ops := keyOps key ++ [(34,1),(66,2),(16,4)]
def fetchOps : Ops := [(32,1),(66,2),(16,5),(34,2),(66,255),(131,0),(66,77),
  (82,0),(4,64),(0,0),(11,0),(32,2)]
def selectOps : Ops := [(167,0),(4,126)] ++ fetchOps ++ [(5,0),(0,0),(11,0)]
def installOps : Ops := [(34,3),(16,6),(26,0),(32,0),(16,7),(26,0),(66,2)]
def image (key v : Nat) : Module :=
  ⟨imports,[1,0,1],[(ctor,8),(version,9),(upgrade,10)],
    [(0,tagOps 0 77 ++ storeOps key ++ [(11,0)]),(0,[(66,pack v),(11,0)]),
     (3,sizeOps ++ presentOps key ++ selectOps ++ installOps ++ [(11,0)])]⟩

def withKey (key : Nat) (k : Nat → Trace) : Trace :=
  .request vectorFn [] fun v => .request pushFn [v,key] k
def store (key a : Nat) := withKey key fun k =>
  .request putFn [k,a,2] fun _ => .result 2
def install (owner hash : Nat) : Trace :=
  .request authFn [owner] fun _ => .request upgradeFn [hash] fun _ => .result 2
def required (k hash : Nat) : Trace :=
  .request hasFn [k,2] fun found =>
    if found % 2^32 = 0 then .trap else
      .request getFn [k,2] fun a => if a &&& 255 = 77 then install a hash else .trap
def replace (key hash : Nat) := sized hash 32 (withKey key fun k => required k hash)

theorem constructor (key v a : Nat) :
    invoke (image key v) ctor [a] = if a &&& 255 = 77 then store key a else .trap := by
  refine Eq.trans (b := run imports 17 (tagOps 0 77 ++ storeOps key) []
    (fun i => [a][i]?.getD 0)) ?_ ?_
  · rfl
  rw [tag_run 10]
  rfl

theorem constant (key v : Nat) : invoke (image key v) version [] = .result (pack v) := by rfl

theorem size_run (fuel : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+6) (sizeOps ++ tail) [] l =
      sized (l 0) 32 (run imports (fuel+1) tail [] l) := by
  refine Eq.trans (b := Trace.request lengthFn [l 0] fun w =>
    if (if w = pack 32 then 0 else 1 : Nat) = 0 then run imports (fuel+1) tail [] l
    else .trap) ?_ ?_
  · rfl
  unfold sized
  apply congrArg (Trace.request lengthFn [l 0])
  funext w
  by_cases hw : w = pack 32 <;> simp [hw]

theorem fetch_run (fuel : Nat) (l : Locals) :
    run imports (fuel+18) (fetchOps ++ installOps) [] l =
      .request getFn [l 1,2] fun a => if a &&& 255 = 77 then install a (l 0) else .trap := by
  refine Eq.trans (b := Trace.request getFn [l 1,2] fun a =>
    if (if a &&& 255 = 77 then 0 else 1 : Nat) = 0 then install a (l 0) else .trap) ?_ ?_
  · rfl
  apply congrArg (Trace.request getFn [l 1,2])
  funext a
  by_cases ok : a &&& 255 = 77 <;> simp [ok]

theorem select_run (fuel found : Nat) (l : Locals) :
    run imports (fuel+20) (selectOps ++ installOps) [found] l =
      if found % 2^32 = 0 then .trap else
        .request getFn [l 1,2] fun a => if a &&& 255 = 77 then install a (l 0) else .trap := by
  rw [← fetch_run fuel l]
  rfl

theorem present_run (fuel key : Nat) (l : Locals) :
    run imports (fuel+26) (presentOps key ++ (selectOps ++ installOps)) [] l =
      withKey key fun k => required k (l 0) := by
  refine Eq.trans (b := withKey key fun k => .request hasFn [k,2] fun found =>
    run imports (fuel+20) (selectOps ++ installOps) [found] (update l 1 k)) ?_ ?_
  · rfl
  simp only [select_run]
  rfl

theorem execution (key v hash : Nat) :
    invoke (image key v) upgrade [hash] = replace key hash := by
  refine Eq.trans (b := run imports 38 (sizeOps ++ (presentOps key ++ (selectOps ++ installOps)))
    [] (fun i => [hash][i]?.getD 0)) ?_ ?_
  · rfl
  rw [size_run 32,present_run 7]
  rfl

theorem finishes (key v a hash : Nat) :
    Terminates (fun _ _ _ => True) (invoke (image key v) ctor [a]) ∧
    Terminates (fun _ _ _ => True) (invoke (image key v) version []) ∧
    Terminates (fun _ _ _ => True) (invoke (image key v) upgrade [hash]) := by
  rw [constructor,constant,execution]
  unfold store replace withKey required install sized
  repeat' first | constructor <;> try intro w _ | split
end WasmOwner
