import WasmStorage
import WasmLimit
import WasmByteRequests

namespace WasmGuard
open WasmDecode WasmExecution WasmStorage
open WasmByteRequests (tagOps tag_run vectorFn)
open WasmLimit (reject errorWord)
open WasmExpr (pack)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def callFn : Import := ([100],[95],3)
def imports := [put,hasKey,fetch,vectorFn,callFn,reject,extend]
def ctor : Bytes := [95,95,99,111,110,115,116,114,117,99,116,111,114]
def entry : Bytes := [105,110,99,114,101,109,101,110,116]
def storeOps (k : Nat) : Ops := [(66,k),(32,0),(66,2),(16,0),(26,0),(66,2)]
def present (k i : Nat) : Ops := [(66,k),(34,i),(66,2),(16,1),(167,0),(4,126)]
def addressOps : Ops := [(32,0),(66,2),(16,2),(34,1),(66,255),(131,0),
  (66,77),(82,0),(4,64),(0,0),(11,0),(32,1)]
def requireOps (g : Nat) := present g 0 ++ addressOps ++ [(5,0),(0,0),(11,0)]
def checkOps (method code : Nat) : Ops := [(66,method),(16,3),(16,4),(34,2),
  (66,1),(86,0),(4,64),(0,0),(11,0),(32,2),(80,0),(69,0),(4,64),
  (66,errorWord code),(16,5),(0,0),(11,0)]
def fetchOps : Ops := [(32,3),(66,2),(16,2),(34,4),(167,0),
  (65,4),(71,0),(4,64),(0,0),(11,0),(32,4)]
def loadOps (k : Nat) := present k 3 ++ fetchOps ++ [(5,0),(66,4),(11,0)]
def compute : Ops := [(66,32),(136,0),(66,pack 1),(66,32),(136,0)] ++
  WasmExpr.arithmeticOps .add 5 ++ [(33,6)]
def saveOps (k t r : Nat) : Ops := [(66,k),(32,6),(66,2),(16,0),(26,0),
  (66,pack t),(66,pack r),(16,6),(26,0),(32,6)]
def updateOps (k t r : Nat) := loadOps k ++ (compute ++ saveOps k t r)
def image (g method code k t r : Nat) : Module :=
  ⟨imports,[1,0],[(ctor,7),(entry,8)],[(0,tagOps 0 77 ++ storeOps g ++ [(11,0)]),
    (7,requireOps g ++ checkOps method code ++ updateOps k t r ++ [(11,0)])]⟩

def decideReply (code : Nat) (next : Trace) (w : Nat) : Trace :=
  if w > 1 then .trap else if w = 0 then next else
    .request reject [errorWord code] fun _ => .trap
def query (method code a : Nat) (next : Trace) : Trace :=
  .request vectorFn [] fun v => .request callFn [a,method,v] (decideReply code next)
def guarded (g method code : Nat) (next : Trace) : Trace :=
  .request hasKey [g,2] fun b => if b % 2^32 = 0 then .trap else
    .request fetch [g,2] fun a => if a &&& 255 = 77 then query method code a next else .trap

theorem init_run (g method code k t r a : Nat) :
    invoke (image g method code k t r) ctor [a] =
      if a &&& 255 = 77 then .request put [g,a,2] (fun _ => .result 2) else .trap := by
  refine Eq.trans (b := run imports 15 (tagOps 0 77 ++ storeOps g) []
    (fun i => [a][i]?.getD 0)) ?_ ?_
  · rfl
  rw [tag_run 8]
  rfl

theorem commit_run (fuel k t r : Nat) (l : Locals) :
    run imports (fuel+11) (saveOps k t r) [] l = commit k t r (l 6) := by rfl

theorem compute_run (fuel w : Nat) (tail : Ops) (l : Locals) :
    run imports (fuel+16) (compute ++ tail) [w] l =
      let x := ((w >>> 32) + 1) % 2^64
      if (if x > 4294967295 then 1 else 0 : Nat) = 0 then
        run imports fuel tail [] (update (update l 5 x) 6 (((x <<< 32) % 2^64) ||| 4))
      else .trap := by rfl

theorem finish_run (fuel k t r w : Nat) (l : Locals) :
    run imports (fuel+27) (compute ++ saveOps k t r) [w] l = arithmetic k t r w := by
  rw [compute_run (fuel+11)]
  simp only [commit_run]
  rfl

theorem read_run (fuel k : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+7) (loadOps k ++ tail) [] l =
    Trace.request hasKey [k,2] fun b =>
    if b % 2^32 = 0 then run imports fuel tail [4] (update l 3 k)
    else run imports (fuel+1) (fetchOps ++ tail) [] (update l 3 k) := by rfl

theorem fetch_run (fuel k : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+9) (fetchOps ++ tail) [] (update l 3 k) =
      .request fetch [k,2] fun w =>
      if (if w % 2^32 = 4 then 0 else 1 : Nat) = 0 then
        run imports fuel tail [w] (update (update l 3 k) 4 w) else .trap := by rfl

theorem update_run (fuel k t r : Nat) (l : Locals) :
    run imports (fuel+42) (updateOps k t r) [] l = requests k t r := by
  rw [updateOps,read_run (fuel+35)]
  simp only [fetch_run (fuel+27),finish_run (fuel+8),finish_run fuel,requests]
  rfl

theorem check_run (fuel method code a : Nat) (tail : Ops) (l : Locals) (next : Trace)
    (done : ∀ ls, run imports (fuel+3) tail [] ls = next) :
    run imports (fuel+14) (checkOps method code ++ tail) [a] l = query method code a next := by
  refine Eq.trans (b := Trace.request vectorFn [] fun v =>
    .request callFn [a,method,v] fun w =>
    if (if w > 1 then 1 else 0 : Nat) = 0 then
      if (if (if w = 0 then 1 else 0 : Nat) = 0 then 1 else 0 : Nat) = 0
      then run imports (fuel+3) tail [] (update l 2 w)
      else .request reject [errorWord code] fun _ => .trap
    else .trap) ?_ ?_
  · rfl
  unfold query
  apply congrArg (Trace.request vectorFn [])
  funext v
  apply congrArg (Trace.request callFn [a,method,v])
  funext w
  by_cases bad : w > 1 <;> by_cases zero : w = 0 <;> simp_all [decideReply]

theorem address_run (fuel g : Nat) (tail : Ops) (l : Locals) :
    run imports (fuel+16) (requireOps g ++ tail) [] l =
      .request hasKey [g,2] fun b => if b % 2^32 = 0 then .trap else
        .request fetch [g,2] fun a => if a &&& 255 = 77 then
          run imports fuel tail [a] (update (update l 0 g) 1 a) else .trap := by
  refine Eq.trans (b := Trace.request hasKey [g,2] fun b =>
    if b % 2^32 = 0 then .trap else .request fetch [g,2] fun a =>
      if (if a &&& 255 = 77 then 0 else 1 : Nat) = 0 then
        run imports fuel tail [a] (update (update l 0 g) 1 a) else .trap) ?_ ?_
  · rfl
  apply congrArg (Trace.request hasKey [g,2])
  funext b
  split
  · rfl
  apply congrArg (Trace.request fetch [g,2])
  funext a
  by_cases ok : a &&& 255 = 77 <;> simp [ok]

theorem execution (g method code k t r : Nat) :
    invoke (image g method code k t r) entry [] = guarded g method code (requests k t r) := by
  refine Eq.trans (b := run imports 87 (requireOps g ++ (checkOps method code ++ updateOps k t r))
    [] (fun _ => 0)) ?_ ?_
  · rfl
  rw [address_run 71]
  simp only [check_run 57 method code _ _ _ _ (update_run 18 k t r),guarded]

theorem finishes (g method code k t r : Nat) :
    Terminates (fun _ _ _ => True) (guarded g method code (requests k t r)) := by
  unfold guarded query decideReply
  repeat' first | exact WasmStorage.finishes _ _ _ | constructor <;> try intro w _ | split
end WasmGuard
