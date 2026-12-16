import WasmAddressRead

namespace WasmDeploy
open WasmDecode WasmExecution WasmByteRequests
open WasmAuthRequests (authFn)
open WasmOwner (ctor)
open WasmAddressRead (direct)
open WasmExpr (pack)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def currentFn : Import := ([120],[55],0)
def createFn : Import := ([108],[101],4)
def imports := [putFn,lengthFn,hasFn,getFn,authFn,currentFn,createFn]
def name : Bytes := [100,101,112,108,111,121]
def storeOps (key : Nat) : Ops := [(66,key),(32,0),(66,2),(16,0),(26,0),(66,2)]
def width (i : Nat) : Ops := [(32,i),(16,1),(66,pack 32),(82,0),(4,64),(0,0),(11,0)]
def fetch : Ops := [(32,3),(66,2),(16,3),(34,4),(66,255),(131,0),(66,77),
  (82,0),(4,64),(0,0),(11,0),(32,4)]
def required (key : Nat) : Ops := [(66,key),(34,3),(66,2),(16,2),(167,0),(4,126)] ++
  fetch ++ [(5,0),(0,0),(11,0)]
def createOps : Ops := [(34,5),(16,4),(26,0),(16,5),(32,0),(32,1),(32,2),(16,6)]
def entry (key : Nat) := width 0 ++ (width 1 ++ (contextOps ++ (required key ++ createOps)))
def image (key : Nat) : Module :=
  ⟨imports,[1,3],[(ctor,7),(name,8)],[(0,tagOps 0 77 ++ storeOps key ++ [(11,0)]),
    (3,entry key ++ [(11,0)])]⟩

def create (hash salt args owner : Nat) : Trace :=
  .request authFn [owner] fun _ =>
  .request currentFn [] fun self =>
  .request createFn [self,hash,salt,args] Trace.result
def deploy (key hash salt args : Nat) :=
  sized hash 32 (sized salt 32 (if args &&& 255 = 75 then
    direct key .trap (create hash salt args) else .trap))

theorem constructor (key a : Nat) :
    invoke (image key) ctor [a] = if a &&& 255 = 77 then
      .request putFn [key,a,2] (fun _ => .result 2) else .trap := by
  refine Eq.trans (b := run imports 15 (tagOps 0 77 ++ storeOps key) []
    (fun i => [a][i]?.getD 0)) ?_ ?_
  · rfl
  rw [tag_run 8]
  rfl

theorem width_run (fuel i : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+6) (width i ++ tail) [] l =
      sized (l i) 32 (run imports (fuel+1) tail [] l) := by
  refine Eq.trans (b := Trace.request lengthFn [l i] fun w =>
    if (if w = pack 32 then 0 else 1 : Nat) = 0 then
      run imports (fuel+1) tail [] l else .trap) ?_ ?_
  · rfl
  unfold sized
  apply congrArg (Trace.request lengthFn [l i])
  funext w
  by_cases ok : w = pack 32 <;> simp [ok]

theorem create_run (fuel a : Nat) (l : Locals) :
    run imports (fuel+9) createOps [a] l = create (l 0) (l 1) (l 2) a := by rfl

theorem fetch_run (fuel : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+10) (fetch ++ tail) [] l =
      .request getFn [l 3,2] fun a => if a &&& 255 = 77 then
        run imports fuel tail [a] (update l 4 a) else .trap := by
  refine Eq.trans (b := Trace.request getFn [l 3,2] fun a =>
    if (if a &&& 255 = 77 then 0 else 1 : Nat) = 0 then
      run imports fuel tail [a] (update l 4 a) else .trap) ?_ ?_
  · rfl
  apply congrArg (Trace.request getFn [l 3,2])
  funext a
  by_cases ok : a &&& 255 = 77 <;> simp [ok]

theorem required_run (fuel key : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+16) (required key ++ tail) [] l =
      direct key .trap (fun a => run imports fuel tail [a] (update (update l 3 key) 4 a)) := by
  refine Eq.trans (b := Trace.request hasFn [key,2] fun found =>
    if found % 2^32 = 0 then .trap else
      run imports (fuel+10) (fetch ++ tail) [] (update l 3 key)) ?_ ?_
  · rfl
  rw [fetch_run]
  rfl

theorem execution (key hash salt args : Nat) :
    invoke (image key) name [hash,salt,args] = deploy key hash salt args := by
  refine Eq.trans (b := run imports 52 (entry key) []
    (fun i => [hash,salt,args][i]?.getD 0)) ?_ ?_
  · rfl
  rw [entry,width_run 46,width_run 41,context_run 35,required_run 20]
  simp only [create_run 11]
  rfl

theorem finishes (key a hash salt args : Nat) :
    Terminates (fun _ _ _ => True) (invoke (image key) ctor [a]) ∧
    Terminates (fun _ _ _ => True) (invoke (image key) name [hash,salt,args]) := by
  rw [constructor,execution]
  unfold deploy sized direct create
  repeat' first | constructor <;> try intro w _ | split
end WasmDeploy
