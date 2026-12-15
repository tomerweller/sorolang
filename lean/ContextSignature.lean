import WasmByteRequests
import WasmHost

namespace ContextSignature
open WasmExecution WasmDecode WasmByteRequests
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def emptyFn : Import := ([98],[52],0)
def verifyFn : Import := ([99],[66],4)
def imports := links putFn hasFn [emptyFn,verifyFn]
def ctor := "__constructor".toUTF8.toList
def auth := "__check_auth".toUTF8.toList
def keyOps (key : Nat) : Ops := [(16,1),(66,key),(16,2)]
def storeOps (key : Nat) : Ops :=
  keyOps key ++ [(32,0),(66,2),(16,3),(26,0),(66,2)]
def presentOps (key : Nat) : Ops := keyOps key ++ [(34,3),(66,2),(16,4)]
def verifyOps : Ops := [(32,0),(32,1),(16,6),(16,7),(26,0),(66,2)]
def initOps (key width : Nat) := lengthOps 0 width ++ storeOps key
def authOps (key width sigWidth : Nat) :=
  lengthOps 0 32 ++ (lengthOps 1 sigWidth ++ (contextOps ++
    (presentOps key ++ selectOps width verifyOps)))
def image (key width sigWidth : Nat) : Module :=
  ⟨imports,[1,3],[(ctor,8),(auth,9)],[(0,initOps key width ++ [(11,0)]),
    (2,authOps key width sigWidth ++ [(11,0)])]⟩

def makeKey (key : Nat) (k : Nat → Trace) : Trace :=
  .request vectorFn [] fun v => .request pushFn [v,key] k

def register (key width pk : Nat) :=
  sized pk width (makeKey key fun dest => .request putFn [dest,pk,2] fun _ => .result 2)

def verify (key width p s : Nat) : Trace :=
  makeKey key fun k => .request hasFn [k,2] fun found =>
    if found % 2^32 = 0 then .trap else
      .request getFn [k,2] fun pk => sized pk width
        (.request emptyFn [] fun ctx => .request verifyFn [pk,p,s,ctx] fun _ => .result 2)

def checkAuth (key width sigWidth p s c : Nat) :=
  sized p 32 (sized s sigWidth (if c &&& 255 = 75 then verify key width p s else .trap))

def locals (xs : List Nat) : Locals := fun k => xs[k]?.getD 0

theorem store_run (fuel key : Nat) (l : Locals) :
    run imports (fuel+9) (storeOps key) [] l =
      makeKey key fun k => .request putFn [k,l 0,2] fun _ => .result 2 := by rfl

theorem ctor_start (key width sigWidth pk : Nat) :
    invoke (image key width sigWidth) ctor [pk] =
      run imports 16 (initOps key width) [] (locals [pk]) := by
  have h : (image key width sigWidth).exports.lookup ctor = some 8 := by
    change ([(ctor,8),(auth,9)] : List Export).lookup ctor = some 8
    decide +kernel
  unfold invoke
  rw [h]
  rfl

theorem ctor_run (key width sigWidth pk : Nat) :
    invoke (image key width sigWidth) ctor [pk] = register key width pk := by
  erw [ctor_start,initOps,length_run 10 _ _ _ _ [vectorFn,pushFn,putFn,hasFn,getFn,emptyFn,verifyFn],
    store_run 2]
  rfl

theorem present_run (fuel key : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+6) (presentOps key ++ tail) [] l =
      makeKey key fun k => .request hasFn [k,2] fun b =>
        run imports fuel tail [b] (update l 3 k) := by rfl

theorem verify_run (fuel pk : Nat) (l : Locals) :
    run imports (fuel+7) verifyOps [pk] l =
      .request emptyFn [] fun ctx => .request verifyFn [pk,l 0,l 1,ctx] fun _ => .result 2 := by rfl

theorem auth_start (key width sigWidth p s c : Nat) :
    invoke (image key width sigWidth) auth [p,s,c] =
      run imports 51 (authOps key width sigWidth) [] (locals [p,s,c]) := by
  have h : (image key width sigWidth).exports.lookup auth = some 9 := by
    change ([(ctor,8),(auth,9)] : List Export).lookup auth = some 9
    decide +kernel
  unfold invoke
  rw [h]
  rfl

theorem auth_run (key width sigWidth p s c : Nat) :
    invoke (image key width sigWidth) auth [p,s,c] = checkAuth key width sigWidth p s c := by
  let rest := [vectorFn,pushFn,putFn,hasFn,getFn,emptyFn,verifyFn]
  erw [auth_start,authOps,length_run 45 _ _ _ _ rest,length_run 40 _ _ _ _ rest,
    context_run 34,present_run 29]
  simp only [imports,select_run 18]
  rfl

theorem terminates (key width sigWidth pk p s c : Nat) :
    Terminates (fun _ _ _ => True) (invoke (image key width sigWidth) ctor [pk]) ∧
    Terminates (fun _ _ _ => True) (invoke (image key width sigWidth) auth [p,s,c]) := by
  rw [ctor_run,auth_run]
  unfold register checkAuth verify sized makeKey
  constructor <;> repeat' first
    | exact .trap
    | exact .result
    | apply Terminates.request; intro w _
    | split
end ContextSignature
