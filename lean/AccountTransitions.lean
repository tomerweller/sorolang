import WasmExecution
import WasmHost

namespace AccountTransitions
open WasmDecode WasmExecution
open WasmExpr (pack shortSymbol)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def lengthFn : Import := ([98],[56],1)
def vectorFn : Import := ([118],[95],0)
def pushFn : Import := ([118],[54],2)
def hasFn : Import := ([108],[48],2)
def putFn : Import := ([108],[95],3)
def getFn : Import := ([108],[49],2)
def verifyFn : Import := ([99],[48],3)
def imports := [lengthFn,vectorFn,pushFn,hasFn,putFn,getFn,verifyFn]
def owner := shortSymbol "Owner"
def ctor := "__constructor".toUTF8.toList
def auth := "__check_auth".toUTF8.toList

def lengthOps (i n : Nat) : Ops :=
  [(32,i),(16,0),(66,pack n),(82,0),(4,64),(0,0),(11,0)]
def keyOps : Ops := [(16,1),(66,owner),(16,2)]
def presentOps (i : Nat) : Ops := keyOps ++ [(34,i),(66,2),(16,3)]
def writeOps : Ops := keyOps ++ [(32,0),(66,2),(16,4),(26,0),(66,2)]
def initOps : Ops := lengthOps 0 32 ++ presentOps 1 ++
  [(80,0),(69,0),(4,64),(0,0),(11,0)] ++ writeOps
def contextOps : Ops :=
  [(32,2),(66,255),(131,0),(66,75),(82,0),(4,64),(0,0),(11,0)]
def verifyOps : Ops := [(32,0),(32,1),(16,6),(26,0),(66,2)]
def loadOps : Ops := [(32,3),(66,2),(16,5),(34,4),(16,0),
  (66,pack 32),(82,0),(4,64),(0,0),(11,0),(32,4)]
def selectOps : Ops := [(167,0),(4,126)] ++ loadOps ++ [(5,0),(0,0),(11,0)] ++ verifyOps
def authOps : Ops := lengthOps 0 32 ++ lengthOps 1 64 ++ contextOps ++ presentOps 3 ++ selectOps

def image : Module := ⟨imports,[1,3],[(ctor,7),(auth,8)],
  [(1,initOps ++ [(11,0)]),(2,authOps ++ [(11,0)])]⟩

def spec : Bytes :=
  let n := fun (s : String) => s.toUTF8.toList
  WasmHost.metadata (WasmHost.Entry.spec
    ⟨ctor,[],true,[(n "public_key",.fixed 32)],.done,.unit⟩ ++ WasmHost.Entry.spec
    ⟨auth,[],true,[(n "signature_payload",.fixed 32),(n "signature",.fixed 64),
      (n "_auth_context",.values)],.done,.unit⟩)

-- Request trees specify only observable runtime calls and their order.
-- All stack and local-variable transitions use WasmExecution.
def sized (x n : Nat) (next : Trace) : Trace :=
  .request lengthFn [x] fun actual => if actual = pack n then next else .trap

def makeKey (k : Nat → Trace) : Trace :=
  .request vectorFn [] fun v => .request pushFn [v,owner] k

def register (pk : Nat) : Trace :=
  sized pk 32 (makeKey fun k => .request hasFn [k,2] fun existsWord =>
    if existsWord = 0 then makeKey fun dest =>
      .request putFn [dest,pk,2] fun _ => .result 2
    else .trap)

def verify (p sig : Nat) : Trace :=
  makeKey fun k => .request hasFn [k,2] fun found =>
    if found % 2^32 = 0 then .trap else
      .request getFn [k,2] fun pk => sized pk 32
        (.request verifyFn [pk,p,sig] fun _ => .result 2)

def checkAuth (p sig context : Nat) : Trace :=
  sized p 32 (sized sig 64 (if context &&& 255 = 75 then verify p sig else .trap))

theorem length_run (fuel i n : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+6) (lengthOps i n ++ tail) [] l =
      sized (l i) n (run imports (fuel+1) tail [] l) := by
  refine Eq.trans (b := Trace.request lengthFn [l i] fun w =>
    if (if w = pack n then 0 else 1 : Nat) = 0 then run imports (fuel+1) tail [] l
    else .trap) ?_ ?_
  · rfl
  unfold sized
  apply congrArg (Trace.request lengthFn [l i])
  funext w
  by_cases hw : w = pack n
  · simp [hw]
  · simp [hw]

theorem present_run (fuel i : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+6) (presentOps i ++ tail) [] l =
      makeKey fun k => .request hasFn [k,2] fun b =>
        run imports fuel tail [b] (update l i k) := by rfl

theorem write_run (fuel : Nat) (l : Locals) :
    run imports (fuel+9) writeOps [] l =
      makeKey fun k => .request putFn [k,l 0,2] fun _ => .result 2 := by rfl

def initTail : Ops := [(80,0),(69,0),(4,64),(0,0),(11,0)] ++ writeOps

theorem init_tail (fuel b : Nat) (l : Locals) :
    run imports (fuel+12) initTail [b] l =
      if b = 0 then makeKey fun k => .request putFn [k,l 0,2] fun _ => .result 2
      else .trap := by
  refine Eq.trans (b := if (if (if b = 0 then 1 else 0 : Nat) = 0 then 1 else 0 : Nat) = 0
    then run imports (fuel+9) writeOps [] l else .trap) ?_ ?_
  · rfl
  rw [write_run]
  by_cases hb : b = 0 <;> simp [hb]

def locals (xs : List Nat) : Locals := fun k => xs[k]?.getD 0

theorem ctor_start (pk : Nat) : invoke image ctor [pk] =
    run imports 27 (lengthOps 0 32 ++ (presentOps 1 ++ initTail)) [] (locals [pk]) := by
  have h : image.exports.lookup ctor = some 7 := by simp [image]
  unfold invoke
  rw [h]
  rfl

theorem ctor_run (pk : Nat) : invoke image ctor [pk] = register pk := by
  rw [ctor_start,length_run 21,present_run 16]
  simp only [init_tail 4]
  rfl

theorem verify_run (fuel pk : Nat) (l : Locals) :
    run imports (fuel+6) verifyOps [pk] l =
      .request verifyFn [pk,l 0,l 1] (fun _ => .result 2) := by rfl

theorem load_run (fuel : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+9) (loadOps ++ tail) [] l =
      .request getFn [l 3,2] (fun pk =>
        sized pk 32 (run imports fuel tail [pk] (update l 4 pk))) := by
  refine Eq.trans (b := Trace.request getFn [l 3,2] fun pk =>
    .request lengthFn [pk] fun w =>
      if (if w = pack 32 then 0 else 1 : Nat) = 0 then
        run imports fuel tail [pk] (update l 4 pk) else .trap) ?_ ?_
  · rfl
  apply congrArg (Trace.request getFn [l 3,2])
  funext pk
  apply congrArg (Trace.request lengthFn [pk])
  funext w
  by_cases hw : w = pack 32 <;> simp [hw]

theorem select_run (fuel b : Nat) (l : Locals) :
    run imports (fuel+17) selectOps [b] l =
      if b % 2^32 = 0 then .trap else
        .request getFn [l 3,2] fun pk => sized pk 32
          (.request verifyFn [pk,l 0,l 1] fun _ => .result 2) := by
  refine Eq.trans (b := if b % 2^32 = 0 then Trace.trap
    else run imports (fuel+15) (loadOps ++ verifyOps) [] l) ?_ ?_
  · rfl
  rw [load_run (fuel+6)]
  simp only [verify_run]
  rfl

theorem context_run (fuel : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+7) (contextOps ++ tail) [] l =
      if l 2 &&& 255 = 75 then run imports (fuel+1) tail [] l else .trap := by
  refine Eq.trans (b := if (if l 2 &&& 255 = 75 then 0 else 1 : Nat) = 0
    then run imports (fuel+1) tail [] l else .trap) ?_ ?_
  · rfl
  by_cases h : l 2 &&& 255 = 75 <;> simp [h]

theorem auth_start (p s c : Nat) : invoke image auth [p,s,c] =
    run imports 50 (lengthOps 0 32 ++ (lengthOps 1 64 ++ (contextOps ++
      (presentOps 3 ++ selectOps)))) [] (locals [p,s,c]) := by
  have h : image.exports.lookup auth = some 8 := by
    change ([(ctor,7),(auth,8)] : List Export).lookup auth = some 8
    decide +kernel
  unfold invoke
  rw [h]
  rfl

theorem auth_run (p s c : Nat) : invoke image auth [p,s,c] = checkAuth p s c := by
  rw [auth_start,length_run 44,length_run 39,context_run 33,present_run 28]
  simp only [select_run 11]
  rfl

theorem terminates (pk p s c : Nat) :
    Terminates (fun _ _ _ => True) (invoke image ctor [pk]) ∧
    Terminates (fun _ _ _ => True) (invoke image auth [p,s,c]) := by
  rw [ctor_run,auth_run]
  unfold register checkAuth verify sized makeKey
  constructor <;> repeat' first
    | exact .trap
    | exact .result
    | apply Terminates.request; intro w _
    | split

end AccountTransitions
