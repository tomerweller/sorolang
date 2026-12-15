import WasmScale
import WasmByteRequests

namespace WasmPair
open WasmDecode WasmExecution WasmByteRequests
open WasmExpr (pack arithmeticOps u32Guard)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def emptyMap : Import := ([109],[95],0)
def insert : Import := ([109],[48],3)
def lookup : Import := ([109],[49],2)
def imports := [hasFn,getFn,emptyMap,insert,lookup,putFn]
structure Layout where
  key : Nat
  first : Nat
  second : Nat
  getter : Bytes
  setter : Bytes

variable (s : Layout)
def fetchOps : Ops := [(32,0),(66,2),(16,1),(34,1),(66,255),(131,0),(66,76),
  (82,0),(4,64),(0,0),(11,0),(32,1)]
def construct (x y : Instruction) : Ops :=
  [(16,2),(66,s.first),x,(16,3),(66,s.second),y,(16,3)]
def reader : Ops := [(66,s.key),(34,0),(66,2),(16,0),(167,0),(4,126)] ++
  fetchOps ++ [(5,0)] ++ construct s (66,4) (66,4) ++ [(11,0)]
def saveOps : Ops := [(66,s.key)] ++ construct s (32,3) (32,0) ++
  [(66,2),(16,5),(26,0),(32,3)]
def calcOps : Ops := [(32,1),(66,32),(136,0),(32,0),(66,32),(136,0)] ++
  (arithmeticOps .add 2 ++ ((33,3)::saveOps s))
def project : Ops := [(66,s.first),(16,4),(34,1),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0)] ++ calcOps s
def image : Module := ⟨imports,[0,1],[(s.getter,6),(s.setter,7)],
  [(2,reader s ++ [(11,0)]),(3,u32Guard 0 ++ ((16,6)::project s) ++ [(11,0)])]⟩

def make (x y : Nat) (k : Nat → Trace) : Trace :=
  .request emptyMap [] fun m => .request insert [m,s.first,x] fun t =>
  .request insert [t,s.second,y] k
def load (k : Nat → Trace) : Trace :=
  .request hasFn [s.key,2] fun b => if b % 2^32 = 0 then make s 4 4 k else
    .request getFn [s.key,2] fun w => if w &&& 255 = 76 then k w else .trap
def save (n w : Nat) : Trace :=
  make s w n fun m => .request putFn [s.key,m,2] fun _ => .result w
def bump (n w : Nat) : Trace :=
  let z := ((w >>> 32) + n) % 2^64
  if (if z > 4294967295 then 1 else 0 : Nat) = 0 then
    save s (pack n) (((z <<< 32) % 2^64) ||| 4) else .trap
def changeField (n m : Nat) : Trace :=
  .request lookup [m,s.first] fun w => if w % 2^32 = 4 then bump s n w else .trap

theorem fetch_run (fuel : Nat) (l : Locals) :
    frames (image s) (fuel+11) [] fetchOps [] l =
      .request getFn [l 0,2] fun w => if w &&& 255 = 76 then .result w else .trap := by
  refine Eq.trans (b := Trace.request getFn [l 0,2] fun w =>
    if (if w &&& 255 = 76 then 0 else 1 : Nat) = 0 then .result w else .trap) ?_ ?_
  · rfl
  apply congrArg (Trace.request getFn [l 0,2])
  funext w
  by_cases ok : w &&& 255 = 76 <;> simp [ok]

theorem reader_run (fuel : Nat) (l : Locals) :
    frames (image s) (fuel+17) [] (reader s) [] l = load s Trace.result := by
  refine Eq.trans (b := Trace.request hasFn [s.key,2] fun b =>
    if b % 2^32 = 0 then make s 4 4 Trace.result else
      frames (image s) (fuel+11) [] fetchOps [] (update l 0 s.key)) ?_ ?_
  · rfl
  simp only [fetch_run,load]
  <;> rfl

theorem resume (k : Nat → Trace) :
    (load s Trace.result).continueWith k = load s k := by
  simp only [load,make,Trace.continueWith,apply_ite (Trace.continueWith k)]

theorem save_run (fuel : Nat) (l : Locals) :
    frames (image s) (fuel+13) [] (saveOps s) [] l = save s (l 0) (l 3) := by rfl

theorem operands (m : Module) (fuel : Nat) (tail : Ops) (l : Locals) :
    frames m (fuel+6) [] ([(32,1),(66,32),(136,0),(32,0),(66,32),(136,0)] ++ tail) [] l =
      frames m fuel [] tail [l 0 >>> 32,l 1 >>> 32] l := by rfl

theorem calc_run (fuel n w : Nat) (l : Locals) (arg : l 0 = pack n) :
    frames (image s) (fuel+30) [] (calcOps s) [] (update l 1 w) = bump s n w := by
  rw [calcOps,operands _ (fuel+24),WasmScale.add_store _ (fuel+13)]
  simp only [save_run,bump]
  simp [update,arg,WasmExpr.unpack]

theorem projection (fuel a key : Nat) (l : Locals) (tail : Ops) :
    frames (image s) (fuel+8) [] ([(66,key),(16,4),(34,1),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0)] ++ tail)
      [a] l = .request lookup [a,key] fun w => if w % 2^32 = 4 then
        frames (image s) (fuel+1) [] tail [] (update l 1 w) else .trap := by
  refine Eq.trans (b := Trace.request lookup [a,key] fun w =>
    if (if w % 2^32 = 4 then 0 else 1 : Nat) = 0 then
      frames (image s) (fuel+1) [] tail [] (update l 1 w) else .trap) ?_ ?_
  · rfl
  apply congrArg (Trace.request lookup [a,key])
  funext w
  by_cases ok : w % 2^32 = 4 <;> simp [ok]

theorem call_run (fuel n : Nat) (l : Locals) (arg : l 0 = pack n) :
    frames (image s) (fuel+38) [] ((16,6)::project s) [] l = load s (changeField s n) := by
  refine Eq.trans (b := (frames (image s) (fuel+37) [] (reader s) [] (fun _ => 0)).continueWith
    (fun a => frames (image s) (fuel+37) [] (project s) [a] l)) ?_ ?_
  · rfl
  simp only [reader_run s (fuel+20),resume,project,projection s (fuel+29),
    calc_run s fuel n _ l arg]
  rfl

theorem start_get (fuel : Nat) : enterExport (image s) s.getter [] fuel =
    frames (image s) fuel [] (reader s) [] (fun _ => 0) := by
  have eq : ([(s.getter,6),(s.setter,7)] : List Export).lookup s.getter = some 6 := by simp
  unfold enterExport image
  rw [eq]
  rfl

theorem getter_run (fuel : Nat) : enterExport (image s) s.getter [] (fuel+17) =
    load s Trace.result := by rw [start_get,reader_run]

theorem start_set (ne : s.setter ≠ s.getter) (fuel n : Nat) :
    enterExport (image s) s.setter [pack n] fuel =
    frames (image s) fuel [] (u32Guard 0 ++ ((16,6)::project s)) []
      (fun i => [pack n][i]?.getD 0) := by
  have eq : ([(s.getter,6),(s.setter,7)] : List Export).lookup s.setter = some 7 := by
    simp [List.lookup,show (s.setter == s.getter) = false by simp [ne]]
  unfold enterExport image
  rw [eq]
  rfl

theorem setter_run (ne : s.setter ≠ s.getter) (fuel n : Nat) :
    enterExport (image s) s.setter [pack n] (fuel+43) = load s (changeField s n) := by
  let l : Locals := fun i => [pack n][i]?.getD 0
  have ok : l 0 % 2^32 = 4 := by change pack n % 2^32 = 4; unfold pack; omega
  rw [start_set s ne,WasmScale.guard_run _ (fuel+38) 0 l ok,call_run s fuel n l rfl]

theorem finishes (n : Nat) :
    Terminates (fun _ _ _ => True) (load s Trace.result) ∧
    Terminates (fun _ _ _ => True) (load s (changeField s n)) := by
  unfold load changeField bump save make
  dsimp only
  repeat' first | constructor <;> try intro w _ | split
end WasmPair
