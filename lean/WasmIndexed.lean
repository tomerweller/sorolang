import WasmScale
import WasmAuthRequests

namespace WasmIndexed
open WasmDecode WasmExecution WasmByteRequests
open WasmAuthRequests (authFn)
open WasmExpr (pack U u32Guard arithmeticOps)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def imports := [vectorFn,pushFn,hasFn,getFn,authFn,putFn]
def keyOps (key : Nat) : Ops := [(16,0),(66,key),(16,1),(32,0),(16,1)]
def fetch : Ops := [(32,1),(66,1),(16,3),(34,2),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0),(32,2)]
def loadOps (key d : Nat) := keyOps key ++ [(34,1),(66,1),(16,2),(167,0),(4,126)] ++
  fetch ++ [(5,0),(66,pack d),(11,0)]
def reader (key d : Nat) := tagOps 0 77 ++ loadOps key d
def writeOps (key : Nat) := keyOps key ++ [(32,3),(66,1),(16,5),(26,0),(32,3)]
def finish (key : Nat) : Ops := [(66,32),(136,0),(32,1),(66,32),(136,0)] ++
  arithmeticOps .add 2 ++ [(33,3)] ++ writeOps key
def caller (key : Nat) : Ops := [(32,0),(16,4),(26,0),(32,0),(16,6)] ++ finish key
def getter : Bytes := [116,111,116,97,108]
def setter : Bytes := [105,110,99,114,101,109,101,110,116]
def image (key d : Nat) : Module :=
  ⟨imports,[1,2],[(getter,6),(setter,7)],[(2,reader key d ++ [(11,0)]),
    (2,tagOps 0 77 ++ u32Guard 1 ++ caller key ++ [(11,0)])]⟩

def withKey (key a : Nat) (k : Nat → Trace) : Trace :=
  .request vectorFn [] fun v => .request pushFn [v,key] fun prefixWord =>
  .request pushFn [prefixWord,a] k
def load (key d a : Nat) (next : Nat → Trace) : Trace :=
  withKey key a fun k => .request hasFn [k,1] fun b =>
    if b % 2^32 = 0 then next (pack d) else
      .request getFn [k,1] fun w => if w % 2^32 = 4 then next w else .trap
def save (key a w : Nat) : Trace :=
  withKey key a fun k => .request putFn [k,w,1] fun _ => .result w
def add (key a n w : Nat) : Trace :=
  let x := ((w >>> 32) + n) % 2^64
  if (if x > 4294967295 then 1 else 0 : Nat) = 0 then save key a (((x <<< 32) % 2^64) ||| 4)
  else .trap
def increment (key d a n : Nat) : Trace :=
  .request authFn [a] fun _ => load key d a (add key a n)

theorem add_pack (key a : Nat) (n x : U) :
    add key a n.val (pack x.val) =
    if x.val+n.val < 2^32 then save key a (pack (x.val+n.val)) else .trap := by
  simp only [add,WasmExpr.unpack,Nat.mod_eq_of_lt (show x.val+n.val < 2^64 by omega)]
  by_cases ok : x.val+n.val < 2^32
  · simp only [ok,show ¬ x.val+n.val > 4294967295 by omega,↓reduceIte,
      WasmExpr.retag _ (by omega : x.val+n.val ≤ 4294967295)]
  · simp [ok,show x.val+n.val > 4294967295 by omega]

theorem tag_frame (m : Module) (fuel : Nat) (l : Locals) (tail : Ops) (ok : l 0 &&& 255 = 77) :
    frames m (fuel+6) [] (tagOps 0 77 ++ tail) [] l = frames m fuel [] tail [] l := by
  refine Eq.trans (b := if (if l 0 &&& 255 = 77 then 0 else 1 : Nat) = 0 then
    frames m fuel [] tail [] l else frames m fuel [] ((0,0)::tail) [] l) ?_ ?_
  · rfl
  simp only [ok,↓reduceIte]

theorem fetch_run (key d fuel k : Nat) (l : Locals) :
    frames (image key d) (fuel+10) [] fetch [] (update l 1 k) =
      .request getFn [k,1] fun w => if w % 2^32 = 4 then .result w else .trap := by
  refine Eq.trans (b := Trace.request getFn [k,1] fun w =>
    if (if w % 2^32 = 4 then 0 else 1 : Nat) = 0 then .result w else .trap) ?_ ?_
  · rfl
  apply congrArg (Trace.request getFn [k,1])
  funext w
  by_cases ok : w % 2^32 = 4 <;> simp [ok]

theorem reader_run (key d fuel a : Nat) (tag : a &&& 255 = 77) :
    frames (image key d) (fuel+26) [] (reader key d) [] (fun i => [a][i]?.getD 0) =
      load key d a Trace.result := by
  let l : Locals := fun i => [a][i]?.getD 0
  rw [reader,tag_frame _ (fuel+20) l _ tag]
  refine Eq.trans (b := withKey key a fun k => .request hasFn [k,1] fun b =>
    if b % 2^32 = 0 then .result (pack d) else
      frames (image key d) (fuel+10) [] fetch [] (update l 1 k)) ?_ ?_
  · rfl
  simp only [fetch_run,load]

theorem resume (key d a : Nat) (k : Nat → Trace) :
    (load key d a Trace.result).continueWith k = load key d a k := by
  simp only [load,withKey,Trace.continueWith,apply_ite (Trace.continueWith k)]

def args (a n : Nat) : Locals := fun i => [a,pack n][i]?.getD 0
theorem write_run (key d fuel : Nat) (l : Locals) :
    frames (image key d) (fuel+11) [] (writeOps key) [] l = save key (l 0) (l 3) := by
  rfl

theorem add_run (m : Module) (fuel x y : Nat) (l : Locals) (tail : Ops) :
    frames m (fuel+11) [] (arithmeticOps .add 2 ++ ((33,3)::tail)) [y,x] l =
      let z := (x+y) % 2^64
      if (if z > 4294967295 then 1 else 0 : Nat) = 0 then
        frames m fuel [] tail [] (update (update l 2 z) 3 (((z <<< 32) % 2^64) ||| 4))
      else .trap := by rfl

theorem operands (m : Module) (fuel w : Nat) (l : Locals) (tail : Ops) :
    frames m (fuel+5) [] ([(66,32),(136,0),(32,1),(66,32),(136,0)] ++ tail) [w] l =
      frames m fuel [] tail [l 1 >>> 32,w >>> 32] l := by rfl

theorem finish_run (key d fuel a n w : Nat) :
    frames (image key d) (fuel+27) [] (finish key) [w] (args a n) = add key a n w := by
  simp only [finish,List.append_assoc,List.singleton_append]
  rw [operands _ (fuel+22),add_run _ (fuel+11)]
  simp only [write_run,show args a n 1 = pack n by rfl,WasmExpr.unpack,add]
  simp [update,args]

theorem call_run (key d fuel a n : Nat) (tag : a &&& 255 = 77) :
    frames (image key d) (fuel+32) [] (caller key) [] (args a n) = increment key d a n := by
  refine Eq.trans (b := Trace.request authFn [a] fun _ =>
    (frames (image key d) (fuel+27) [] (reader key d) [] (fun i => [a][i]?.getD 0)).continueWith
      (fun w => frames (image key d) (fuel+27) [] (finish key) [w] (args a n))) ?_ ?_
  · rfl
  simp only [reader_run key d (fuel+1) a tag,finish_run,resume,increment]

theorem total_run (key d fuel a : Nat) (tag : a &&& 255 = 77) :
    enterExport (image key d) getter [a] (fuel+26) = load key d a Trace.result :=
  reader_run key d fuel a tag

theorem increment_run (key d fuel a n : Nat) (tag : a &&& 255 = 77) :
    enterExport (image key d) setter [a,pack n] (fuel+43) = increment key d a n := by
  refine Eq.trans (b := frames (image key d) (fuel+43) []
    (tagOps 0 77 ++ (u32Guard 1 ++ caller key)) [] (args a n)) ?_ ?_
  · rfl
  have ok : args a n 1 % 2^32 = 4 := by change pack n % 2^32 = 4; unfold pack; omega
  rw [tag_frame _ (fuel+37) _ _ tag,WasmScale.guard_run _ (fuel+32) 1 _ ok,call_run _ _ _ _ _ tag]

theorem finishes (key d a n : Nat) :
    Terminates (fun _ _ _ => True) (load key d a Trace.result) ∧
    Terminates (fun _ _ _ => True) (increment key d a n) := by
  unfold increment load add save withKey
  dsimp only
  repeat' first | constructor <;> try intro w _ | split
end WasmIndexed
