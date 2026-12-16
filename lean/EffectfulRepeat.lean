import WasmFrames
import WasmLoop
import WasmStorage
import WasmHost

namespace EffectfulRepeat
open WasmExecution WasmDecode
open WasmExpr (pack U u32Guard)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def key := WasmExpr.shortSymbol "last"
def sumName : Bytes := [115,117,109]
def addName : Bytes := [97,100,100]
def args (a b : Nat) : Locals := fun i => [a,b][i]?.getD 0
def plusOps : Ops := [(32,0),(32,1),(16,4)]
def callback : Ops := [(66,key),(32,0),(66,2),(16,0),(26,0)] ++ plusOps
def module : WasmDecode.Module :=
  ⟨[WasmStorage.put],[2,2,2,2],[(sumName,1),(addName,3)],[
    (3,WasmLoop.loopOps 2),(0,callback ++ [(11,0)]),
    (0,u32Guard 0 ++ u32Guard 1 ++ plusOps ++ [(11,0)]),
    WasmExpr.helperBody .add]⟩

def metadata : Bytes :=
  let entry := fun (name a b : Bytes) => WasmHost.Entry.spec
    ⟨name,[],true,[(a,.u32),(b,.u32)],.done,.result (.num (.slot 0))⟩
  WasmHost.metadata (entry sumName [110] [115,116,97,114,116] ++ entry addName [97] [98])

def run := frames module

theorem guard_run (fuel i : Nat) (l : Locals) (ok : l i % 2^32 = 4) (tail : Ops) :
    run (fuel+5) [] (u32Guard i ++ tail) [] l = run fuel [] tail [] l := by
  refine Eq.trans (b := if (if l i % 2^32 = 4 then 0 else 1 : Nat) = 0 then
    run fuel [] tail [] l else run fuel [] ((0,0)::tail) [] l) ?_ ?_
  · rfl
  simp only [ok,↓reduceIte]

def helperOps := [(32,0),(66,32),(136,0),(32,1),(66,32),(136,0)] ++
  WasmExpr.arithmeticOps .add 2

def plus (a b : Nat) : Trace :=
  if a+b < 2^32 then .result (pack (a+b)) else .trap

theorem unpack_run (fuel a b : Nat) (tail : Ops) :
    run (fuel+6) [] ([(32,0),(66,32),(136,0),(32,1),(66,32),(136,0)] ++ tail)
      [] (args a b) = run fuel [] tail [b >>> 32,a >>> 32] (args a b) := by rfl

theorem finish_run (fuel x : Nat) (l : Locals) :
    run (fuel+6) [] [(32,2),(66,32),(134,0),(66,4),(132,0)] [] (update l 2 x) =
      .result ((x <<< 32) % 2^64 ||| 4) := by rfl

theorem arithmetic_run (fuel a b : Nat) (l : Locals) :
    run (fuel+11) [] (WasmExpr.arithmeticOps .add 2) [b,a] l =
      let x := (a+b)%2^64
      if (if x > 4294967295 then 1 else 0 : Nat) = 0 then
        Trace.result ((x <<< 32) % 2^64 ||| 4) else .trap := by
  dsimp only
  rw [← finish_run fuel _ l]
  rfl

theorem helper (fuel : Nat) (a b : U) :
    run (fuel+17) [] helperOps [] (args (pack a.val) (pack b.val)) = plus a.val b.val := by
  let x := ((pack a.val >>> 32) + (pack b.val >>> 32)) % 2^64
  rw [helperOps,unpack_run (fuel+11),arithmetic_run]
  dsimp only
  have hx : x = a.val+b.val := by
    simp only [x,WasmExpr.unpack,Nat.mod_eq_of_lt (show a.val+b.val < 2^64 by omega)]
  unfold x at hx
  rw [hx,plus]
  by_cases h : a.val+b.val < 2^32
  · simp only [h,show ¬ a.val+b.val > 4294967295 by omega,↓reduceIte,
      WasmExpr.retag _ (show a.val+b.val ≤ 4294967295 by omega)]
  · simp [h,show a.val+b.val > 4294967295 by omega]

theorem plus_run (fuel : Nat) (a b : U) :
    run (fuel+20) [] plusOps [] (args (pack a.val) (pack b.val)) = plus a.val b.val := by
  refine Eq.trans (b := (run (fuel+17) [] helperOps [] (args (pack a.val) (pack b.val))).continueWith
    (fun w => run (fuel+17) [] [] [w] (args (pack a.val) (pack b.val)))) ?_ ?_
  · rfl
  rw [helper,plus]
  split <;> rfl

theorem put_run (fuel a b : Nat) (tail : Ops) :
    run (fuel+5) [] ([(66,key),(32,0),(66,2),(16,0),(26,0)] ++ tail) [] (args a b) =
      Trace.request WasmStorage.put [key,a,2] (fun _ => run fuel [] tail [] (args a b)) := by rfl

theorem callback_run (fuel : Nat) (a b : U) :
    run (fuel+25) [] callback [] (args (pack a.val) (pack b.val)) =
      Trace.request WasmStorage.put [key,pack a.val,2] (fun _ => plus a.val b.val) := by
  rw [callback,put_run (fuel+20)]
  simp only [plus_run]

theorem tag (x : Nat) : pack x % 2^32 = 4 := by unfold pack; omega

theorem add_start (fuel a b : Nat) :
    enterExport module addName [a,b] fuel =
      run fuel [] (u32Guard 0 ++ (u32Guard 1 ++ plusOps)) [] (args a b) := by rfl

theorem add_export (a b : U) :
    enterExport module addName [pack a.val,pack b.val] 30 = plus a.val b.val := by
  let l := args (pack a.val) (pack b.val)
  rw [add_start,guard_run 25 0 l (tag a.val),guard_run 20 1 l (tag b.val)]
  exact plus_run 0 a b

def back : Ops := [(33,3),(32,4),(66,4294967296),(124,0),(33,4),(12,0)]
def calls : Ops := [(32,3),(32,4),(16,2)] ++ back
def iteration : Ops := [(32,4),(32,2),(90,0),(13,1)] ++ calls
def inner : Ops := [(3,64)] ++ iteration ++ [(11,0)]
def labels : List Label := [⟨true,iteration,[]⟩,⟨false,inner,[(32,3)]⟩]
def setup : Ops := [(32,0),(33,2),(32,1),(33,3),(66,4),(33,4),(2,64)] ++
  inner ++ [(11,0),(32,3)]

def loop (fuel : Nat) (l : Locals) := run fuel labels iteration [] l

theorem start (fuel a b : Nat) :
    enterExport module sumName [a,b] fuel =
      run fuel [] (u32Guard 0 ++ (u32Guard 1 ++ setup)) [] (args a b) := by rfl

theorem init_loop (fuel : Nat) (l : Locals) :
    run (fuel+8) [] setup [] l =
      loop fuel (update (update (update l 2 (l 0)) 3 (l 1)) 4 4) := by rfl

theorem test_loop (fuel : Nat) (l : Locals) :
    loop (fuel+4) l =
      if (if l 4 ≥ l 2 then 1 else 0 : Nat) = 0 then run fuel labels calls [] l
      else run fuel [] [(32,3)] [] l := by rfl

theorem call_loop (fuel : Nat) (l : Locals) :
    run (fuel+3) labels calls [] l =
      (run fuel [] callback [] (args (l 3) (l 4))).continueWith
        (fun w => run fuel labels back [w] l) := by rfl

theorem back_loop (fuel w : Nat) (l : Locals) :
    run (fuel+6) labels back [w] l =
      loop fuel (update (update l 3 w) 4 ((l 4 + 2^32) % 2^64)) := by rfl

def fold : Nat → Nat → Nat → Trace
  | 0, _, a => .result (pack a)
  | n+1, i, a => .request WasmStorage.put [key,pack a,2] fun _ =>
    if a+i < 2^32 then fold n (i+1) (a+i) else .trap

theorem advance (fuel : Nat) (a i : U) (l : Locals)
    (acc : l 3 = pack a.val) (idx : l 4 = pack i.val) :
    run (fuel+34) labels calls [] l =
    Trace.request WasmStorage.put [key,pack a.val,2] fun _ =>
      if a.val+i.val < 2^32 then
        loop (fuel+25) (update (update l 3 (pack (a.val+i.val))) 4 ((l 4 + 2^32) % 2^64))
      else .trap := by
  rw [call_loop (fuel+31),acc,idx,callback_run (fuel+6) a i]
  simp only [Trace.continueWith,plus]
  apply congrArg (Trace.request WasmStorage.put [key,pack a.val,2])
  funext w
  split
  · rw [Trace.continueWith,back_loop (fuel+25),idx]
  · rfl

theorem done (fuel : Nat) (l : Locals) (ge : l 4 ≥ l 2) :
    loop (fuel+6) l = .result (l 3) := by
  rw [test_loop (fuel+2),ite_eq_right (by simp [ge])]
  rfl

theorem loop_step (fuel i a : Nat) (l : Locals) (lt : ¬ l 4 ≥ l 2)
    (ha : a < 2^32) (hi : i < 2^32)
    (acc : l 3 = pack a) (idx : l 4 = pack i) :
    loop (fuel+38) l =
    Trace.request WasmStorage.put [key,pack a,2] fun _ =>
      if a+i < 2^32 then
        loop (fuel+25) (update (update l 3 (pack (a+i))) 4 ((l 4 + 2^32) % 2^64))
      else .trap := by
  rw [test_loop (fuel+34),ite_eq_left (by simp [lt])]
  exact advance fuel ⟨a,ha⟩ ⟨i,hi⟩ l acc idx

theorem index_step (i : Nat) (h : i+1 < 2^32) :
    (pack i + 2^32) % 2^64 = pack (i+1) := by
  unfold pack
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem induction_rule (exec : Nat → Locals → Trace)
    (stop : ∀ l : Locals, l 4 ≥ l 2 → exec 25 l = .result (l 3))
    (more : ∀ (fuel i a : Nat) (l : Locals), ¬ l 4 ≥ l 2 →
      a < 2^32 → i < 2^32 → l 3 = pack a → l 4 = pack i →
      exec (fuel+38) l =
        Trace.request WasmStorage.put [key,pack a,2] fun _ =>
          if a+i < 2^32 then
            exec (fuel+25) (update (update l 3 (pack (a+i))) 4 ((l 4 + 2^32) % 2^64))
          else .trap)
    (n i a limit : Nat) (l : Locals)
    (bound : i+n = limit) (hl : limit < 2^32) (ha : a < 2^32)
    (lim : l 2 = pack limit) (acc : l 3 = pack a) (idx : l 4 = pack i) :
    exec (n*13+25) l = fold n i a := by
  induction n generalizing i a l with
  | zero =>
    have ge : l 4 ≥ l 2 := by rw [lim,idx]; unfold pack; omega
    exact (stop l ge).trans (congrArg Trace.result acc)
  | succ n ih =>
    have lt : ¬ l 4 ≥ l 2 := by rw [lim,idx]; unfold pack; omega
    rw [show (n+1)*13+25 = n*13+38 by omega]
    refine (more (n*13) i a l lt ha (by omega) acc idx).trans ?_
    rw [fold]
    apply congrArg (Trace.request WasmStorage.put [key,pack a,2])
    funext w
    by_cases ok : a+i < 2^32
    · simp only [ok,↓reduceIte,idx,index_step i (by omega)]
      exact ih (i+1) (a+i) (update (update l 3 (pack (a+i))) 4 (pack (i+1)))
        (by omega) ok lim rfl rfl
    · simp only [ok,↓reduceIte]

theorem sum_export (n a : U) :
    enterExport module sumName [pack n.val,pack a.val] (n.val*13+43) =
      fold n.val 0 a.val := by
  let l := args (pack n.val) (pack a.val)
  rw [start,guard_run (n.val*13+38) 0 l (tag n.val),
    guard_run (n.val*13+33) 1 l (tag a.val),init_loop (n.val*13+25)]
  exact induction_rule loop (done 19) loop_step n.val 0 a.val n.val
    (update (update (update l 2 (l 0)) 3 (l 1)) 4 4) (by omega) n.isLt a.isLt rfl rfl rfl

theorem finishes (n i a : Nat) : Terminates (fun _ _ _ => True) (fold n i a) := by
  induction n generalizing i a with
  | zero => exact .result
  | succ n ih =>
    rw [fold]
    apply Terminates.request
    intro w _
    split
    · apply ih
    · exact .trap

end EffectfulRepeat
