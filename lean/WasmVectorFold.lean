import WasmFrames
import WasmKeyFold
import WasmByteRequests

namespace WasmVectorFold
open WasmDecode WasmExecution WasmByteRequests
open WasmExpr (pack)
open WasmKeyFold (sizeGuard)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def verifyFn : Import := ([99],[48],3)
def countFn : Import := ([118],[51],1)
def getItem : Import := ([118],[49],2)
def imports := [lengthFn,verifyFn,pushFn,vectorFn,countFn,getItem]
def verify : Bytes := [118,101,114,105,102,121]
def canonical : Bytes := [99,97,110,111,110,105,99,97,108,105,122,101,95,107,101,121]
def batch : Bytes := [98,97,116,99,104,95,99,97,110,111,110,105,99,97,108,105,122,101,95,107,101,121]
def checkOps : Ops := [(32,1),(32,0),(32,2),(16,1),(26,0),(66,1)]
def verifyOps := tagOps 0 72 ++ (lengthOps 1 32 ++ (lengthOps 2 64 ++ checkOps))
def single : Ops := lengthOps 0 32 ++ [(32,0)]
def callback : Ops := [(32,0),(32,1),(16,7),(16,2)]
def back : Ops := [(33,2),(32,3),(66,2^32),(124,0),(33,3),(12,0)]
def calls : Ops := [(32,5),(32,3),(16,8)] ++ back
def fetch : Ops := [(32,2),(32,1),(32,3),(16,5),(34,5)] ++ (sizeGuard 32 ++ calls)
def iteration : Ops := [(32,3),(32,4),(90,0),(13,1)] ++ fetch
def inner : Ops := [(3,64)] ++ iteration ++ [(11,0)]
def setup : Ops := [(32,0),(33,1),(16,3),(33,2),(32,1),(16,4),(33,4),(66,4),(33,3),
  (2,64)] ++ inner ++ [(11,0),(32,2)]
def batchOps := tagOps 0 75 ++ setup
def image : Module := ⟨imports,[3,1,3,1],[(verify,6),(canonical,7),(batch,9)],
  [(0,verifyOps ++ [(11,0)]),(0,single ++ [(11,0)]),(0,callback ++ [(11,0)]),
   (5,batchOps ++ [(11,0)])]⟩
def labels : List Label := [⟨true,iteration,[]⟩,⟨false,inner,[(32,2)]⟩]
def locals (args : List Nat) : Locals := fun i => args[i]?.getD 0
def loop (fuel : Nat) (l : Locals) := frames image fuel labels iteration [] l

-- A fixed-width byte check preserves the rest of the operand stack. This
-- applies both to entry arguments and to an element above a live accumulator.
theorem width_run (m : Module) (first : m.imports[0]? = some lengthFn)
    (fuel w n : Nat) (ls : List Label) (tail : Ops) (s : List Nat) (l : Locals) :
    frames m (fuel+5) ls (sizeGuard n ++ tail) (w::s) l =
      sized w n (frames m (fuel+1) ls tail s l) := by
  refine Eq.trans (b := Trace.request lengthFn [w] fun r =>
    if (if r = pack n then 0 else 1 : Nat) = 0 then frames m (fuel+1) ls tail s l else .trap) ?_ ?_
  · rcases m with ⟨fs,arities,exports,bodies⟩
    cases fs with
    | nil => contradiction
    | cons f rest =>
      have eq : f = lengthFn := Option.some.inj first
      subst f
      rfl
  apply congrArg (Trace.request lengthFn [w])
  funext r
  by_cases ok : r = pack n <;> simp [ok]

theorem guard_run (m : Module) (fuel : Nat) {i : Nat} (tag : Nat) (tail : Ops) (l : Locals) :
    frames m (fuel+7) [] (tagOps i tag ++ tail) [] l =
      if l i &&& 255 = tag then frames m (fuel+1) [] tail [] l else .trap := by
  refine Eq.trans (b := if (if l i &&& 255 = tag then 0 else 1 : Nat) = 0 then
    frames m (fuel+1) [] tail [] l else .trap) ?_ ?_
  · rfl
  by_cases ok : l i &&& 255 = tag <;> simp [ok]

theorem length_run (fuel i n : Nat) (tail : Ops) (l : Locals) :
    frames image (fuel+6) [] (lengthOps i n ++ tail) [] l =
      sized (l i) n (frames image (fuel+1) [] tail [] l) := by
  rw [← width_run image rfl fuel (l i)]
  rfl

def signature (p k s : Nat) : Trace :=
  if p &&& 255 = 72 then sized k 32 (sized s 64
    (.request verifyFn [k,p,s] fun _ => .result 1)) else .trap

theorem verify_run (fuel p k s : Nat) :
    enterExport image verify [p,k,s] (fuel+23) = signature p k s := by
  refine Eq.trans (b := frames image (fuel+23) [] verifyOps [] (locals [p,k,s])) ?_ ?_
  · rfl
  rw [verifyOps,guard_run _ (fuel+16),length_run (fuel+11),length_run (fuel+6)]
  rfl

theorem single_run (fuel : Nat) (l : Locals) :
    frames image (fuel+7) [] single [] l = sized (l 0) 32 (.result (l 0)) := by
  rw [single,length_run (fuel+1)]
  rfl

theorem canonical_run (fuel k : Nat) :
    enterExport image canonical [k] (fuel+7) = sized k 32 (.result k) := by
  exact single_run fuel (locals [k])

theorem callback_run (fuel a w i : Nat) :
    frames image (fuel+10) [] callback [] (locals [a,w,i]) =
      sized w 32 (.request pushFn [a,w] Trace.result) := by
  refine Eq.trans (b := (frames image (fuel+7) [] single [] (locals [w])).continueWith
    (fun y => frames image (fuel+7) [] [(16,2)] [y,a] (locals [a,w,i]))) ?_ ?_
  · rfl
  rw [single_run,sized,sized,Trace.continueWith]
  apply congrArg (Trace.request lengthFn [w])
  funext n
  change (if n = pack 32 then Trace.result w else .trap).continueWith _ = _
  split <;> rfl

def advance (l : Locals) (w a : Nat) :=
  update (update (update l 5 w) 2 a) 3 ((l 3 + 2^32) % 2^64)

theorem back_run (fuel : Nat) (l : Locals) (a : Nat) :
    frames image (fuel+6) labels back [a] l =
      loop fuel (update (update l 2 a) 3 ((l 3 + 2^32) % 2^64)) := by rfl

theorem local_run (fuel : Nat) (l : Locals) (w : Nat) :
    frames image (fuel+3) labels calls [l 2] (update l 5 w) =
      (frames image fuel [] callback [] (locals [l 2,w,l 3])).continueWith
        (fun a => frames image fuel labels back [a] (update l 5 w)) := by rfl

theorem calls_run (fuel : Nat) (l : Locals) (w : Nat) :
    frames image (fuel+13) labels calls [l 2] (update l 5 w) =
      sized w 32 (.request pushFn [l 2,w] fun a => loop (fuel+4) (advance l w a)) := by
  rw [local_run (fuel+10),callback_run,sized,sized,Trace.continueWith]
  apply congrArg (Trace.request lengthFn [w])
  funext n
  split <;> simp only [Trace.continueWith,back_run (fuel+4)]
  rfl

theorem item_run (fuel : Nat) (l : Locals) (tail : Ops) :
    frames image (fuel+5) labels ([(32,2),(32,1),(32,3),(16,5),(34,5)] ++ tail) [] l =
      .request getItem [l 1,l 3] fun w =>
        frames image fuel labels tail [w,l 2] (update l 5 w) := by rfl

theorem fetch_run (fuel : Nat) (l : Locals) :
    frames image (fuel+22) labels fetch [] l =
      .request getItem [l 1,l 3] fun w =>
        sized w 32 (sized w 32 (.request pushFn [l 2,w] fun a =>
          loop (fuel+4) (advance l w a))) := by
  rw [fetch,item_run (fuel+17)]
  simp only [width_run image rfl (fuel+12),calls_run]

theorem test_run (fuel : Nat) (l : Locals) :
    loop (fuel+4) l = if (if l 3 ≥ l 4 then 1 else 0 : Nat) = 0 then
      frames image fuel labels fetch [] l else frames image fuel [] [(32,2)] [] l := by rfl

def fold (v : Nat) : Nat → Nat → Nat → Trace
  | 0, _, a => .result a
  | n+1, i, a => .request getItem [v,pack i] fun w =>
      sized w 32 (sized w 32 (.request pushFn [a,w] fun b => fold v n (i+1) b))

-- The callback may issue further requests before resuming the caller.
theorem walk (exec : Nat → Locals → Trace) (model : Nat → Nat → Nat → Nat → Trace)
    (step : Nat → Nat → Nat → (Nat → Nat → Trace) → Trace)
    (finish : Nat → Nat)
    (stop : ∀ f l, l 3 ≥ l 4 → exec (f+6) l = .result (finish (l 2)))
    (more : ∀ f l, ¬l 3 ≥ l 4 → exec (f+28) l =
      step (l 1) (l 3) (l 2) (fun w b => exec (f+6) (advance l w b)))
    (nil : ∀ v i a, model v 0 i a = .result (finish a))
    (cons : ∀ v n i a, model v (n+1) i a =
      step v (pack i) a (fun _ b => model v n (i+1) b))
    (fuel n i bound v a : Nat) (l : Locals) (len : i+n = bound)
    (valid : bound < 2^32) (input : l 1 = v) (acc : l 2 = a)
    (idx : l 3 = pack i) (limit : l 4 = pack bound) :
    exec (fuel+n*22+6) l = model v n i a := by
  induction n generalizing i a l with
  | zero =>
    have ge : l 3 ≥ l 4 := by rw [idx,limit]; unfold pack; omega
    rw [stop _ _ ge,nil,acc]
  | succ n ih =>
    have lt : ¬l 3 ≥ l 4 := by rw [idx,limit]; unfold pack; omega
    have inc : (l 3 + 2^32) % 2^64 = pack (i+1) := by
      rw [idx]; unfold pack
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [show fuel+(n+1)*22+6 = fuel+n*22+28 by omega,more _ _ lt,cons]
    have next (w b : Nat) : exec (fuel+n*22+6) (advance l w b) = model v n (i+1) b := by
      apply ih (i+1) b (advance l w b) (by omega)
      · simp [advance,update,input]
      · simp [advance,update]
      · simp only [advance,update,↓reduceIte,inc]
      · simp [advance,update,limit]
    simp only [next,input,acc,idx]

theorem loop_run (fuel n i bound v a : Nat) (l : Locals) (len : i+n = bound)
    (valid : bound < 2^32) (input : l 1 = v) (acc : l 2 = a)
    (idx : l 3 = pack i) (limit : l 4 = pack bound) :
    loop (fuel+n*22+6) l = fold v n i a := by
  refine walk loop fold (fun x j y k => .request getItem [x,j] fun w =>
    sized w 32 (sized w 32 (.request pushFn [y,w] (k w)))) id ?_ ?_ (by intros; rfl)
    (by intros; rfl) fuel n i bound v a l len valid input acc idx limit
  · intro f l ge
    rw [test_run (f+2),ite_eq_right (by simp [ge])]
    rfl
  · intro f l lt
    rw [test_run (f+24),ite_eq_left (by simp [lt]),fetch_run (f+2)]

def initial (v a bound : Nat) :=
  update (update (update (update (locals [v]) 1 v) 2 a) 4 bound) 3 (pack 0)

theorem counted (fuel n v a : Nat) (bound : n < 2^32) :
    loop (fuel+n*22+6) (initial v a (pack n)) = fold v n 0 a :=
  loop_run fuel n 0 n v a (initial v a (pack n)) (by omega) bound rfl rfl rfl rfl

theorem start (fuel v : Nat) :
    enterExport image batch [v] (fuel+17) =
      if v &&& 255 = 75 then .request vectorFn [] fun a =>
        .request countFn [v] fun bound => loop fuel (initial v a bound)
      else .trap := by
  refine Eq.trans (b := frames image (fuel+17) [] batchOps [] (locals [v])) ?_ ?_
  · rfl
  rw [batchOps,guard_run _ (fuel+10)]
  rfl

theorem fold_terminates (reply : Import → List Nat → Nat → Prop) (v n i a : Nat) :
    Terminates reply (fold v n i a) := by
  induction n generalizing i a with
  | zero => exact .result
  | succ n ih =>
    rw [fold]
    unfold sized
    repeat' first | exact .trap | apply ih | apply Terminates.request; intro w _ | split

def replies (n : Nat) (fn : Import) (_ : List Nat) (w : Nat) := fn = countFn → w = pack n

theorem batch_terminates (fuel v n : Nat) (bound : n < 2^32) :
    Terminates (replies n) (enterExport image batch [v] (fuel+n*22+23)) := by
  rw [start (fuel+n*22+6)]
  split
  · apply Terminates.request
    intro a _
    apply Terminates.request
    intro w hw
    rw [hw rfl,counted fuel n v a bound]
    exact fold_terminates _ _ _ _ _
  · exact .trap
end WasmVectorFold
