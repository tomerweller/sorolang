import WasmVectorFold
import WasmDelegates
namespace AddressFrames
open WasmExecution WasmDecode WasmByteRequests
open WasmVectorFold (locals countFn getItem guard_run)
open WasmExpr (pack shortSymbol)
open WasmDelegates (names addressCheck)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

inductive Pass where
  | store | member | grant
  deriving DecidableEq
def base : Pass → Nat | .store => 1 | .member => 4 | .grant => 10
def index : Pass → Nat | .store => 11 | .member => 12 | .grant => 13
def failFn : Import := ([120],[53],1)
def grantFn : Import := ([97],[97],1)
def fetchFn : Import := ([97],[57],0)
def imports := [countFn,getItem,vectorFn,pushFn,putFn,hasFn,failFn,grantFn,lengthFn,fetchFn]
def ctor : Bytes := [95,95,99,111,110,115,116,114,117,99,116,111,114]
def auth : Bytes := [95,95,99,104,101,99,107,95,97,117,116,104]
def key := shortSymbol "Signer"
def spec := WasmDelegates.spec ⟨"Signer",(names "signers",names "_signature_payload",
  names "_signatures",names "_auth_contexts"),[(names "InsufficientDelegates",2),
    (names "UnknownDelegate",1)]⟩
def done : Ops := [(26,0),(66,2)]
def cellOps : Ops := [(16,2),(66,key),(16,3),(32,1),(16,3)]
def callback : Pass → Ops
  | .store => cellOps ++ [(66,2),(66,1),(16,4)] ++ done
  | .member => cellOps ++ [(34,3),(66,1),(16,5),(80,0),(4,64),(66,4294967299),(16,6),
      (0,0),(11,0),(66,2)]
  | .grant => [(32,1),(16,7)] ++ done
def back (i : Nat) : Ops := [(33,i+1),(32,i+2),(66,2^32),(124,0),(33,i+2),(12,0)]
def calls (p : Pass) : Ops := [(32,base p+4),(32,base p+2),(16,index p)] ++ back (base p)
def item (i : Nat) : Ops := [(32,i+1),(32,i),(32,i+2),(16,1),(34,i+4)]
def body (p : Pass) : Ops := item (base p) ++ (addressCheck ++ calls p)
def iteration (p : Pass) : Ops := [(32,base p+2),(32,base p+3),(90,0),(13,1)] ++ body p
def inner (p : Pass) : Ops := [(3,64)] ++ iteration p ++ [(11,0)]
def setup (p : Pass) (src : Nat) (seed : Instruction) (tail : Ops) : Ops :=
  let i := base p
  [(32,src),(33,i),seed,(33,i+1),(32,i),(16,0),(33,i+3),(66,4),(33,i+2),(2,64)] ++
    inner p ++ [(11,0)] ++ tail
def tailOps : Pass → Ops
  | .store => [(32,2)] ++ done
  | .grant => [(32,11)] ++ done
  | .member => [(32,5),(33,9)] ++ setup .grant 3 (32,9) ([(32,11)] ++ done)
def initOps := tagOps 0 75 ++ setup .store 0 (66,2) (tailOps .store)
def passes := setup .member 3 (66,2) (tailOps .member)
def nonempty : Ops := [(66,4),(86,0),(69,0),(4,64),(66,8589934595),(16,6),(0,0),(11,0)] ++ passes
def fetchOps : Ops := [(16,9),(34,3),(16,0)] ++ nonempty
def unitOps : Ops := [(32,1),(66,2),(82,0),(4,64),(0,0),(11,0)]
def authOps : Ops := [(32,0),(16,8),(66,pack 32),(82,0),(4,64),(0,0),(11,0)] ++
  (unitOps ++ (tagOps 2 75 ++ fetchOps))
def image : Module := ⟨imports,[1,3,3,3,3],[(ctor,10),(auth,14)],
  [(5,initOps ++ [(11,0)]),(0,callback .store ++ [(11,0)]),
   (1,callback .member ++ [(11,0)]),(0,callback .grant ++ [(11,0)]),(12,authOps ++ [(11,0)])]⟩
def labels (p : Pass) : List Label := [⟨true,iteration p,[]⟩,⟨false,inner p,tailOps p⟩]
def loop (p : Pass) (f : Nat) (l : Locals) := frames image f (labels p) (iteration p) [] l
def reject (n : Nat) : Trace := .request failFn [n*2^32+3] fun _ => .trap
def cell (w : Nat) (next : Nat → Trace) : Trace :=
  .request vectorFn [] fun a => .request pushFn [a,key] fun b => .request pushFn [b,w] next
def action (p : Pass) (w : Nat) (next : Trace) : Trace :=
  match p with
  | .store => cell w fun k => .request putFn [k,2,1] fun _ => next
  | .member => cell w fun k => .request hasFn [k,1] fun found =>
      if found = 0 then reject 1 else next
  | .grant => .request grantFn [w] fun _ => next

theorem callback_run (p : Pass) (f a w j : Nat) :
    frames image (f+16) [] (callback p) [] (locals [a,w,j]) = action p w (.result 2) := by
  cases p with
  | store | grant => rfl
  | member =>
    unfold action cell
    refine Eq.trans (b := Trace.request vectorFn [] fun a => .request pushFn [a,key] fun b =>
      .request pushFn [b,w] fun k => .request hasFn [k,1] fun r =>
        if (if r = 0 then 1 else 0 : Nat) = 0 then .result 2 else reject 1) ?_ ?_
    · rfl
    iterate 4 (apply congrArg (Trace.request _ _); funext r)
    by_cases h : r = 0 <;> simp [h]

theorem resume (p : Pass) (w : Nat) (k : Nat → Trace) :
    (action p w (.result 2)).continueWith k = action p w (k 2) := by
  cases p with
  | store | grant => rfl
  | member =>
    simp only [action,cell,Trace.continueWith]
    iterate 4 (apply congrArg (Trace.request _ _); funext r)
    split <;> rfl

def advance (i : Nat) (l : Locals) (w : Nat) :=
  update (update (update l (i+4) w) (i+1) 2) (i+2) ((l (i+2)+2^32)%2^64)

theorem back_run (p : Pass) (f a : Nat) (l : Locals) :
    frames image (f+6) (labels p) (back (base p)) [a] l =
      loop p f (update (update l (base p+1) a) (base p+2) ((l (base p+2)+2^32)%2^64)) := by
  cases p <;> rfl

theorem local_run (p : Pass) (f w : Nat) (l : Locals) :
    frames image (f+3) (labels p) (calls p) [l (base p+1)] (update l (base p+4) w) =
      (frames image f [] (callback p) [] (locals [l (base p+1),w,l (base p+2)])).continueWith
        (fun a => frames image f (labels p) (back (base p)) [a] (update l (base p+4) w)) := by
  cases p <;> rfl

theorem calls_run (p : Pass) (f w : Nat) (l : Locals) :
    frames image (f+19) (labels p) (calls p) [l (base p+1)] (update l (base p+4) w) =
      action p w (loop p (f+10) (advance (base p) l w)) := by
  rw [local_run p (f+16),callback_run,resume,back_run p (f+10)]
  simp only [advance,update,show base p+2 ≠ base p+4 by omega,↓reduceIte]

theorem item_run (f i : Nat) (ls : List Label) (l : Locals) (tail : Ops) :
    frames image (f+5) ls (item i ++ tail) [] l = .request getItem [l i,l (i+2)] fun w =>
      frames image f ls tail [w,l (i+1)] (update l (i+4) w) := by rfl

theorem tag_run (f w a : Nat) (ls : List Label) (tail : Ops) (l : Locals) :
    frames image (f+6) ls (addressCheck ++ tail) [w,a] l =
      if w &&& 255 = 77 then frames image (f+1) ls tail [a] l else .trap := by
  refine Eq.trans (b := if (if w &&& 255 = 77 then 0 else 1 : Nat) = 0 then
    frames image (f+1) ls tail [a] l else .trap) ?_ ?_
  · rfl
  by_cases h : w &&& 255 = 77 <;> simp [h]

theorem body_run (p : Pass) (f : Nat) (l : Locals) :
    frames image (f+29) (labels p) (body p) [] l =
      .request getItem [l (base p),l (base p+2)] fun w =>
        if w &&& 255 = 77 then action p w (loop p (f+10) (advance (base p) l w)) else .trap := by
  rw [body,item_run (f+24)]
  simp only [tag_run (f+18),calls_run]

theorem test_run (p : Pass) (f : Nat) (l : Locals) :
    loop p (f+4) l = if (if l (base p+2) ≥ l (base p+3) then 1 else 0 : Nat) = 0 then
      frames image f (labels p) (body p) [] l else frames image f [] (tailOps p) [] l := by rfl

def fold (p : Pass) (v : Nat) (next : Trace) : Nat → Nat → Trace
  | 0,_ => next
  | n+1,i => .request getItem [v,pack i] fun w =>
      if w &&& 255 = 77 then action p w (fold p v next n (i+1)) else .trap

-- The verification pass keeps the delegated vector live in local 3 for
-- the subsequent authorization pass. Its accumulator is always unit.
def live (p : Pass) (v : Nat) (l : Locals) := p = .member → l 3 = v

-- Specialize just the count requests on the one immutable vector. Other
-- calls keep their full continuations, including all unsuccessful replies.
def fixed (v n : Nat) : Trace → Trace
  | .request fn args k =>
    if fn = countFn ∧ args = [v] then fixed v n (k (pack n))
    else .request fn args fun w => fixed v n (k w)
  | .result w => .result w
  | .trap => .trap
  | .exhausted => .exhausted
  | .invalid => .invalid

theorem other (v n : Nat) {fn : Import} (ne : fn ≠ countFn) (args : List Nat) (k : Nat → Trace) :
    fixed v n (.request fn args k) = .request fn args (fun w => fixed v n (k w)) := by
  rw [fixed,ite_eq_right (fun h => ne h.1)]

theorem fixed_action (p : Pass) (w v n : Nat) (next : Trace) :
    fixed v n (action p w next) = action p w (fixed v n next) := by
  cases p <;> simp only [action,cell,other v n (show vectorFn ≠ countFn by decide),
    other v n (show pushFn ≠ countFn by decide),other v n (show putFn ≠ countFn by decide),
    other v n (show hasFn ≠ countFn by decide),other v n (show grantFn ≠ countFn by decide)]
  iterate 4 (apply congrArg (Trace.request _ _); funext r)
  split
  · rw [reject,other v n (by decide)]
    rfl
  · rfl

theorem walk (p : Pass) (v f : Nat) (next : Trace)
    (size : Nat)
    (exit : ∀ l : Locals, live p v l → l (base p+1) = 2 →
      fixed v size (frames image (f+8) [] (tailOps p) [] l) = next)
    (n i : Nat) (l : Locals) (bound : i+n < 2^32) (keep : live p v l)
    (input : l (base p) = v) (acc : l (base p+1) = 2)
    (idx : l (base p+2) = pack i) (limit : l (base p+3) = pack (i+n)) :
    fixed v size (loop p (f+n*23+12) l) = fold p v next n i := by
  induction n generalizing i l with
  | zero =>
    have ge : l (base p+2) ≥ l (base p+3) := by rw [idx,limit]; exact Nat.le_refl _
    rw [test_run p (f+8),ite_eq_right (by simp [ge]),exit l keep acc,fold]
  | succ n ih =>
    have lt : ¬l (base p+2) ≥ l (base p+3) := by rw [idx,limit]; unfold pack; omega
    have inc := (WasmDelegates.cursor i (i+(n+1)) (by omega) bound).2
    rw [show f+(n+1)*23+12 = f+n*23+35 by omega,test_run p (f+n*23+31),
      ite_eq_left (by simp [lt]),body_run p (f+n*23+2),fold]
    have nextStep (w : Nat) : fixed v size (loop p (f+n*23+2+10) (advance (base p) l w)) =
        fold p v next n (i+1) := by
      apply ih (i+1) _ (by omega)
      · intro eq
        subst p
        simpa [advance,update,base] using keep rfl
      · simp [advance,update,input]
      · simp [advance,update]
      · simp [advance,update,idx,inc]
      · simp [advance,update,limit,show i+1+n = i+(n+1) by omega]
    rw [fixed,ite_eq_right (fun h => (show getItem ≠ countFn by decide) h.1)]
    rw [input,idx]
    apply congrArg (Trace.request _ _)
    funext w
    split
    · rw [fixed_action,nextStep]
    · rfl

def initial (i : Nat) (l : Locals) (v a n : Nat) :=
  update (update (update (update l i v) (i+1) a) (i+3) n) (i+2) (pack 0)

theorem begin_store (f : Nat) (l : Locals) :
    frames image (f+11) [] (setup .store 0 (66,2) (tailOps .store)) [] l =
      .request countFn [l 0] fun n => loop .store f (initial 1 l (l 0) 2 n) := by rfl
theorem begin_grant (f : Nat) (l : Locals) :
    frames image (f+13) [] (tailOps .member) [] l =
      .request countFn [l 3] fun n => loop .grant f (initial 10 (update l 9 (l 5)) (l 3) (l 5) n) := by rfl
theorem begin_member (f : Nat) (l : Locals) :
    frames image (f+11) [] passes [] l =
      .request countFn [l 3] fun n => loop .member f (initial 4 l (l 3) 2 n) := by rfl

theorem single (p : Pass) (last : p ≠ .member) (f n v : Nat) (l : Locals)
    (bound : n < 2^32) :
    fixed v n (loop p (f+n*23+12) (initial (base p) l v 2 (pack n))) = fold p v (.result 2) n 0 := by
  apply walk p v f _ n _ n 0
  · simpa using bound
  · exact fun h => False.elim (last h)
  · simp [initial,update]
  · simp [initial,update]
  · simp [initial,update]
  · simp [initial,update]
  · intro l _ _
    cases p with
    | member => contradiction
    | store | grant => rfl

theorem count_fixed (v n : Nat) (k : Nat → Trace) :
    fixed v n (.request countFn [v] k) = fixed v n (k (pack n)) := by
  rw [fixed,ite_eq_left ⟨rfl,rfl⟩]

theorem both (f n v : Nat) (l : Locals) (saved : l 3 = v) (bound : n < 2^32) :
    fixed v n (loop .member (f+n*23+17+n*23+12) (initial 4 l v 2 (pack n))) =
      fold .member v (fold .grant v (.result 2) n 0) n 0 := by
  apply walk .member v (f+n*23+17) _ n _ n 0
  · simpa using bound
  · intro _; exact saved
  · rfl
  · rfl
  · rfl
  · rw [Nat.zero_add]; rfl
  · intro l keep acc
    have a : l 5 = 2 := acc
    rw [begin_grant (f+n*23+12),keep rfl,a,count_fixed]
    exact single .grant (by decide) f n v _ bound

theorem init_run (f v n : Nat) (tag : v &&& 255 = 75) (bound : n < 2^32) :
    fixed v n (enterExport image ctor [v] (f+n*23+29)) = fold .store v (.result 2) n 0 := by
  have entry : enterExport image ctor [v] (f+n*23+29) =
      frames image (f+n*23+29) [] initOps [] (locals [v]) := rfl
  rw [entry,initOps,guard_run _ (f+n*23+22),show locals [v] 0 = v from rfl,
    ite_eq_left tag,begin_store (f+n*23+12),show locals [v] 0 = v from rfl]
  rw [count_fixed]
  exact single .store (by decide) f n v (locals [v]) bound

theorem nonempty_run (f r : Nat) (l : Locals) :
    frames image (f+7) [] nonempty [r] l =
      if r > 4 then frames image (f+3) [] passes [] l else reject 2 := by
  refine Eq.trans (b := if (if (if r > 4 then 1 else 0 : Nat) = 0 then 1 else 0 : Nat) = 0 then
    frames image (f+3) [] passes [] l else reject 2) ?_ ?_
  · rfl
  by_cases h : r > 4 <;> simp [h]

def remaining (f v : Nat) (l : Locals) : Trace :=
  .request countFn [v] fun r => frames image (f+4) [] nonempty [r] (update l 3 v)

theorem fetch_run (f : Nat) (l : Locals) :
    frames image (f+7) [] fetchOps [] l = .request fetchFn [] fun v => remaining f v l := by rfl

theorem unit_run (f : Nat) (l : Locals) (tail : Ops) :
    frames image (f+5) [] (unitOps ++ tail) [] l =
      if l 1 = 2 then frames image (f+1) [] tail [] l else .trap := by
  refine Eq.trans (b := if (if l 1 = 2 then 0 else 1 : Nat) = 0 then
    frames image (f+1) [] tail [] l else .trap) ?_ ?_
  · rfl
  by_cases h : l 1 = 2 <;> simp [h]

theorem payload_run (f : Nat) (l : Locals) (tail : Ops) :
    frames image (f+6) [] ([(32,0),(16,8),(66,pack 32),(82,0),(4,64),(0,0),(11,0)] ++ tail) [] l =
      sized (l 0) 32 (frames image (f+1) [] tail [] l) := by
  refine Eq.trans (b := Trace.request lengthFn [l 0] fun r =>
    if (if r = pack 32 then 0 else 1 : Nat) = 0 then frames image (f+1) [] tail [] l else .trap) ?_ ?_
  · rfl
  apply congrArg (Trace.request lengthFn [l 0])
  funext r
  by_cases h : r = pack 32 <;> simp [h]

theorem auth_run (f p ctx : Nat) (tag : ctx &&& 255 = 75) :
    enterExport image auth [p,2,ctx] (f+22) =
      sized p 32 (.request fetchFn [] fun v => remaining f v (locals [p,2,ctx])) := by
  have entry : enterExport image auth [p,2,ctx] (f+22) =
      frames image (f+22) [] authOps [] (locals [p,2,ctx]) := rfl
  rw [entry,authOps,payload_run (f+16),unit_run (f+12),ite_eq_left (by rfl),
    guard_run _ (f+6),ite_eq_left (show locals [p,2,ctx] 2 &&& 255 = 75 from tag),fetch_run]
  rfl

def result (v n : Nat) :=
  if n > 0 then fold .member v (fold .grant v (.result 2) n 0) n 0 else reject 2
def budget (f n : Nat) := f+n*23+17+n*23+23
theorem remaining_run (f v n : Nat) (l : Locals) (bound : n < 2^32) :
    fixed v n (remaining (budget f n) v l) = result v n := by
  rw [remaining,count_fixed,budget,nonempty_run (f+n*23+17+n*23+20),result]
  simp only [show pack n > 4 ↔ n > 0 by unfold pack; omega]
  split
  · rw [begin_member (f+n*23+17+n*23+12),show update l 3 v 3 = v by rfl,count_fixed]
    exact both f n v (update l 3 v) rfl bound
  · rw [reject,other v n (by decide)]
    rfl

def replies (v n : Nat) (fn : Import) (args : List Nat) (w : Nat) :=
  (fn = countFn ∧ args = [v] → w = pack n) ∧ (fn = fetchFn → w = v)

theorem restore (v n : Nat) (t : Trace)
    (ok : Terminates (fun _ _ _ => True) (fixed v n t)) : Terminates (replies v n) t := by
  induction t with
  | result => exact .result
  | trap => exact .trap
  | invalid | exhausted => cases ok
  | request fn args k ih =>
    apply Terminates.request
    intro w hw
    apply ih
    rw [fixed] at ok
    split at ok
    · rename_i eq
      rw [hw.1 eq]
      exact ok
    · cases ok with | request h => exact h w trivial

theorem fold_done (p : Pass) (v n i : Nat) (next : Trace)
    (ok : Terminates (fun _ _ _ => True) next) :
    Terminates (fun _ _ _ => True) (fold p v next n i) := by
  induction n generalizing i with
  | zero => exact ok
  | succ n ih =>
    rw [fold]
    apply Terminates.request
    intro w _
    split
    · cases p <;> simp only [action,cell,reject]
      repeat' first | exact .trap | apply ih | apply Terminates.request; intro r _ | split
    · exact .trap

theorem init_done (f v n : Nat) (tag : v &&& 255 = 75) (bound : n < 2^32) :
    Terminates (replies v n) (enterExport image ctor [v] (f+n*23+29)) := by
  apply restore
  rw [init_run f v n tag bound]
  exact fold_done _ _ _ _ _ .result

theorem auth_done (f v n p ctx : Nat) (tag : ctx &&& 255 = 75) (bound : n < 2^32) :
    Terminates (replies v n) (enterExport image auth [p,2,ctx] (budget f n+22)) := by
  rw [auth_run _ _ _ tag,sized]
  apply Terminates.request
  intro r _
  split
  · apply Terminates.request
    intro w hw
    rw [hw.2 rfl]
    apply restore
    rw [remaining_run f v n _ bound,result]
    split
    · exact fold_done _ _ _ _ _ (fold_done _ _ _ _ _ .result)
    · exact .request fun _ _ => .trap
  · exact .trap
end AddressFrames
