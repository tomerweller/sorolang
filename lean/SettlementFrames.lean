import WasmFrames
import WasmSettlement
import WasmByteRequests
namespace SettlementFrames
open WasmExecution WasmDecode WasmByteRequests
open WasmExpr (shortSymbol)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def compareFn : Import := ([120],[48],2)
def failFn : Import := ([120],[53],1)
def authFn : Import := ([97],[95],2)
def selfFn : Import := ([120],[55],0)
def callFn : Import := ([100],[95],3)
def subFn : Import := ([105],[119],2)
def hi : Import := ([105],[56],1)
def lo : Import := ([105],[55],1)
def join4 : Import := ([105],[103],4)
def limb1 : Import := ([105],[108],1)
def limb3 : Import := ([105],[106],1)
def limb2 : Import := ([105],[107],1)
def limb0 : Import := ([105],[109],1)
def join2 : Import := ([105],[54],2)
def imports := [compareFn,failFn,vectorFn,pushFn,authFn,selfFn,callFn,subFn,hi,lo,join4,
  limb1,limb3,limb2,limb0,join2]
def name : Bytes := [115,119,97,112]
def spec := WasmSettlement.spec ⟨name,
  ["a","b","token_a","token_b","amount_a","min_b_for_a","amount_b","min_a_for_b"].map
    (fun s => s.toUTF8.toList),[("TooLittleA".toUTF8.toList,2),("TooLittleB".toUTF8.toList,1)],
  "transfer"⟩
def method := shortSymbol "transfer"
def wideOps : Ops := [(32,0),(34,1),(66,255),(131,0),(66,11),(81,0),(4,126),
  (32,1),(66,2),(124,0),(5,0),(32,1),(16,8),(34,2),(66,63),(135,0),(32,2),(66,63),
  (135,0),(32,2),(32,1),(16,9),(16,10),(11,0)]
def checkHigh (j : Nat) : Ops :=
  [(32,1),(16,j),(32,2),(66,63),(135,0),(82,0),(4,64),(0,0),(11,0)]
def narrowOps : Ops := [(32,0),(34,1),(66,255),(131,0),(66,13),(81,0),(4,126),
  (32,1),(66,2),(125,0),(5,0),(32,1),(16,11),(33,2)] ++ checkHigh 12 ++ checkHigh 13 ++
  [(32,2),(32,1),(16,14),(16,15),(11,0)]
def refund : Ops := [(32,3),(16,18),(32,4),(16,18),(16,7),(16,19)]
def sendOps := WasmSettlement.transfer "transfer"
def settleOps := sendOps 5 (32,1) (16,5) [(32,3)] ++
  (sendOps 6 (16,5) (32,2) [(32,4)] ++
  (sendOps 7 (16,5) (32,1) refund ++ [(66,2)]))
def minimum (i a b e : Nat) : Ops :=
  [(32,a),(32,b),(33,i+1),(34,i),(32,i+1),(132,0),(66,64),(131,0),(80,0),
   (4,127),(32,i),(32,i+1),(89,0),(5,0),(32,i),(32,i+1),(16,0),(66,0),(89,0),
   (11,0),(69,0),(4,64),(66,e*2^32+3),(16,1),(0,0),(11,0)]
def leg (a b c x y : Nat) : Ops := [(32,a),(32,b),(32,c),(32,x),(32,y),(16,17),(26,0)]
def legs := leg 2 0 1 4 7 ++ (leg 3 1 0 6 5 ++ [(66,2)])
def scopes := WasmSettlement.scope 0 [2,3,4,5] ++ (WasmSettlement.scope 1 [3,2,6,7] ++ legs)
def checks := minimum 12 6 5 1 ++ (minimum 14 4 7 2 ++ scopes)
def entryOps := (List.range 8).flatMap WasmSettlement.argGuard ++ checks
def image : Module := ⟨imports,[8,5,1,1],[(name,16)],[(8,entryOps ++ [(11,0)]),
  (3,settleOps ++ [(11,0)]),(2,wideOps ++ [(11,0)]),(2,narrowOps ++ [(11,0)])]⟩
def locals (args : List Nat) : Locals := fun i => args[i]?.getD 0
def run (f : Nat) := frames image f []

def sign (w : Nat) := shrSigned64 w 63
def widen (x : Nat) (k : Nat → Trace) : Trace :=
  if x &&& 255 = 11 then k ((x+2)%2^64) else
  .request hi [x] fun h => .request lo [x] fun l => .request join4 [sign h,sign h,h,l] k
def narrow (x : Nat) (k : Nat → Trace) : Trace :=
  if x &&& 255 = 13 then k (sub64 x 2) else
  .request limb1 [x] fun h => .request limb3 [x] fun a =>
  if a = sign h then .request limb2 [x] fun b =>
    if b = sign h then .request limb0 [x] fun l => .request join2 [h,l] k else .trap
  else .trap
def changeDue (x y : Nat) (k : Nat → Trace) : Trace :=
  widen x fun a => widen y fun b => .request subFn [a,b] fun d => narrow d k

theorem wide_run (f x : Nat) (k : Nat → Trace) :
    (run (f+32) wideOps [] (locals [x])).continueWith k = widen x k := by
  refine Eq.trans (b := (if (if x &&& 255 = 11 then 1 else 0 : Nat) = 0 then
    Trace.request hi [x] fun h => .request lo [x] fun l =>
      .request join4 [sign h,sign h,h,l] Trace.result
    else .result ((x+2)%2^64)).continueWith k) ?_ ?_
  · rfl
  by_cases h : x &&& 255 = 11 <;> simp [widen,h,Trace.continueWith]

theorem narrow_run (f x : Nat) (k : Nat → Trace) :
    (run (f+32) narrowOps [] (locals [x])).continueWith k = narrow x k := by
  refine Eq.trans (b := (if (if x &&& 255 = 13 then 1 else 0 : Nat) = 0 then
    Trace.request limb1 [x] fun h => .request limb3 [x] fun a =>
      if (if a = sign h then 0 else 1 : Nat) = 0 then .request limb2 [x] fun b =>
        if (if b = sign h then 0 else 1 : Nat) = 0 then
          .request limb0 [x] fun l => .request join2 [h,l] Trace.result else .trap
      else .trap
    else .result (sub64 x 2)).continueWith k) ?_ ?_
  · rfl
  by_cases small : x &&& 255 = 13
  · simp [small,narrow,Trace.continueWith]
  simp only [small,↓reduceIte,narrow,Trace.continueWith]
  iterate 2 (apply congrArg (Trace.request _ _); funext a)
  rename_i h
  by_cases top : a = sign h
  · simp only [top,↓reduceIte,Trace.continueWith]
    apply congrArg (Trace.request _ _)
    funext b
    by_cases mid : b = sign h <;> simp [mid,Trace.continueWith]
  · simp [top,Trace.continueWith]

theorem call_wide (f i : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    run (f+2) ((32,i)::(16,18)::tail) s l =
      (run f wideOps [] (locals [l i])).continueWith (fun a => run f tail (a::s) l) := by rfl
theorem call_narrow (f a b : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    run (f+2) ((16,7)::(16,19)::tail) (b::a::s) l =
      .request subFn [a,b] fun d =>
        (run f narrowOps [] (locals [d])).continueWith (fun w => run f tail (w::s) l) := by rfl

theorem refund_run (f : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    run (f+38) (refund ++ tail) s l =
      changeDue (l 3) (l 4) (fun w => run (f+32) tail (w::s) l) := by
  simp only [refund,List.cons_append,List.nil_append,call_wide (f+36),call_wide (f+34),
    call_narrow (f+32),wide_run (f+4),wide_run (f+2),narrow_run,changeDue]

def finish (j : Nat) : Ops :=
  [(16,3),(16,6),(34,j),(66,2),(82,0),(4,64),(0,0),(11,0),(32,j),(26,0)]
def dispatch (asset vec amount : Nat) (next : Trace) : Trace :=
  .request pushFn [vec,amount] fun args => .request callFn [asset,method,args] fun r =>
    if r = 2 then next else .trap
def deposit (asset seller amount : Nat) (next : Trace) : Trace :=
  .request vectorFn [] fun v => .request pushFn [v,seller] fun vs =>
    .request selfFn [] fun me => .request pushFn [vs,me] fun args => dispatch asset args amount next
def pay (recipient : Nat) (k : Nat → Trace) : Trace :=
  .request vectorFn [] fun v => .request selfFn [] fun me =>
    .request pushFn [v,me] fun vs => .request pushFn [vs,recipient] k
def settle (asset seller buyer x y : Nat) (next : Trace) :=
  deposit asset seller x (pay buyer fun args => dispatch asset args y
    (pay seller fun back => changeDue x y fun z => dispatch asset back z next))

theorem finish_run (f j asset vec amount : Nat) (tail : Ops) (l : Locals) :
    run (f+9) (finish j ++ tail) [amount,vec,method,asset] l =
      dispatch asset vec amount (run (f+1) tail [] (update l j 2)) := by
  refine Eq.trans (b := Trace.request pushFn [vec,amount] fun args =>
    .request callFn [asset,method,args] fun r =>
      if (if r = 2 then 0 else 1 : Nat) = 0 then run (f+1) tail [] (update l j r) else .trap) ?_ ?_
  · rfl
  unfold dispatch
  iterate 2 (apply congrArg (Trace.request _ _); funext r)
  by_cases h : r = 2 <;> simp [h]

def outOps (j : Nat) : Ops := [(32,0),(66,method),(16,2),(16,5),(16,3),(32,j),(16,3)]
theorem pay_run (f j : Nat) (tail : Ops) (l : Locals) :
    run (f+7) (outOps j ++ tail) [] l =
      pay (l j) fun args => run f tail [args,method,l 0] l := by rfl

def inOps : Ops := [(32,0),(66,method),(16,2),(32,1),(16,3),(16,5),(16,3),(32,3)]
theorem in_run (f : Nat) (tail : Ops) (l : Locals) :
    run (f+8) (inOps ++ tail) [] l =
      .request vectorFn [] fun v => .request pushFn [v,l 1] fun vs =>
      .request selfFn [] fun me => .request pushFn [vs,me] fun args =>
        run f tail [l 3,args,method,l 0] l := by rfl
theorem deposit_run (f : Nat) (tail : Ops) (l : Locals) :
    run (f+17) (sendOps 5 (32,1) (16,5) [(32,3)] ++ tail) [] l =
      deposit (l 0) (l 1) (l 3) (run (f+1) tail [] (update l 5 2)) := by
  have eq : sendOps 5 (32,1) (16,5) [(32,3)] ++ tail = inOps ++ (finish 5 ++ tail) := rfl
  rw [eq,in_run (f+9)]
  simp only [finish_run,deposit]

theorem read_run (f i : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    run (f+1) ((32,i)::tail) s l = run f tail (l i::s) l := rfl
theorem payment_run (f : Nat) (tail : Ops) (l : Locals) :
    run (f+17) (sendOps 6 (16,5) (32,2) [(32,4)] ++ tail) [] l =
      pay (l 2) fun args => dispatch (l 0) args (l 4) (run (f+1) tail [] (update l 6 2)) := by
  have eq : sendOps 6 (16,5) (32,2) [(32,4)] ++ tail =
      outOps 2 ++ ((32,4)::(finish 6 ++ tail)) := rfl
  rw [eq,pay_run (f+10)]
  apply congrArg (pay _)
  funext args
  rw [read_run (f+9),finish_run]

theorem refund_send (f : Nat) (l : Locals) :
    run (f+55) (sendOps 7 (16,5) (32,1) refund ++ [(66,2)]) [] l =
      pay (l 1) fun args => changeDue (l 3) (l 4) fun z =>
        dispatch (l 0) args z (.result 2) := by
  have eq : sendOps 7 (16,5) (32,1) refund ++ [(66,2)] =
      outOps 1 ++ (refund ++ (finish 7 ++ [(66,2)])) := rfl
  rw [eq,pay_run (f+48)]
  simp only [refund_run (f+10),finish_run (f+33)]
  rfl

theorem resume_dispatch (asset v x : Nat) (next : Trace) (k : Nat → Trace) :
    (dispatch asset v x next).continueWith k = dispatch asset v x (next.continueWith k) := by
  simp only [dispatch,Trace.continueWith]
  iterate 2 (apply congrArg (Trace.request _ _); funext r)
  split <;> rfl
theorem resume_wide (x : Nat) (g k : Nat → Trace) :
    (widen x g).continueWith k = widen x (fun w => (g w).continueWith k) := by
  unfold widen
  split <;> rfl
theorem resume_narrow (x : Nat) (g k : Nat → Trace) :
    (narrow x g).continueWith k = narrow x (fun w => (g w).continueWith k) := by
  unfold narrow
  split
  · rfl
  simp only [Trace.continueWith]
  iterate 2 (apply congrArg (Trace.request _ _); funext r)
  split
  · rw [Trace.continueWith]
    apply congrArg (Trace.request _ _)
    funext b
    split <;> rfl
  · rfl
theorem settle_run (f t a b x y : Nat) (k : Nat → Trace) :
    (run (f+87) settleOps [] (locals [t,a,b,x,y])).continueWith k = settle t a b x y (k 2) := by
  rw [settleOps,deposit_run (f+70),payment_run (f+54),refund_send]
  simp only [settle,deposit,pay,changeDue,Trace.continueWith,resume_dispatch,resume_wide,resume_narrow]
  <;> rfl

theorem local_run (f a b c x y : Nat) (tail : Ops) (l : Locals) :
    run (f+7) (leg a b c x y ++ tail) [] l =
      (run (f+1) settleOps [] (locals [l a,l b,l c,l x,l y])).continueWith
        (fun _ => run f tail [] l) := by rfl
theorem legs_run (f : Nat) (l : Locals) :
    run (f+101) legs [] l = settle (l 2) (l 0) (l 1) (l 4) (l 7)
      (settle (l 3) (l 1) (l 0) (l 6) (l 5) (.result 2)) := by
  rw [legs,local_run (f+94),settle_run (f+8),local_run (f+87),settle_run (f+1)]
  rfl

def authorize (who a b x y : Nat) (next : Trace) : Trace :=
  .request vectorFn [] fun v => .request pushFn [v,a] fun va =>
  .request pushFn [va,b] fun vb => .request pushFn [vb,x] fun vx =>
  .request pushFn [vx,y] fun args => .request authFn [who,args] fun _ => next

theorem scope_run (f who a b x y : Nat) (tail : Ops) (l : Locals) :
    run (f+12) (WasmSettlement.scope who [a,b,x,y] ++ tail) [] l =
      authorize (l who) (l a) (l b) (l x) (l y) (run f tail [] l) := by rfl
def body (l : Locals) := authorize (l 0) (l 2) (l 3) (l 4) (l 5)
  (authorize (l 1) (l 3) (l 2) (l 6) (l 7) (settle (l 2) (l 0) (l 1) (l 4) (l 7)
    (settle (l 3) (l 1) (l 0) (l 6) (l 5) (.result 2))))
theorem scopes_run (f : Nat) (l : Locals) :
    run (f+125) scopes [] l = body l := by
  rw [scopes,scope_run (f+113),scope_run (f+101),legs_run]
  rfl

def reject (e : Nat) : Trace := .request failFn [e*2^32+3] fun _ => .trap
def atLeast (x y e : Nat) (next : Trace) : Trace :=
  if (x ||| y) &&& 64 = 0 then
    if signed64 x ≥ signed64 y then next else reject e
  else .request compareFn [x,y] fun r => if signed64 r ≥ 0 then next else reject e
def saved (l : Locals) (i a b : Nat) := update (update l (i+1) (l b)) i (l a)
def decideOps (e : Nat) : Ops := [(69,0),(4,64),(66,e*2^32+3),(16,1),(0,0),(11,0)]
theorem decision (f e x y : Nat) (tail : Ops) (l : Locals) :
    run (f+5) (decideOps e ++ tail) [if signed64 x ≥ signed64 y then 1 else 0] l =
      if signed64 x ≥ signed64 y then run (f+3) tail [] l else reject e := by
  split <;> rfl

def chooseOps (i : Nat) : Ops :=
  [(4,127),(32,i),(32,i+1),(89,0),(5,0),(32,i),(32,i+1),(16,0),(66,0),(89,0),(11,0)]
def compareOps (i a b : Nat) : Ops :=
  [(32,a),(32,b),(33,i+1),(34,i),(32,i+1),(132,0),(66,64),(131,0),(80,0)]
theorem prefix_run (f i a b : Nat) (tail : Ops) (l : Locals) :
    run (f+9) (compareOps i a b ++ tail) [] l =
      run f tail [if (l a ||| saved l i a b (i+1)) &&& 64 = 0 then 1 else 0]
        (saved l i a b) := by rfl
theorem choose_run (f i c : Nat) (tail : Ops) (l : Locals) :
    run (f+6) (chooseOps i ++ tail) [c] l =
      if c = 0 then .request compareFn [l i,l (i+1)] fun r =>
        run f tail [if signed64 r ≥ signed64 0 then 1 else 0] l
      else run (f+2) tail [if signed64 (l i) ≥ signed64 (l (i+1)) then 1 else 0] l := by rfl

theorem compare_run (f i a b e : Nat) (tail : Ops) (l : Locals) :
    run (f+20) (minimum i a b e ++ tail) [] l =
    if (if (l a ||| l b) &&& 64 = 0 then 1 else 0 : Nat) = 0 then
      .request compareFn [l a,l b] fun r =>
        run (f+5) (decideOps e ++ tail) [if signed64 r ≥ signed64 0 then 1 else 0] (saved l i a b)
    else run (f+7) (decideOps e ++ tail)
      [if signed64 (l a) ≥ signed64 (l b) then 1 else 0] (saved l i a b) := by
  have first : saved l i a b i = l a := by simp [saved,update]
  have second : saved l i a b (i+1) = l b := by simp [saved,update]
  have eq : minimum i a b e ++ tail =
      compareOps i a b ++ (chooseOps i ++ (decideOps e ++ tail)) := rfl
  rw [eq,prefix_run (f+11),choose_run (f+5),first,second]

theorem minimum_run (f i a b e : Nat) (tail : Ops) (l : Locals) (next : Trace)
    (rest : run (f+3) tail [] (saved l i a b) = next)
    (extra : run (f+5) tail [] (saved l i a b) = next) :
    run (f+20) (minimum i a b e ++ tail) [] l = atLeast (l a) (l b) e next := by
  rw [compare_run,decision (f+2),extra]
  simp only [decision,rest]
  rw [show signed64 0 = 0 by decide]
  by_cases small : (l a ||| l b) &&& 64 = 0 <;> simp [atLeast,small]

def order (l : Locals) := atLeast (l 6) (l 5) 1 (atLeast (l 4) (l 7) 2 (body l))
theorem checks_run (f : Nat) (l : Locals) : run (f+159) checks [] l = order l := by
  have second (g : Nat) (m : Locals) :
      run (g+142) (minimum 14 4 7 2 ++ scopes) [] m = atLeast (m 4) (m 7) 2 (body m) := by
    apply minimum_run (g+122)
    · rw [scopes_run g]; rfl
    · rw [scopes_run (g+2)]; rfl
  rw [checks,order]
  apply minimum_run (f+139)
  · rw [second f]; rfl
  · rw [second (f+2)]; rfl

def intOps (i : Nat) : Ops := [(32,i),(66,255),(131,0),(34,i+4),(66,11),(82,0),(32,i+4),
  (66,69),(82,0),(113,0),(4,64),(0,0),(11,0)]
def tagged (w : Nat) := w &&& 255 = 11 ∨ w &&& 255 = 69
theorem number_run (f i : Nat) (tail : Ops) (l : Locals) (ok : tagged (l i)) :
    run (f+12) (intOps i ++ tail) [] l =
      run (f+1) tail [] (update l (i+4) (l i &&& 255)) := by
  let t := update l (i+4) (l i &&& 255)
  refine Eq.trans (b := if ((if l i &&& 255 = 11 then 0 else 1 : Nat) &&&
    (if t (i+4) = 69 then 0 else 1 : Nat)) = 0 then run (f+1) tail [] t else .trap) ?_ ?_
  · rfl
  have eq : t (i+4) = l i &&& 255 := by simp [t,update]
  rw [eq]
  unfold t
  rcases ok with h | h <;> rw [h] <;> rfl

theorem addr_run (f i : Nat) (tail : Ops) (l : Locals) (ok : l i &&& 255 = 77) :
    run (f+7) (tagOps i 77 ++ tail) [] l = run (f+1) tail [] l := by
  refine Eq.trans (b := if (if l i &&& 255 = 77 then 0 else 1 : Nat) = 0 then
    run (f+1) tail [] l else .trap) ?_ ?_
  · rfl
  rw [ok]; rfl

theorem entry_run (f a b t u x y z w : Nat)
    (ha : a &&& 255 = 77) (hb : b &&& 255 = 77) (ht : t &&& 255 = 77) (hu : u &&& 255 = 77)
    (hx : tagged x) (hy : tagged y) (hz : tagged z) (hw : tagged w) :
    enterExport image name [a,b,t,u,x,y,z,w] (f+227) = order (locals [a,b,t,u,x,y,z,w]) := by
  have eq : entryOps = tagOps 0 77 ++ (tagOps 1 77 ++ (tagOps 2 77 ++ (tagOps 3 77 ++
      (intOps 4 ++ (intOps 5 ++ (intOps 6 ++ (intOps 7 ++ checks))))))) := rfl
  have entry : enterExport image name [a,b,t,u,x,y,z,w] (f+227) =
      run (f+227) entryOps [] (locals [a,b,t,u,x,y,z,w]) := rfl
  rw [entry,eq,addr_run (f+220) _ _ _ ha,addr_run (f+214) _ _ _ hb,
    addr_run (f+208) _ _ _ ht,addr_run (f+202) _ _ _ hu,
    number_run (f+191) _ _ _ hx,number_run (f+180) _ _ _ hy,
    number_run (f+169) _ _ _ hz,number_run (f+158) _ _ _ hw,checks_run]
  rfl

abbrev Ends := Terminates (fun _ _ _ => True)
theorem change_done (x y : Nat) (k : Nat → Trace) (ok : ∀ w, Ends (k w)) :
    Ends (changeDue x y k) := by
  have wide (a : Nat) (g : Nat → Trace) (h : ∀ w, Ends (g w)) : Ends (widen a g) := by
    unfold widen
    split
    · exact h _
    · exact .request fun _ _ => .request fun _ _ => .request fun _ _ => h _
  unfold changeDue
  apply wide
  intro a
  apply wide
  intro b
  apply Terminates.request
  intro d _
  unfold narrow
  repeat' first | exact .trap | apply ok | apply Terminates.request; intro r _ | split

theorem dispatch_done (asset v x : Nat) (next : Trace) (ok : Ends next) :
    Ends (dispatch asset v x next) := by
  unfold dispatch
  repeat' first | exact ok | exact .trap | apply Terminates.request; intro r _ | split
theorem settle_done (t a b x y : Nat) (next : Trace) (ok : Ends next) :
    Ends (settle t a b x y next) := by
  unfold settle deposit pay
  repeat' first | exact ok | apply dispatch_done | apply change_done; intro w |
    apply Terminates.request; intro r _
theorem order_done (l : Locals) : Ends (order l) := by
  have minimumDone (x y e : Nat) (next : Trace) (ok : Ends next) : Ends (atLeast x y e next) := by
    have no : Ends (reject e) := .request fun _ _ => .trap
    unfold atLeast
    split
    · split <;> assumption
    · apply Terminates.request
      intro r _
      split <;> assumption
  unfold order body authorize
  apply minimumDone
  apply minimumDone
  iterate 12 (apply Terminates.request; intro r _)
  exact settle_done _ _ _ _ _ _ (settle_done _ _ _ _ _ _ .result)
end SettlementFrames
