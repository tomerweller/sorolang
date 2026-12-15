import WasmAddressRead
import WasmMemoryCall

namespace WasmUpgrader
open WasmDecode WasmExecution WasmByteRequests
open WasmOwner (ctor upgrade store storeOps keyOps withKey)
open WasmAuthRequests (authFn)
open WasmExpr (pack shortSymbol)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def failFn : Import := ([120],[53],1)
def callFn : Import := ([100],[95],3)
def compareFn : Import := ([120],[48],2)
def imports := [vectorFn,pushFn,putFn,lengthFn,hasFn,getFn,failFn,authFn,callFn,compareFn]
def both : Bytes := [117,112,103,114,97,100,101,95,97,110,100,95,109,105,103,114,97,116,101]
def err (n : Nat) := n * 2^32 + 3
def width : Ops := [(32,2),(16,3),(66,pack 32),(82,0),(4,64),(0,0),(11,0)]
def fetch (i j : Nat) : Ops := [(32,i),(66,2),(16,5),(34,j),(66,255),(131,0),(66,77),
  (82,0),(4,64),(0,0),(11,0),(32,j)]
def lookup (key n i j : Nat) := keyOps key ++ [(34,i),(66,2),(16,4),(167,0),(4,126)] ++
  fetch i j ++ [(5,0),(66,err n),(16,6),(0,0),(11,0)]
def send (i : Nat) : Ops := [(16,7),(26,0),(32,0),(66,shortSymbol "upgrade"),
  (16,0),(32,2),(16,1),(32,1),(16,1),(16,8)] ++ (WasmMemory.receiptAt i ++ [(26,0)])
def compareOps : Ops := [(34,7),(34,8),(66,64),(131,0),(80,0),(4,127),
  (32,8),(66,2),(81,0),(5,0),(32,8),(66,2),(16,9),(66,0),(81,0),(11,0),
  (69,0),(4,64),(0,0),(11,0),(66,2)]
def migrateOps : Ops := [(32,0),(66,shortSymbol "migrate"),(32,3),(16,8)] ++ compareOps
def guarded (tail : Ops) := tagOps 0 77 ++ (tagOps 1 77 ++ (width ++ tail))
def single (key n : Nat) := guarded (lookup key n 3 4 ++ (send 5 ++ [(66,2)]))
def double (key n : Nat) := guarded (tagOps 3 75 ++ (lookup key n 4 5 ++ (send 6 ++ migrateOps)))
def image (key n : Nat) : Module :=
  ⟨imports,[1,3,4],[(ctor,10),(upgrade,11),(both,12)],
    [(0,tagOps 0 77 ++ storeOps key ++ [(11,0)]),(3,single key n ++ [(11,0)]),
     (5,double key n ++ [(11,0)])]⟩

def missing (n : Nat) : Trace := .request failFn [err n] fun _ => .trap
def check (w : Nat) : Trace :=
  if w &&& 64 = 0 then if w = 2 then .result 2 else .trap
  else .request compareFn [w,2] fun r => if r = 0 then .result 2 else .trap
def migrate (t d : Nat) : Trace := .request callFn [t,shortSymbol "migrate",d] check
def forward (t op hash : Nat) (next : Trace) (a : Nat) : Trace :=
  .request authFn [a] fun _ =>
  .request vectorFn [] fun v =>
  .request pushFn [v,hash] fun xs =>
  .request pushFn [xs,op] fun args =>
  .request callFn [t,shortSymbol "upgrade",args] fun r => if r = 2 then next else .trap
def route (key n t op hash : Nat) (next : Trace) :=
  WasmAddressRead.read key (missing n) (forward t op hash next)
def guards (t op hash : Nat) (next : Trace) : Trace :=
  if t &&& 255 = 77 then if op &&& 255 = 77 then sized hash 32 next else .trap else .trap

theorem constructor (key n a : Nat) :
    invoke (image key n) ctor [a] = if a &&& 255 = 77 then store key a else .trap := by
  refine Eq.trans (b := run imports 17 (tagOps 0 77 ++ storeOps key) []
    (fun i => [a][i]?.getD 0)) ?_ ?_
  · rfl
  rw [tag_run 10]
  rfl

theorem compare_run (fuel w : Nat) (l : Locals) :
    run imports (fuel+16) compareOps [w] l = check w := by
  let test := fun x y : Nat => if (if (if x = y then 1 else 0 : Nat) = 0 then 1 else 0 : Nat) = 0
    then Trace.result 2 else .trap
  have ok (x y : Nat) : test x y = if x = y then .result 2 else .trap := by
    by_cases h : x = y <;> simp [test,h]
  refine Eq.trans (b := if (if w &&& 64 = 0 then 1 else 0 : Nat) = 0 then
    .request compareFn [w,2] fun r => test r 0 else test w 2) ?_ ?_
  · rfl
  by_cases h : w &&& 64 = 0 <;> simp [check,h,ok]

theorem migrate_run (fuel : Nat) (l : Locals) :
    run imports (fuel+20) migrateOps [] l = migrate (l 0) (l 3) := by
  refine Eq.trans (b := Trace.request callFn [l 0,shortSymbol "migrate",l 3] fun w =>
    run imports (fuel+16) compareOps [w] l) ?_ ?_
  · rfl
  simp only [compare_run,migrate]

theorem send_run (fuel i a : Nat) (l : Locals) (tail : Ops) (next : Trace)
    (cont : run imports fuel tail [] (update l i 2) = next) :
    run imports (fuel+16) (send i ++ tail) [a] l = forward (l 0) (l 1) (l 2) next a := by
  refine Eq.trans (b := Trace.request authFn [a] fun _ =>
    .request vectorFn [] fun v =>
    .request pushFn [v,l 2] fun xs =>
    .request pushFn [xs,l 1] fun args =>
    .request callFn [l 0,shortSymbol "upgrade",args] fun r =>
      if (if r = 2 then 0 else 1 : Nat) = 0 then run imports fuel tail [] (update l i r)
      else .trap) ?_ ?_
  · rfl
  have step (r : Nat) : (if (if r = 2 then 0 else 1 : Nat) = 0 then
      run imports fuel tail [] (update l i r) else .trap) = if r = 2 then next else .trap := by
    by_cases h : r = 2 <;> simp [h,cont]
  simp only [step,forward]

theorem fetch_run (fuel i j : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+10) (fetch i j ++ tail) [] l =
      .request getFn [l i,2] fun a => if a &&& 255 = 77 then
        run imports fuel tail [a] (update l j a) else .trap := by
  refine Eq.trans (b := Trace.request getFn [l i,2] fun a =>
    if (if a &&& 255 = 77 then 0 else 1 : Nat) = 0 then
      run imports fuel tail [update l j a j] (update l j a) else .trap) ?_ ?_
  · rfl
  apply congrArg (Trace.request getFn [l i,2])
  funext a
  by_cases ok : a &&& 255 = 77 <;> simp [ok,update]

theorem lookup_run (fuel key n i j : Nat) (l : Locals) (tail : Ops) (yes : Nat → Trace)
    (cont : ∀ k a, run imports fuel tail [a] (update (update l i k) j a) = yes a) :
    run imports (fuel+18) (lookup key n i j ++ tail) [] l =
      WasmAddressRead.read key (missing n) yes := by
  refine Eq.trans (b := withKey key fun k =>
    .request hasFn [k,2] fun found => if found % 2^32 = 0 then missing n
    else run imports (fuel+10) (fetch i j ++ tail) [] (update l i k)) ?_ ?_
  · rfl
  have same (k : Nat) : update l i k i = k := by simp [update]
  simp only [fetch_run,cont,WasmAddressRead.read,WasmAddressRead.direct,same]

theorem guard_run (fuel : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+18) (guarded tail) [] l =
      guards (l 0) (l 1) (l 2) (run imports (fuel+1) tail [] l) := by
  rw [guarded,tag_run (fuel+11),tag_run (fuel+5)]
  have size : run imports (fuel+6) (width ++ tail) [] l =
      sized (l 2) 32 (run imports (fuel+1) tail [] l) := by
    refine Eq.trans (b := Trace.request lengthFn [l 2] fun w =>
      if (if w = pack 32 then 0 else 1 : Nat) = 0 then run imports (fuel+1) tail [] l
      else .trap) ?_ ?_
    · rfl
    apply congrArg (Trace.request lengthFn [l 2])
    funext w
    by_cases hw : w = pack 32 <;> simp [hw]
  rw [size]
  rfl

theorem upgrade_run (key n t op hash : Nat) :
    invoke (image key n) upgrade [t,op,hash] =
      guards t op hash (route key n t op hash (.result 2)) := by
  refine Eq.trans (b := run imports 68 (single key n) [] (fun i => [t,op,hash][i]?.getD 0)) ?_ ?_
  · rfl
  rw [single,guard_run 50,lookup_run 33 _ _ _ _ _ _ (forward t op hash (.result 2))]
  · rfl
  intro k a
  rw [send_run 17 _ _ _ _ (.result 2)] <;> rfl

theorem both_run (key n t op hash d : Nat) :
    invoke (image key n) both [t,op,hash,d] = guards t op hash
      (if d &&& 255 = 75 then route key n t op hash (migrate t d) else .trap) := by
  refine Eq.trans (b := run imports 100 (double key n) [] (fun i => [t,op,hash,d][i]?.getD 0)) ?_ ?_
  · rfl
  rw [double,guard_run 82,tag_run 76,lookup_run 59 _ _ _ _ _ _ (forward t op hash (migrate t d))]
  · rfl
  intro k a
  rw [send_run 43 _ _ _ _ (migrate t d)]
  · rfl
  rw [migrate_run 23]
  rfl

theorem finishes (key n a t op hash d : Nat) :
    Terminates (fun _ _ _ => True) (invoke (image key n) ctor [a]) ∧
    Terminates (fun _ _ _ => True) (invoke (image key n) upgrade [t,op,hash]) ∧
    Terminates (fun _ _ _ => True) (invoke (image key n) both [t,op,hash,d]) := by
  rw [constructor,upgrade_run,both_run]
  unfold store guards sized route WasmAddressRead.read WasmAddressRead.direct withKey
    missing forward migrate check
  repeat' first | constructor <;> try intro w _ | split
end WasmUpgrader
