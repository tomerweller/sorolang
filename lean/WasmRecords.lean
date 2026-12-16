import WasmEnumRecord
import WasmByteRequests

namespace WasmRecords
open WasmDecode WasmExecution WasmByteRequests
open WasmExpr (pack u32Guard shortSymbol)
open WasmEnumRecord (indexed matchTag)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def failFn : Import := ([120],[53],1)
def newMap : Import := ([109],[95],0)
def insert : Import := ([109],[48],3)
def extendFn : Import := ([108],[55],4)
def eventFn : Import := ([120],[49],2)
def fieldFn : Import := ([109],[49],2)
def countFn : Import := ([118],[51],1)
def itemFn : Import := ([118],[49],2)
def compareFn : Import := ([120],[48],2)
def deleteFn : Import := ([108],[50],2)
def imports := [failFn,vectorFn,pushFn,newMap,insert,putFn,extendFn,eventFn,
  hasFn,getFn,fieldFn,countFn,itemFn,compareFn,deleteFn]
def save : Bytes := [115,97,118,101]
def amount : Bytes := [97,109,111,117,110,116]
def remove : Bytes := [114,101,109,111,118,101]
def errorWord (n : Nat) := n * 2^32 + 3
def positive : Ops := [(32,1),(66,pack 0),(86,0),(69,0),(4,64),(66,errorWord 2),(16,0),(0,0),(11,0)]
def writeOps := indexed "entries" ++ [(16,3),(66,shortSymbol "amount"),(32,1),(16,4),
  (66,shortSymbol "status"),(16,1),(66,shortSymbol "Open"),(16,2),(16,4),(66,0),(16,5),(26,0)]
def renewOps := indexed "entries" ++ [(66,0),(66,pack 50),(66,pack 100),(16,6),(26,0)]
def emitOps := indexed "entry" ++ [(32,1),(16,7),(26,0),(66,2)]
def effects := writeOps ++ renewOps ++ emitOps
def saveOps := u32Guard 0 ++ (u32Guard 1 ++ (positive ++ effects))
def erase := indexed "entries" ++ [(66,0),(16,14),(26,0),(66,2)]
def fetch : Ops := [(32,1),(66,0),(16,9),(34,2),(66,255),(131,0),(66,76),(82,0),
  (4,64),(0,0),(11,0),(32,2)]
def required := indexed "entries" ++ [(34,1),(66,0),(16,8),(167,0),(4,126)] ++
  fetch ++ [(5,0),(66,errorWord 1),(16,0),(0,0),(11,0)]
def status : Ops := [(34,3),(66,shortSymbol "status"),(16,10),(34,4),(66,255),(131,0),(66,75),
  (82,0),(4,64),(0,0),(11,0),(32,4)]
def singleton : Ops := [(34,6),(16,11),(66,pack 1),(82,0),(4,64),(0,0),(11,0),
  (32,6),(66,pack 0),(16,12),(34,5)]
def project : Ops := [(32,3),(66,shortSymbol "amount"),(16,10),(34,8),(167,0),(65,4),
  (71,0),(4,64),(0,0),(11,0),(32,8)]
def closedOps := [(32,5)] ++ matchTag 9 "Closed" ++ [(66,pack 0),(5,0),(0,0),(11,0)]
def casesOps := matchTag 7 "Open" ++ project ++ [(5,0)] ++ closedOps ++ [(11,0)]
def readOps := u32Guard 0 ++ (required ++ (status ++ (singleton ++ casesOps)))
def image : Module := ⟨imports,[2,1,1],[(save,15),(amount,16),(remove,17)],
  [(0,saveOps ++ [(11,0)]),(9,readOps ++ [(11,0)]),(0,u32Guard 0 ++ erase ++ [(11,0)])]⟩

def fail (n : Nat) : Trace := .request failFn [errorWord n] fun _ => .trap
def index (key : String) (i : Nat) (k : Nat → Trace) : Trace :=
  .request vectorFn [] fun empty =>
  .request pushFn [empty,shortSymbol key] fun base =>
  .request pushFn [base,i] k
def commit (i x : Nat) : Trace := index "entries" i fun key =>
  .request newMap [] fun m =>
  .request insert [m,shortSymbol "amount",x] fun partialMap =>
  .request vectorFn [] fun empty =>
  .request pushFn [empty,shortSymbol "Open"] fun tag =>
  .request insert [partialMap,shortSymbol "status",tag] fun row =>
  .request putFn [key,row,0] fun _ =>
  index "entries" i fun k =>
  .request extendFn [k,0,pack 50,pack 100] fun _ =>
  index "entry" i fun topics =>
  .request eventFn [topics,x] fun _ => .result 2
def delete (i : Nat) := index "entries" i fun k =>
  .request deleteFn [k,0] fun _ => .result 2
def compareTag (w : Nat) (name : String) (yes no : Trace) : Trace :=
  if w &&& 64 = 0 then if w = shortSymbol name then yes else no
  else .request compareFn [w,shortSymbol name] fun r => if r = 0 then yes else no
def value (row : Nat) : Trace := .request fieldFn [row,shortSymbol "amount"] fun x =>
  if x % 2^32 = 4 then .result x else .trap
def select (row w : Nat) := compareTag w "Open" (value row)
  (compareTag w "Closed" (.result (pack 0)) .trap)
def inspect (row : Nat) : Trace := .request fieldFn [row,shortSymbol "status"] fun v =>
  if v &&& 255 = 75 then .request countFn [v] fun n =>
    if n = pack 1 then .request itemFn [v,pack 0] (select row) else .trap
  else .trap
def read (i : Nat) := index "entries" i fun k =>
  .request hasFn [k,0] fun found => if found % 2^32 = 0 then fail 1 else
    .request getFn [k,0] fun row => if row &&& 255 = 76 then inspect row else .trap

theorem guard_run (fs : List Import) (fuel i : Nat) (l : Locals) (tail : Ops) (ok : l i % 2^32 = 4) :
    run fs (fuel+5) (u32Guard i ++ tail) [] l = run fs fuel tail [] l := by
  refine Eq.trans (b := if (if l i % 2^32 = 4 then 0 else 1 : Nat) = 0 then
    run fs fuel tail [] l else run fs fuel ((0,0)::tail) [] l) ?_ ?_
  · rfl
  simp only [ok,↓reduceIte]

theorem tag (n : Nat) : pack n % 2^32 = 4 := by unfold pack; omega
theorem commit_run (l : Locals) : run imports 45 effects [] l = commit (l 0) (l 1) := by rfl
theorem positive_run (fuel : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+8) (positive ++ tail) [] l =
      if l 1 > pack 0 then run imports (fuel+3) tail [] l else fail 2 := by
  refine Eq.trans (b := if (if (if l 1 > pack 0 then 1 else 0 : Nat) = 0 then 1 else 0 : Nat) = 0
    then run imports (fuel+3) tail [] l else fail 2) ?_ ?_
  · rfl
  by_cases h : l 1 > pack 0 <;> simp [h]

theorem save_run (i x : Nat) : invoke image save [pack i,pack x] =
    if x > 0 then commit (pack i) (pack x) else fail 2 := by
  let l := fun j : Nat => [pack i,pack x][j]?.getD 0
  rw [invoke_body image save [pack i,pack x] 15 0 saveOps 60 rfl (by decide) rfl rfl rfl]
  rw [saveOps,guard_run _ 55 0 l _ (tag i),guard_run _ 50 1 l _ (tag x)]
  erw [positive_run 42,commit_run]
  have pos : pack x > pack 0 ↔ x > 0 := by unfold pack; omega
  by_cases h : x > 0 <;> simp [pos,h,l]

theorem remove_run (i : Nat) : invoke image remove [pack i] = delete (pack i) := by
  rw [invoke_body image remove [pack i] 17 0 (u32Guard 0 ++ erase) 17 rfl (by decide) rfl rfl rfl]
  rw [guard_run _ 12 0 (fun j => [pack i][j]?.getD 0) _ (tag i)]
  rfl

theorem project_run (fuel : Nat) (l : Locals) :
    run imports (fuel+10) project [] l = value (l 3) := by
  refine Eq.trans (b := Trace.request fieldFn [l 3,shortSymbol "amount"] fun x =>
    if (if x % 2^32 = 4 then 0 else 1 : Nat) = 0 then .result x else .trap) ?_ ?_
  · rfl
  apply congrArg (Trace.request fieldFn [l 3,shortSymbol "amount"])
  funext x
  by_cases h : x % 2^32 = 4 <;> simp [h]

theorem closed_run (fuel : Nat) (l : Locals) :
    run imports (fuel+14) closedOps [] l =
      compareTag (l 5) "Closed" (.result (pack 0)) .trap := by
  let w := l 5
  let result := fun x y : Nat => if (if x = y then 1 else 0 : Nat) = 0 then Trace.trap else .result (pack 0)
  refine Eq.trans (b := if (if w &&& 64 = 0 then 1 else 0 : Nat) = 0 then
    .request compareFn [w,shortSymbol "Closed"] fun r => result r 0
    else result w (shortSymbol "Closed")) ?_ ?_
  · rfl
  have test (x y : Nat) : result x y = if x = y then .result (pack 0) else .trap := by
    by_cases h : x = y <;> simp [h,result]
  by_cases h : l 5 &&& 64 = 0 <;> simp [compareTag,w,h,test]

theorem cases_run (fuel w : Nat) (l : Locals) (ok : l 5 = w) :
    run imports (fuel+25) casesOps [w] l = select (l 3) w := by
  let t := update l 7 w
  let branch := fun (n x y : Nat) => if (if x = y then 1 else 0 : Nat) = 0 then
    run imports (n+14) closedOps [] t else run imports (n+14) project [] t
  refine Eq.trans (b := if (if w &&& 64 = 0 then 1 else 0 : Nat) = 0 then
    .request compareFn [w,shortSymbol "Open"] fun r => branch fuel r 0
    else branch (fuel+2) w (shortSymbol "Open")) ?_ ?_
  · rfl
  have step (n x y : Nat) : branch n x y = if x = y then value (l 3)
      else compareTag w "Closed" (.result (pack 0)) .trap := by
    unfold branch
    rw [closed_run,project_run (n+4)]
    by_cases h : x = y <;> simp [h,t,update,ok]
  by_cases h : w &&& 64 = 0 <;> simp [select,compareTag,h,step]

theorem singleton_run (fuel v : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+9) (singleton ++ tail) [v] l =
      .request countFn [v] fun n => if n = pack 1 then
        .request itemFn [v,pack 0] (fun w => run imports fuel tail [w] (update (update l 6 v) 5 w))
      else .trap := by
  refine Eq.trans (b := Trace.request countFn [v] fun n =>
    if (if n = pack 1 then 0 else 1 : Nat) = 0 then
      .request itemFn [v,pack 0] fun w =>
        run imports fuel tail [w] (update (update l 6 v) 5 w)
    else .trap) ?_ ?_
  · rfl
  apply congrArg (Trace.request countFn [v])
  funext n
  by_cases h : n = pack 1 <;> simp [h]

theorem status_run (fuel row : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+10) (status ++ tail) [row] l =
      .request fieldFn [row,shortSymbol "status"] fun v => if v &&& 255 = 75 then
        run imports fuel tail [v] (update (update l 3 row) 4 v) else .trap := by
  refine Eq.trans (b := Trace.request fieldFn [row,shortSymbol "status"] fun v =>
    if (if v &&& 255 = 75 then 0 else 1 : Nat) = 0 then
      run imports fuel tail [v] (update (update l 3 row) 4 v)
    else .trap) ?_ ?_
  · rfl
  apply congrArg (Trace.request fieldFn [row,shortSymbol "status"])
  funext v
  by_cases h : v &&& 255 = 75 <;> simp [h]

theorem fetch_run (fuel : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+10) (fetch ++ tail) [] l =
      .request getFn [l 1,0] fun row => if row &&& 255 = 76 then
        run imports fuel tail [row] (update l 2 row) else .trap := by
  refine Eq.trans (b := Trace.request getFn [l 1,0] fun row =>
    if (if row &&& 255 = 76 then 0 else 1 : Nat) = 0 then
      run imports fuel tail [row] (update l 2 row)
    else .trap) ?_ ?_
  · rfl
  apply congrArg (Trace.request getFn [l 1,0])
  funext row
  by_cases h : row &&& 255 = 76 <;> simp [h]

theorem required_run (fuel : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+13) (required ++ tail) [] l =
      index "entries" (l 0) fun k => .request hasFn [k,0] fun found =>
        if found % 2^32 = 0 then fail 1 else
          run imports (fuel+3) (fetch ++ tail) [] (update l 1 k) := by rfl

theorem amount_run (i : Nat) : invoke image amount [pack i] = read (pack i) := by
  let l := fun j : Nat => [pack i][j]?.getD 0
  rw [invoke_body image amount [pack i] 16 9 readOps 108 rfl (by decide) rfl rfl rfl]
  rw [readOps,guard_run _ 103 0 l _ (tag i)]
  erw [required_run 90]
  have step (ls : Locals) (w : Nat) := cases_run 39 w (update ls 5 w) (by simp [update])
  simp only [fetch_run 83,status_run 73,singleton_run 64,step,read,inspect]
  rfl

theorem finishes (i x : Nat) :
    Terminates (fun _ _ _ => True) (invoke image save [pack i,pack x]) ∧
    Terminates (fun _ _ _ => True) (invoke image amount [pack i]) ∧
    Terminates (fun _ _ _ => True) (invoke image remove [pack i]) := by
  rw [save_run,amount_run,remove_run]
  unfold commit delete read index fail inspect select compareTag value
  repeat' first | constructor <;> try intro w _ | split
end WasmRecords
