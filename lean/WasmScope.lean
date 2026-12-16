import WasmDispatch

namespace WasmScope
open WasmDecode WasmExecution
open WasmByteRequests (tagOps tag_run vectorFn pushFn)
open WasmDispatch (symbolFn callFn module receipt_run)
open WasmExpr (pack shortSymbol)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def mapFn : Import := ([109],[95],0)
def putFn : Import := ([109],[48],3)
def currentFn : Import := ([120],[55],0)
def grantFn : Import := ([97],[51],1)
def imports := [mapFn,putFn,symbolFn,vectorFn,currentFn,pushFn,grantFn,callFn]
def contextOps : Ops := [(16,0),(66,shortSymbol "contract"),(32,1),(16,1),
  (66,shortSymbol "fn_name"),(66,pack 0),(66,pack 15),(16,2),(16,1),
  (66,shortSymbol "args"),(16,3),(16,4),(16,5),(16,1),(33,2)]
def grantOps : Ops := [(16,3),(16,3),(66,shortSymbol "Contract"),(16,5),
  (16,0),(66,shortSymbol "context"),(32,2),(16,1),(66,pack 15),(66,pack 15),
  (16,2),(16,3),(16,1),(16,5),(16,5),(16,6),(26,0)]
def callOps : Ops := [(32,0),(66,pack 30),(66,pack 15),(16,2),(16,3),(16,4),
  (16,5),(32,1),(16,5),(16,7)] ++ (WasmMemory.receiptAt 3 ++ [(26,0),(66,2)])
def body := tagOps 0 77 ++ (tagOps 1 77 ++ (contextOps ++ (grantOps ++ callOps)))
def image (data : Bytes) : WasmMemory.Image := ⟨imports,2,body ++ [(11,0)],data⟩

def context (c : Nat) (k : Nat → Trace) : Trace :=
  .request mapFn [] fun m =>
  .request putFn [m,shortSymbol "contract",c] fun dest =>
  .request symbolFn [pack 0,pack 15] fun sym =>
  .request putFn [dest,shortSymbol "fn_name",sym] fun named =>
  .request vectorFn [] fun v =>
  .request currentFn [] fun self =>
  .request pushFn [v,self] fun args =>
  .request putFn [named,shortSymbol "args",args] k

def grant (ctx : Nat) (next : Trace) : Trace :=
  .request vectorFn [] fun outer =>
  .request vectorFn [] fun entry =>
  .request pushFn [entry,shortSymbol "Contract"] fun tagged =>
  .request mapFn [] fun m =>
  .request putFn [m,shortSymbol "context",ctx] fun base =>
  .request symbolFn [pack 15,pack 15] fun subs =>
  .request vectorFn [] fun empty =>
  .request putFn [base,subs,empty] fun leaf =>
  .request pushFn [tagged,leaf] fun node =>
  .request pushFn [outer,node] fun tree =>
  .request grantFn [tree] fun _ => next

def dispatch (b c : Nat) : Trace :=
  .request symbolFn [pack 30,pack 15] fun method =>
  .request vectorFn [] fun v =>
  .request currentFn [] fun self =>
  .request pushFn [v,self] fun xs =>
  .request pushFn [xs,c] fun args =>
  .request callFn [b,method,args] fun w => if w = 2 then .result 2 else .trap

def requests (b c : Nat) : Trace :=
  if b &&& 255 = 77 then
    if c &&& 255 = 77 then context c fun ctx => grant ctx (dispatch b c)
    else .trap
  else .trap

theorem call_run (fuel : Nat) (l : Locals) :
    run imports (fuel+18) callOps [] l = dispatch (l 0) (l 1) := by
  refine Eq.trans (b := Trace.request symbolFn [pack 30,pack 15] fun method =>
    .request vectorFn [] fun v =>
    .request currentFn [] fun self =>
    .request pushFn [v,self] fun xs =>
    .request pushFn [xs,l 1] fun args =>
    .request callFn [l 0,method,args] fun w =>
      run imports (fuel+8) (WasmMemory.receiptAt 3 ++ [(26,0),(66,2)]) [w] l) ?_ ?_
  · rfl
  simp only [receipt_run,dispatch]

theorem grant_run (fuel : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+17) (grantOps ++ tail) [] l = grant (l 2) (run imports fuel tail [] l) := by
  rfl

theorem context_run (fuel : Nat) (l : Locals) (tail : Ops) :
    run imports (fuel+15) (contextOps ++ tail) [] l =
      context (l 1) (fun ctx => run imports fuel tail [] (update l 2 ctx)) := by rfl

theorem execution (data name : Bytes) (b c : Nat) :
    invoke (module (image data) name) name [b,c] = requests b c := by
  have lookup : ([(name,imports.length)] : List Export).lookup name = some imports.length := by simp
  refine Eq.trans (b := run imports 68 body [] (fun i => [b,c][i]?.getD 0)) ?_ ?_
  · unfold invoke module image
    rw [lookup]
    rfl
  rw [body,tag_run 61,tag_run 55,context_run 41]
  simp only [grant_run 24,call_run 6]
  rfl

theorem finishes (b c : Nat) : Terminates (fun _ _ _ => True) (requests b c) := by
  unfold requests context grant dispatch
  repeat' first | constructor <;> try intro w _ | split
end WasmScope
