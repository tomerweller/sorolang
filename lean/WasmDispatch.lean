import WasmAuthRequests
import WasmMemoryCall

namespace WasmDispatch
open WasmExecution WasmDecode WasmAuthRequests
open WasmByteRequests (tagOps tag_run vectorFn pushFn)
open WasmExpr (pack)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def symbolFn : Import := ([98],[106],2)
def callFn : Import := ([100],[95],3)
def links := [symbolFn,vectorFn,pushFn,callFn]
def imports := authFn::links
def receipt := WasmMemory.receiptAt 2 ++ [(26,0),(66,2)]
def invokeOps (n : Nat) : Ops :=
  [(32,1),(66,4),(66,pack n),(16,1),(16,2),(32,0),(16,3),(16,4)] ++ receipt

def image (method : Bytes) : WasmMemory.Image :=
  ⟨imports,1,tagOps 0 77 ++ tagOps 1 77 ++ requireOps 0 ++ invokeOps method.length ++ [(11,0)],method⟩

-- readArity checked the exported name, index and arity. Retain the
-- initialized page separately for the symbol host operation.
def module (m : WasmMemory.Image) (name : Bytes) : Module :=
  ⟨m.imports,[2],[(name,m.imports.length)],[(m.locals,m.code)]⟩

def dispatch (n a b : Nat) : Trace :=
  .request symbolFn [4,pack n] fun method =>
  .request vectorFn [] fun empty =>
  .request pushFn [empty,a] fun args =>
  .request callFn [b,method,args] fun w =>
  if w = 2 then .result 2 else .trap

def requests (n a b : Nat) : Trace :=
  if a &&& 255 = 77 then
    if b &&& 255 = 77 then .request authFn [a] fun _ => dispatch n a b
    else .trap
  else .trap

theorem receipt_run (fs : List Import) (fuel w i : Nat) (l : Locals) :
    run fs (fuel+8) (WasmMemory.receiptAt i ++ [(26,0),(66,2)]) [w] l =
      if w = 2 then .result 2 else .trap := by
  refine Eq.trans (b := if (if w = 2 then 0 else 1 : Nat) = 0 then
    Trace.result 2 else .trap) ?_ ?_
  · rfl
  by_cases ok : w = 2 <;> simp [ok]

theorem call_run (fuel n : Nat) (l : Locals) :
    run imports (fuel+16) (invokeOps n) [] l = dispatch n (l 0) (l 1) := by
  refine Eq.trans (b := Trace.request symbolFn [4,pack n] fun method =>
    .request vectorFn [] fun empty =>
    .request pushFn [empty,l 0] fun args =>
    .request callFn [l 1,method,args] fun w => run imports (fuel+8) receipt [w] l) ?_ ?_
  · rfl
  simp only [receipt,receipt_run,dispatch]

theorem start (name method : Bytes) (a b : Nat) :
    invoke (module (image method) name) name [a,b] =
      run imports 37 (tagOps 0 77 ++ (tagOps 1 77 ++ (requireOps 0 ++ invokeOps method.length)))
        [] (fun i => [a,b][i]?.getD 0) := by
  have lookup : ([(name,imports.length)] : List Export).lookup name = some imports.length := by simp
  unfold invoke module image
  rw [lookup]
  rfl

theorem execution (name method : Bytes) (a b : Nat) :
    invoke (module (image method) name) name [a,b] = requests method.length a b := by
  rw [start,tag_run 30,tag_run 24]
  simp only [imports,require_run links 22]
  have step := call_run 6 method.length (fun i => [a,b][i]?.getD 0)
  unfold imports at step
  simp only [step]
  rfl

theorem finishes (n a b : Nat) : Terminates (fun _ _ _ => True) (requests n a b) := by
  unfold requests dispatch
  repeat' first | exact .trap | exact .result | apply Terminates.request; intro w _ | split

variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure Laws (h : Runtime m Unit) (data method : Bytes) (a b sym empty args : Nat)
    (auth child : m Unit) : Prop where
  first : a &&& 255 = 77
  second : b &&& 255 = 77
  authorize : h.call authFn [a] () = (do auth; pure (2,()))
  symbol : WasmMemory.slice data 4 (pack method.length) = some method →
    h.call symbolFn [4,pack method.length] () = pure (sym,())
  vector : h.call vectorFn [] () = pure (empty,())
  push : h.call pushFn [empty,a] () = pure (args,())
  call : h.call callFn [b,sym,args] () = (do child; pure (2,()))

theorem agreement {h : Runtime m Unit} {auth child : m Unit}
    (c : Laws h method method a b sym empty args auth child) (name : Bytes) :
    play h (invoke (module (image method) name) name [a,b]) () =
      (do auth; child; pure 2) := by
  have slice : WasmMemory.slice method 4 (pack method.length) = some method := by
    simp [WasmMemory.slice,pack,show (method.length*2^32+4) % 2^32 = 4 by omega,
      show (method.length*2^32+4) / 2^32 = method.length by omega]
    rfl
  simp only [execution,requests,dispatch,c.first,c.second,↓reduceIte,play,c.authorize,
    c.symbol slice,c.vector,c.push,c.call,bind_assoc,pure_bind]
end WasmDispatch
