import WasmVectorFold
import WasmSigners

namespace SignerFrames
open WasmExecution WasmDecode WasmByteRequests
open WasmVectorFold (locals initial advance countFn getItem verifyFn back guard_run)
open WasmExpr (pack shortSymbol)
open WasmDelegates (names)
open WasmSigners (width)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def symbolFn : Import := ([98],[106],2)
def fieldFn : Import := ([109],[49],2)
def failFn : Import := ([120],[53],1)
def imports := [countFn,getItem,lengthFn,vectorFn,pushFn,putFn,symbolFn,fieldFn,hasFn,failFn,verifyFn]
def ctor : Bytes := [95,95,99,111,110,115,116,114,117,99,116,111,114]
def auth : Bytes := [95,95,99,104,101,99,107,95,97,117,116,104]
def key := shortSymbol "Signer"
def sig := shortSymbol "signature"
def spec := WasmSigners.spec ⟨"Signer",(names "signers",names "signature_payload",
  names "signature",names "_auth_context"),names "Signature","public_key","signature",
  (names "UnknownSigner",1)⟩
def done : Ops := [(26,0),(66,2)]
def prefixOps : Ops := [(16,3),(66,key),(16,4),(32,1)]
def callback : Ops := prefixOps ++ [(16,4),(66,2),(66,2),(16,5)] ++ done
def calls : Ops := [(32,5),(32,3),(16,12)] ++ back
def fetch : Ops := [(32,2),(32,1),(32,3),(16,1),(34,5)] ++ (width 32 ++ calls)
def iteration : Ops := [(32,3),(32,4),(90,0),(13,1)] ++ fetch
def inner : Ops := [(3,64)] ++ iteration ++ [(11,0)]
def tailOps : Ops := [(32,2)] ++ done
def setup : Ops := [(32,0),(33,1),(66,2),(33,2),(32,1),(16,0),(33,4),(66,4),(33,3),
  (2,64)] ++ inner ++ [(11,0)] ++ tailOps
def initOps := tagOps 0 75 ++ setup
def verifyOps : Ops := [(32,5),(16,10)] ++ done
def extract : Ops := [(32,3),(32,0),(32,1),(66,sig),(16,7),(34,5)] ++ (width 64 ++ verifyOps)
def branch : Ops := [(80,0),(4,64),(66,4294967299),(16,9),(0,0),(11,0)] ++ extract
def lookupOps : Ops := [(32,3),(16,4),(34,4),(66,2),(16,8)] ++ branch
def readOps : Ops := (prefixOps ++ [(66,4),(66,pack 10),(16,6),(16,7),(34,3)]) ++
  (width 32 ++ lookupOps)
def authOps : Ops := ([(32,0)] : Ops) ++ (width 32 ++ (tagOps 1 76 ++ (tagOps 2 75 ++ readOps)))
def image : Module := ⟨imports,[1,3,3],[(ctor,11),(auth,13)],
  [(5,initOps ++ [(11,0)]),(0,callback ++ [(11,0)]),(3,authOps ++ [(11,0)])]⟩
def labels : List Label := [⟨true,iteration,[]⟩,⟨false,inner,tailOps⟩]
def loop (f : Nat) (l : Locals) := frames image f labels iteration [] l

theorem size_run (f n w : Nat) (ls : List Label) (tail : Ops) (s : List Nat) (l : Locals) :
    frames image (f+5) ls (width n ++ tail) (w::s) l =
      sized w n (frames image (f+1) ls tail s l) := by
  refine Eq.trans (b := Trace.request lengthFn [w] fun r =>
    if (if r = pack n then 0 else 1 : Nat) = 0 then frames image (f+1) ls tail s l else .trap) ?_ ?_
  · rfl
  apply congrArg (Trace.request lengthFn [w])
  funext r
  by_cases ok : r = pack n <;> simp [ok]

def register (w : Nat) (next : Trace) : Trace :=
  .request vectorFn [] fun a => .request pushFn [a,key] fun b =>
  .request pushFn [b,w] fun c => .request putFn [c,2,2] fun _ => next

theorem callback_run (f a w i : Nat) :
    frames image (f+11) [] callback [] (locals [a,w,i]) = register w (.result 2) := by rfl

theorem back_run (f : Nat) (l : Locals) (a : Nat) :
    frames image (f+6) labels back [a] l =
      loop f (update (update l 2 a) 3 ((l 3 + 2^32) % 2^64)) := by rfl

theorem local_run (f : Nat) (l : Locals) (w : Nat) :
    frames image (f+3) labels calls [l 2] (update l 5 w) =
      (frames image f [] callback [] (locals [l 2,w,l 3])).continueWith
        (fun a => frames image f labels back [a] (update l 5 w)) := by rfl

theorem calls_run (f : Nat) (l : Locals) (w : Nat) :
    frames image (f+14) labels calls [l 2] (update l 5 w) =
      register w (loop (f+5) (advance l w 2)) := by
  rw [local_run (f+11),callback_run]
  simp only [register,Trace.continueWith,back_run (f+5)]
  rfl

theorem item_run (f : Nat) (l : Locals) (tail : Ops) :
    frames image (f+5) labels ([(32,2),(32,1),(32,3),(16,1),(34,5)] ++ tail) [] l =
      .request getItem [l 1,l 3] fun w =>
        frames image f labels tail [w,l 2] (update l 5 w) := by rfl

theorem fetch_run (f : Nat) (l : Locals) :
    frames image (f+23) labels fetch [] l =
      .request getItem [l 1,l 3] fun w =>
        sized w 32 (register w (loop (f+5) (advance l w 2))) := by
  rw [fetch,item_run (f+18)]
  simp only [size_run (f+13),calls_run]

theorem test_run (f : Nat) (l : Locals) :
    loop (f+4) l = if (if l 3 ≥ l 4 then 1 else 0 : Nat) = 0 then
      frames image f labels fetch [] l else frames image f [] tailOps [] l := by rfl

def fold (v : Nat) : Nat → Nat → Trace
  | 0, _ => .result 2
  | n+1, i => .request getItem [v,pack i] fun w => sized w 32 (register w (fold v n (i+1)))

theorem counted (f n v : Nat) (bound : n < 2^32) :
    loop (f+n*22+8) (initial v 2 (pack n)) = fold v n 0 := by
  refine WasmVectorFold.walk (fun fuel => loop (fuel+2)) (fun x m i _ => fold x m i)
    (fun x j _ k => .request getItem [x,j] fun w => sized w 32 (register w (k w 2)))
    (fun _ => 2) ?_ ?_ (by intros; rfl) (by intros; rfl)
    f n 0 n v 2 (initial v 2 (pack n)) (by omega) bound rfl rfl rfl rfl
  · intro fuel l ge
    rw [test_run (fuel+4),ite_eq_right (by simp [ge])]
    rfl
  · intro fuel l lt
    rw [test_run (fuel+26),ite_eq_left (by simp [lt]),fetch_run (fuel+3)]

theorem start (f v : Nat) :
    enterExport image ctor [v] (f+17) =
      if v &&& 255 = 75 then .request countFn [v] fun n => loop f (initial v 2 n)
      else .trap := by
  refine Eq.trans (b := frames image (f+17) [] initOps [] (locals [v])) ?_ ?_
  · rfl
  rw [initOps,guard_run _ (f+10)]
  rfl
def verify (k p r : Nat) : Trace :=
  .request fieldFn [r,sig] fun s => sized s 64 (.request verifyFn [k,p,s] fun _ => .result 2)
def reject : Trace := .request failFn [4294967299] fun _ => .trap
def lookup (b k p r : Nat) : Trace :=
  .request pushFn [b,k] fun c => .request hasFn [c,2] fun found =>
    if found = 0 then reject else verify k p r
def check (p r : Nat) : Trace :=
  .request vectorFn [] fun a => .request pushFn [a,key] fun b =>
  .request symbolFn [4,pack 10] fun name => .request fieldFn [r,name] fun k =>
  sized k 32 (lookup b k p r)

theorem field_run (f : Nat) (l : Locals) (tail : Ops) :
    frames image (f+6) [] ([(32,3),(32,0),(32,1),(66,sig),(16,7),(34,5)] ++ tail) [] l =
      .request fieldFn [l 1,sig] fun s => frames image f [] tail [s,l 0,l 3] (update l 5 s) := by rfl

theorem extract_run (f : Nat) (l : Locals) :
    frames image (f+15) [] extract [] l = verify (l 3) (l 0) (l 1) := by
  rw [extract,field_run (f+9)]
  simp only [size_run (f+4)]
  rfl

theorem branch_run (f found : Nat) (l : Locals) :
    frames image (f+17) [] branch [found] l =
      if found = 0 then reject else verify (l 3) (l 0) (l 1) := by
  refine Eq.trans (b := if (if found = 0 then 1 else 0 : Nat) = 0 then
    frames image (f+15) [] extract [] l else reject) ?_ ?_
  · rfl
  rw [extract_run]
  by_cases h : found = 0 <;> simp [h]

theorem has_run (f b : Nat) (l : Locals) (tail : Ops) :
    frames image (f+5) [] ([(32,3),(16,4),(34,4),(66,2),(16,8)] ++ tail) [b] l =
      .request pushFn [b,l 3] fun c => .request hasFn [c,2] fun w =>
        frames image f [] tail [w] (update l 4 c) := by rfl

theorem lookup_run (f b : Nat) (l : Locals) :
    frames image (f+22) [] lookupOps [b] l = lookup b (l 3) (l 0) (l 1) := by
  rw [lookupOps,has_run (f+17)]
  simp only [branch_run]
  rfl

theorem key_run (f : Nat) (l : Locals) (tail : Ops) :
    frames image (f+9) [] ((prefixOps ++ [(66,4),(66,pack 10),(16,6),(16,7),(34,3)]) ++ tail) [] l =
      .request vectorFn [] fun a => .request pushFn [a,key] fun b =>
      .request symbolFn [4,pack 10] fun name => .request fieldFn [l 1,name] fun k =>
        frames image f [] tail [k,b] (update l 3 k) := by rfl

theorem read_run (f : Nat) (l : Locals) :
    frames image (f+35) [] readOps [] l = check (l 0) (l 1) := by
  rw [readOps,key_run (f+26)]
  simp only [size_run (f+21),lookup_run]
  rfl

theorem auth_run (f p r ctx : Nat) :
    enterExport image auth [p,r,ctx] (f+52) = sized p 32
      (if r &&& 255 = 76 then (if ctx &&& 255 = 75 then check p r else .trap) else .trap) := by
  refine Eq.trans (b := frames image (f+51) []
    (width 32 ++ (tagOps 1 76 ++ (tagOps 2 75 ++ readOps))) [p] (locals [p,r,ctx])) ?_ ?_
  · rfl
  rw [size_run (f+46),guard_run _ (f+40),guard_run _ (f+34),read_run]
  rfl

theorem finishes (f p r ctx : Nat) :
    Terminates (fun _ _ _ => True) (enterExport image auth [p,r,ctx] (f+52)) := by
  rw [auth_run]
  unfold check lookup reject verify sized
  repeat' first | exact .trap | exact .result | apply Terminates.request; intro w _ | split

theorem terminates (f v n : Nat) (bound : n < 2^32) :
    Terminates (WasmVectorFold.replies n) (enterExport image ctor [v] (f+n*22+25)) := by
  rw [start (f+n*22+8)]
  split
  · apply Terminates.request
    intro w hw
    rw [hw rfl,counted f n v bound]
    suffices ∀ m i, Terminates (WasmVectorFold.replies n) (fold v m i) from this n 0
    intro m i
    induction m generalizing i with
    | zero => exact .result
    | succ m ih =>
      rw [fold]
      unfold sized register
      repeat' first | exact .trap | apply ih | apply Terminates.request; intro w _ | split
  · exact .trap
end SignerFrames
