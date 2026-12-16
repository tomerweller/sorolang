import RenewRequired
import ManagerUpgrade
namespace FixedRead
open WasmExecution WasmDecode WasmStorage
open IndexedFrames (Links Linked pair ttl withKey)
open IndexedImage (Image slots)
open CheckedRole (Valid localArgs)
open WasmExpr (pack shortSymbol)
open MemberFrames (fail errorWord)
open CheckedView (call)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def reviewed : RenewRequired.Entry :=
  let id := ("value","auditor_id","u32",0)
  ⟨("get_key",[("auditor_id","u32")],
    [("stmt","let","stored",1),("require","AuditorNotRegistered","Bytes64",1),
     ("read","#entries","Option<Bytes64>",1),id,("stmt","extend","entries",3),id,
     ("value","501120","u32",0),("value","518400","u32",0),
     ("stmt","return","",1),("value","stored","Bytes64",0)]),false,1,"Key",3301⟩
def key := shortSymbol "Key"
def decode (bs md : Bytes) : Option Image := do
  let dir ← ExportSlice.directory md bs
  let main ← dir.lookup (← dir.exports.lookup "get_key".toUTF8.toList)
  guard (main.arity == 1)
  let op : Instruction ← main.code.2[9]?
  let (16,j) := op | none
  let aux ← dir.lookup j
  let is := dir.imports
  guard (aux.arity == 2 && is.length ≤ j && !(is.contains pair))
  let ptr ← WasmKeyMemory.check is 2 aux.code
  return ⟨main.code,⟨is,aux.code,ptr⟩,⟨j,is.idxOf hasKey,is.idxOf fetch,is.idxOf ttl⟩⟩

def guardId : Ops := [(32,0),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0)]
def checkSize (size : Nat) : Ops :=
  [(66,pack size),(82,0),(4,64),(0,0),(11,0),(32,2),(33,3)]
def branch (p : Links) (len abort size missing : Nat) (tail : Ops) :=
  [(4,126),(32,1),(66,1),(16,p.get),(34,2),(16,len),
   (66,pack size),(82,0),(4,64),(0,0),(11,0),(32,2),
   (5,0),(66,errorWord missing),(16,abort),(0,0),(11,0),(33,3)] ++ tail
def ops (p : Links) (len abort : Nat) :=
  guardId ++ (IndexedFrames.probe p key 1 ++ branch p len abort 64 3301
    (IndexedFrames.renew p key 501120 518400 ++ [(32,3)]))
def accepts (i : Image) :=
  let is := slots i
  let p := i.links
  let n := is.idxOf ManagerUpgrade.len
  let j := is.idxOf fail
  is[p.helper]? == some pair && is[p.has]? == some hasKey && is[p.get]? == some fetch &&
  is[p.extend]? == some ttl && is[n]? == some ManagerUpgrade.len && is[j]? == some fail &&
  WasmKeyMemory.check i.helper.imports 2 i.helper.body == some i.helper.ptr &&
  i.code == (3,ops p n j ++ [(11,0)])
def trace (i : Image) (a : Nat) : Trace := Id.run do
  let (11,0)::rev := i.code.2.reverse | return .invalid
  return run (slots i) 34 rev.reverse [] (localArgs [pack a])
def read (size missing k : Nat) (next : Nat → Trace) :=
  Trace.request hasKey [k,1] fun b =>
    if b%2^32 = 0 then TransferBranches.abort missing else
    .request fetch [k,1] fun w => .request ManagerUpgrade.len [w] fun n =>
      if n = pack size then next w else .trap
def requests (a : Nat) := withKey key (pack a) fun k => read 64 3301 k fun w =>
  withKey key (pack a) fun v =>
    .request ttl [v,1,pack 501120,pack 518400] fun _ => .result w

theorem id_run (is : List Import) (f : Nat) (l : Locals) (tag : l 0 % 2^32 = 4) (tail : Ops) :
    run is (f+5) (guardId ++ tail) [] l = run is f tail [] l := by
  refine Eq.trans (b := if (if l 0 % 2^32 = 4 then 0 else 1 : Nat) = 0 then
    run is f tail [] l else run is f ((0,0)::tail) [] l) ?_ ?_
  · rfl
  simp only [tag,↓reduceIte]
theorem step (is : List Import) (p : Links) (len abort size missing f b : Nat)
    (tail : Ops) (l : Locals) :
    run is (f+3) (branch p len abort size missing tail) [b] l =
    if b = 0 then run is (f+1) ((16,abort)::(0,0)::(33,3)::tail) [errorWord missing] l
    else run is f ((16,p.get)::(34,2)::(16,len)::(checkSize size ++ tail)) [1,l 1] l := rfl
theorem size_run (is : List Import) (size n f : Nat) (tail : Ops) (l : Locals) :
    run is (f+5) (checkSize size ++ tail) [n] l =
    if n = pack size then run is f tail [] (update l 3 (l 2)) else .trap := by
  refine Eq.trans (b := if (if n = pack size then 0 else 1 : Nat) = 0 then
    run is f tail [] (update l 3 (l 2)) else .trap) ?_ ?_
  · rfl
  by_cases eq : n = pack size <;> simp [eq]

theorem read_run {is : List Import} {p : Links} {len abort : Nat} (h : Linked is p)
    (length : is[len]? = some ManagerUpgrade.len) (failure : is[abort]? = some fail)
    (size missing f : Nat) (tail : Ops) (l : Locals) :
    run is (f+18) (IndexedFrames.probe p key 1 ++ branch p len abort size missing tail) [] l =
      withKey key (l 0) fun k => read size missing k fun w =>
        run is f tail [] (update (update (update l 1 k) 2 w) 3 w) := by
  rw [IndexedFrames.probe_run h (f+11)]
  apply congrArg (withKey _ _)
  funext k
  unfold read
  apply congrArg (Trace.request _ _)
  funext b
  rw [step _ _ _ _ _ _ (f+8),call failure (f+8) _ _ _ rfl,call h.2.2.1 (f+7) _ _ _ rfl]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext w
  rw [SetterFrames.tee is (f+6),call length (f+5) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext n
  rw [size_run is _ _ f]
  rfl

theorem ops_run {is : List Import} {p : Links} {n j : Nat} (h : Linked is p)
    (len : is[n]? = some ManagerUpgrade.len) (abort : is[j]? = some fail)
    (a : Nat) (l : Locals) (arg : l 0 = pack a) :
    run is 34 (ops p n j) [] l = requests a := by
  have tag : l 0 % 2^32 = 4 := by rw [arg]; unfold pack; omega
  rw [ops,id_run _ 29 l tag,read_run h len abort _ _ 11,requests,arg]
  apply congrArg (withKey _ _)
  funext k
  apply congrArg (read _ _ _)
  funext w
  rw [IndexedFrames.renew_run h 3]
  rw [show update (update (update l 1 k) 2 w) 3 w 0 = pack a from arg]
  rfl

theorem start (i : Image) (a : Nat) (body : Ops) (code : i.code = (3,body ++ [(11,0)])) :
    trace i a = run (slots i) 34 body [] (localArgs [pack a]) := by
  simp [trace,code]
theorem sound {i : Image} (ok : accepts i = true) (a : Nat) :
    Valid i.helper ∧ trace i a = requests a := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨aux,has⟩,get⟩,extend⟩,len⟩,abort⟩,valid⟩,code⟩ := ok
  have h : Linked (slots i) i.links := ⟨aux,has,get,extend⟩
  refine ⟨valid,?_⟩
  exact (start i a _ code).trans (ops_run h len abort a (localArgs [pack a]) rfl)
theorem ends (a : Nat) : RankFrames.Ends (requests a) := by
  refine .request fun _ _ => .request fun _ _ => ?_
  split
  · exact .request fun _ _ => .trap
  refine .request fun _ _ => .request fun _ _ => ?_
  split
  · exact .request fun _ _ => .request fun _ _ => .result
  · exact .trap
end FixedRead
