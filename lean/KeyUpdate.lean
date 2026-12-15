import FixedRead
import ListedRuntime
import PointSource

namespace KeyUpdate
open WasmDecode WasmExecution RemovalEffects WasmStorage
open CheckedView (call const_run)
open RankFrames (load)
open SetterFrames (drop_run keep tee)
open WasmExpr (pack shortSymbol)
open RemovalImage (frame)
open ListedWrite (gate guarded guardOps)
open FixedRead (key)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def validate : Import := ([],[22],1)
def topic (rot : Bool) := if rot then "auditor_rotated" else "auditor_registered"
def name (rot : Bool) := if rot then "rotate_key" else "register_key"
structure Image where
  shared : RemovalImage.Image
  main : Body
  auth : Body
  g : Nat
  v : Nat
  len : Nat
  ptr : Nat

def decode (rot : Bool) (g v : Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let s ← RemovalImage.decode bs md
  let n := d.imports.length
  let main ← d.lookup (← d.exports.lookup (name rot).toUTF8.toList)
  let auth ← d.lookup (n+g)
  let check ← d.lookup (n+v)
  guard (main.arity == 3 && auth.arity == 1 && check.arity == 1)
  let ptr := RemovalImage.offset main.code (if rot then 61 else 49)
  let len := (topic rot).length
  guard (RenounceImage.literal d.data ptr len (topic rot) && ptr+len ≤ s.pair.ptr &&
    s.triple.all fun t => decide (ptr+len ≤ t.ptr))
  let slots := (s.slots.set (n+g) gate).set (n+v) validate
  return ⟨{s with slots := slots},main.code,auth.code,n+g,n+v,d.imports.idxOf ManagerUpgrade.len,ptr⟩

def field (rot : Bool) := shortSymbol (if rot then "new_point" else "point")
def oldKey := shortSymbol "old_point"
def recordOps (p : Links) (rot : Bool) : Ops :=
  (if rot then [(66,oldKey),(32,5),(16,p.add)] else []) ++
  [(66,field rot),(32,1),(16,p.add),(16,p.log),(26,0),(66,2)]
def eventOps (p : Links) (rot : Bool) (ptr : Nat) :=
  RenounceFrames.make p.base ptr (topic rot).length ++
  (32,0)::(16,p.append)::(16,p.map)::recordOps p rot
def saveOps (p : Links) (rot : Bool) (v ptr : Nat) : Ops :=
  [(32,1),(16,v),(26,0),(66,key),(32,0),(16,p.pair),(32,1),(66,1),(16,p.put),(26,0)] ++
    eventOps p rot ptr
def branch (p : Links) (rot : Bool) (len : Nat) (tail : Ops) : Ops :=
  if rot then
    [(167,0),(4,126),(32,3),(66,1),(16,p.get),(34,4),(16,len),(66,pack 64),
     (82,0),(4,64),(0,0),(11,0),(32,4),(5,0),(66,MemberFrames.errorWord 3301),
     (16,p.abort),(0,0),(11,0),(33,5)] ++ tail
  else (80,0)::RemovalFrames.guardOps p 3300 tail
def ops (i : Image) (rot : Bool) : Ops :=
  let p := i.shared.p
  FixedRead.guardId ++ ((32,1)::(16,i.len)::(66,pack 64)::(82,0)::(4,64)::(0,0)::(11,0)::
    (RemovalCallers.addr 2 ++ ([(32,2),(16,i.g),(26,0),(66,key),(32,0),(16,p.pair),
      (34,3),(66,1),(16,p.has)] ++ branch p rot i.len (saveOps p rot i.v i.ptr))))
def accepts (rot : Bool) (i : Image) :=
  let s := i.shared
  RemovalImage.linked s.slots s.p s.q &&
  WasmKeyMemory.check s.pair.imports 2 s.pair.body == some s.pair.ptr &&
  s.slots[i.g]? == some gate && s.slots[i.v]? == some validate &&
  s.slots[i.len]? == some ManagerUpgrade.len &&
  i.main == (if rot then 3 else 1,ops i rot ++ [(11,0)]) &&
  i.auth == (0,guardOps s ++ [(11,0)])

def record (rot : Bool) (old w t m : Nat) :=
  let finish := fun a => Trace.request MemberFrames.insert [a,field rot,w] fun r =>
    .request SetterFrames.event [t,r] fun _ => .result 2
  if rot then Trace.request MemberFrames.insert [m,oldKey,old] finish else finish m
def emitted (rot : Bool) (ptr a w old : Nat) := RenounceFrames.vec ptr (topic rot).length fun v =>
  .request CheckedView.push [v,a] fun t => .request MemberFrames.newMap [] (record rot old w t)
def save (rot : Bool) (ptr a w old : Nat) := Trace.request validate [w] fun _ =>
  IndexedFrames.withKey key a fun k => .request SetterFrames.write [k,w,1] fun _ =>
    emitted rot ptr a w old
def proceed (rot : Bool) (ptr a w k b : Nat) : Trace :=
  if rot then
    if b%2^32 = 0 then TransferBranches.abort 3301 else
      .request fetch [k,1] fun old => .request ManagerUpgrade.len [old] fun n =>
        if n = pack 64 then save true ptr a w old else .trap
  else if b = 0 then save false ptr a w 0 else TransferBranches.abort 3300
def requests (rot : Bool) (ptr a w x : Nat) := Trace.request ManagerUpgrade.len [w] fun n =>
  if n = pack 64 then .request gate [x] fun _ =>
    IndexedFrames.withKey key a fun k => .request hasKey [k,1] (proceed rot ptr a w k)
  else .trap

variable {is : List Import} {p : Links} {v len : Nat}
theorem last_run (h : Linked is p) (f t m : Nat) (rot : Bool) (l : Locals) :
    run is (f+7) [(66,field rot),(32,1),(16,p.add),(16,p.log),(26,0),(66,2)] [m,t] l =
    .request MemberFrames.insert [m,field rot,l 1] fun r =>
      .request SetterFrames.event [t,r] fun _ => .result 2 := by
  rw [const_run _ (f+6),load _ (f+5)]
  refine Eq.trans (keep h.add (f+4) _ [l 1,field rot,m] [t] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext r
  exact call h.base.log (f+3) [(26,0),(66,2)] [r,t] l rfl
theorem record_run (h : Linked is p) (f t m : Nat) (rot : Bool) (l : Locals) :
    run is (f+10) (recordOps p rot) [m,t] l = record rot (l 5) (l 1) t m := by
  cases rot
  · exact last_run h (f+3) t m false l
  simp only [recordOps,↓reduceIte,List.cons_append,List.nil_append,record]
  rw [const_run _ (f+9),load _ (f+8)]
  refine Eq.trans (keep h.add (f+7) _ [l 5,oldKey,m] [t] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext r
  exact last_run h f t r true l
theorem event_run (h : Linked is p) (f ptr : Nat) (rot : Bool) (l : Locals) :
    run is (f+18) (eventOps p rot ptr) [] l = emitted rot ptr (l 0) (l 1) (l 5) := by
  rw [eventOps,RenounceFrames.make_run h.base (f+13),emitted]
  apply congrArg (RenounceFrames.vec _ _)
  funext u
  rw [load _ (f+12),call h.base.base.2.1 (f+11) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext t
  refine Eq.trans (keep h.base.map (f+10) _ [] [t] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext m
  exact record_run h f t m rot l
theorem save_run (h : Linked is p) (valid : is[v]? = some validate)
    (f ptr : Nat) (rot : Bool) (l : Locals) :
    run is (f+28) (saveOps p rot v ptr) [] l = save rot ptr (l 0) (l 1) (l 5) := by
  simp only [saveOps,List.cons_append,List.nil_append,save]
  rw [load _ (f+27),call valid (f+26) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext _
  rw [drop_run _ (f+25),const_run _ (f+24),load _ (f+23),call h.pair (f+22) _ _ _ rfl,
    IndexedFrames.withKey]
  apply congrArg (Trace.request _ _)
  funext k
  rw [load _ (f+21),const_run _ (f+20),call h.put (f+19) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext _
  rw [drop_run _ (f+18),event_run h f]
def sizeOps (tail : Ops) : Ops := (66,pack 64)::(82,0)::(4,64)::(0,0)::(11,0)::tail
theorem size_run (is : List Import) (f n : Nat) (l : Locals) (tail : Ops) :
    run is (f+4) (sizeOps tail) [n] l =
      if n = pack 64 then run is (f+1) tail [] l else .trap := by
  refine Eq.trans (b := if (if n = pack 64 then 0 else 1 : Nat) = 0 then
    run is (f+1) tail [] l else .trap) ?_ ?_
  · rfl
  by_cases e : n = pack 64 <;> simp [e]
theorem rotate_step (is : List Import) (p : Links) (f len b : Nat) (l : Locals) (tail : Ops) :
    run is (f+4) (branch p true len tail) [b] l =
    if b%2^32 = 0 then
      run is (f+1) ((16,p.abort)::(0,0)::(33,5)::tail) [MemberFrames.errorWord 3301] l
    else run is f ((16,p.get)::(34,4)::(16,len)::sizeOps ((32,4)::(33,5)::tail)) [1,l 3] l := rfl
theorem register_step (is : List Import) (p : Links) (f len b : Nat) (l : Locals) (tail : Ops) :
    run is (f+1) (branch p false len tail) [b] l =
      run is f (RemovalFrames.guardOps p 3300 tail) [if b = 0 then 1 else 0] l := rfl
theorem store_old (is : List Import) (f : Nat) (l : Locals) (tail : Ops) :
    run is (f+2) ((32,4)::(33,5)::tail) [] l = run is f tail [] (update l 5 (l 4)) := rfl
theorem branch_run (h : Linked is p) (valid : is[v]? = some validate)
    (length : is[len]? = some ManagerUpgrade.len) (ptr b : Nat) (rot : Bool) (l : Locals) :
    run is 45 (branch p rot len (saveOps p rot v ptr)) [b] l =
      proceed rot ptr (l 0) (l 1) (l 3) b := by
  cases rot
  · rw [register_step _ _ 44,RemovalFrames.guard_run h 39,save_run h valid 14]
    by_cases e : b = 0 <;> simp [proceed,e] <;> rfl
  rw [rotate_step _ _ 41,call h.base.abort 41 _ _ _ rfl,call h.base.base.2.2.2 40 _ _ _ rfl]
  simp only [proceed,↓reduceIte]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext old
  rw [tee _ 39,call length 38 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext n
  rw [size_run _ 34,store_old _ 33,save_run h valid 5]
  rfl

theorem prefix_step (i : Image) (rot : Bool) (l : Locals) (tag : l 0 % 2^32 = 4) :
    run i.shared.slots 70 (ops i rot) [] l =
    run i.shared.slots 65 ((32,1)::(16,i.len)::sizeOps (RemovalCallers.addr 2 ++
      ([(32,2),(16,i.g),(26,0),(66,key),(32,0),(16,i.shared.p.pair),(34,3),(66,1),
        (16,i.shared.p.has)] ++ branch i.shared.p rot i.len (saveOps i.shared.p rot i.v i.ptr)))) [] l :=
  by rw [ops,FixedRead.id_run _ 65 l tag]; rfl
variable {i : Image} {rot : Bool}
theorem main_run (h : Linked i.shared.slots i.shared.p)
    (g : i.shared.slots[i.g]? = some gate) (valid : i.shared.slots[i.v]? = some validate)
    (length : i.shared.slots[i.len]? = some ManagerUpgrade.len)
    (l : Locals) (tag : l 0 % 2^32 = 4) (addr : l 2 &&& 255 = 77) :
    run i.shared.slots 70 (ops i rot) [] l = requests rot i.ptr (l 0) (l 1) (l 2) := by
  rw [prefix_step i rot l tag,load _ 64,call length 63 _ _ _ rfl,requests]
  apply congrArg (Trace.request _ _)
  funext n
  rw [size_run _ 59,RemovalCallers.addr_run _ 53 2 l _ addr]
  split
  · simp only [List.cons_append,List.nil_append]
    rw [load _ 53,call g 52 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext _
    rw [drop_run _ 51,const_run _ 50,load _ 49,call h.pair 48 _ _ _ rfl,IndexedFrames.withKey]
    apply congrArg (Trace.request _ _)
    funext k
    rw [tee _ 47,const_run _ 46,call h.base.base.2.2.1 45 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext b
    exact branch_run h valid length i.ptr b rot (update l 3 k)
  · rfl

structure Runs (i : Image) (rot : Bool) (a w x : Nat) : Prop where
  valid : CheckedRole.Valid i.shared.pair
  main : frame i.shared i.main 70 [pack a,w,x] = requests rot i.ptr (pack a) w x
  guard : frame i.shared i.auth 22 [x] = guarded x
theorem sound (ok : accepts rot i = true) (a w x : Nat) (tag : x &&& 255 = 77) :
    Runs i rot a w x := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨linked,valid⟩,g⟩,v⟩,len⟩,main⟩,auth⟩ := ok
  obtain ⟨p,q⟩ := RemovalImage.links linked
  refine ⟨valid,?_,?_⟩
  · rw [RemovalImage.frame_run _ _ _ _ _ _ main]
    have low : pack a % 2^32 = 4 := by unfold pack; omega
    exact main_run p g v len (CheckedRole.localArgs [pack a,w,x]) low tag
  · rw [RemovalImage.frame_run _ _ _ _ _ _ auth]
    exact ListedWrite.guard_run _ p q.auth (CheckedRole.localArgs [x])
end KeyUpdate
