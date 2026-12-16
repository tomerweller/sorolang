import ScoreWrite
namespace ScoreRead
open WasmDecode WasmExecution WasmStorage
open WasmExpr (pack)
open CheckedView (call const_run)
open CheckedRole (localArgs)
open SetterFrames (keep drop_run tee)
open RankFrames (load)
open MemberFrames (newMap insert setLocal)
open ScoreWrite (points level key record)
open CountFrames (literal literal_run fromBytes longKey)
open IndexedFrames (pair)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def lookup : Import := ([109],[49],2)
def setter : Import := ([],[1],3)
def migrate : Import := ([],[2],2)
structure Image where
  writer : ScoreWrite.Image
  slots : List Import
  main : Body
  helper : Body
  setId : Nat
  migrateId : Nat

def decode (bs md : Bytes) : Option Image := do
  let w ← ScoreWrite.decode bs md
  let d ← ExportSlice.directory md bs
  let setId ← d.exports.lookup "set_score".toUTF8.toList
  let main ← d.lookup (← d.exports.lookup "get_score".toUTF8.toList)
  let j ← RemovalImage.atCall main.code 71
  let aux ← d.lookup j
  guard (main.arity == 1 && aux.arity == 2 && j == d.imports.length+1)
  let slots := d.imports ++ d.arities.zipIdx.map fun (n,k) =>
    let id := d.imports.length+k
    if id == w.idx then pair else if id == setId then setter else
      if id == j then migrate else ([],[255],n)
  return ⟨w,slots,main.code,aux.code,setId,j⟩

def migration (i : Image) : Ops :=
  [(32,0),(32,1),(66,pack 0),(16,i.setId),(26,0),(16,2),(66,points),
   (32,1),(16,3),(66,level),(66,pack 0),(16,3)]
def word (j : Nat) : Ops := [(34,j),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0),(32,j)]
def project (i : Image) : Ops :=
  [(32,0),(32,3),(66,points),(16,6)] ++ word 6 ++ [(16,i.migrateId)]
def choose (i : Image) : Ops :=
  [(66,pack 1),(81,0),(4,126)] ++ project i ++ [(5,0),(32,3),(11,0)]
def versionBranch (i : Image) : Ops :=
  [(167,0),(4,126),(32,4),(66,1),(16,5)] ++ word 5 ++ [(5,0),(66,pack 1),(11,0)] ++ choose i
def version (i : Image) := literal i.writer.ptr 12 0 ++
  ((32,0)::(16,i.writer.idx)::(34,4)::(66,1)::(16,4)::versionBranch i)
def scoreBranch (i : Image) : Ops :=
  [(167,0),(4,126),(32,1),(66,1),(16,5)] ++ TransferBranches.guardOps 2 76 ++
    [(5,0),(0,0),(11,0),(33,3)] ++ version i
def ops (i : Image) := RemovalCallers.addr 0 ++
  ((66,key)::(32,0)::(16,i.writer.idx)::(34,1)::(66,1)::(16,4)::scoreBranch i)
def accepts (i : Image) :=
  ScoreWrite.accepts i.writer && i.slots[0]? == some fromBytes &&
  i.slots[2]? == some newMap && i.slots[3]? == some insert &&
  i.slots[4]? == some hasKey && i.slots[5]? == some fetch && i.slots[6]? == some lookup &&
  i.slots[i.writer.idx]? == some pair && i.slots[i.setId]? == some setter &&
  i.slots[i.migrateId]? == some migrate &&
  i.main == (6,ops i ++ [(11,0)]) && i.helper == (0,migration i ++ [(11,0)])

def migrating (a p : Nat) := Trace.request setter [a,p,pack 0] fun _ =>
  record p (pack 0) Trace.result
def selected (a m v : Nat) : Trace :=
  if v = pack 1 then .request lookup [m,points] fun p =>
    if p%2^32 = 4 then .request migrate [a,p] Trace.result else .trap
  else .result m
def readVersion (ptr a m : Nat) := longKey ptr 12 a fun k =>
  .request hasKey [k,1] fun b => if b%2^32 = 0 then selected a m (pack 1) else
    .request fetch [k,1] fun v => if v%2^32 = 4 then selected a m v else .trap
def requests (ptr a : Nat) := Trace.request pair [key,a] fun k =>
  .request hasKey [k,1] fun b => if b%2^32 = 0 then .trap else
    .request fetch [k,1] fun m => if m &&& 255 = 76 then readVersion ptr a m else .trap

structure Links (i : Image) : Prop where
  sym : i.slots[0]? = some fromBytes
  empty : i.slots[2]? = some newMap
  add : i.slots[3]? = some insert
  has : i.slots[4]? = some hasKey
  get : i.slots[5]? = some fetch
  field : i.slots[6]? = some lookup
  pair : i.slots[i.writer.idx]? = some IndexedFrames.pair
  set : i.slots[i.setId]? = some setter
  migrate : i.slots[i.migrateId]? = some ScoreRead.migrate

variable {i : Image}
theorem migration_run (h : Links i) (l : Locals) :
    run i.slots 13 (migration i) [] l = migrating (l 0) (l 1) := by
  let is := i.slots
  rw [migration,load is 12,load is 11,const_run is 10,call h.set 9 _ _ _ rfl,migrating]
  apply congrArg (Trace.request _ _)
  funext _
  rw [drop_run is 8,call h.empty 7 _ _ _ rfl,record]
  apply congrArg (Trace.request _ _)
  funext m
  rw [const_run is 6,load is 5,call h.add 4 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext t
  exact call h.add 1 [] [pack 0,level,t] l rfl

theorem word_run (is : List Import) (j f w : Nat) (s : List Nat) (l : Locals) (t : Ops) :
    run is (f+6) (word j ++ t) (w::s) l =
      if w%2^32 = 4 then run is f t (w::s) (update l j w) else .trap := by
  refine Eq.trans (b := if (if w%2^32 = 4 then 0 else 1 : Nat) = 0 then
    run is f t (update l j w j::s) (update l j w) else .trap) ?_ ?_
  · rfl
  rw [show update l j w j = w by simp [update]]
  by_cases tag : w%2^32 = 4 <;> simp [tag]

theorem advance (is : List Import) (n : Nat) : run is (n+1) = transition is (run is n) := rfl

theorem choose_step (i : Image) (l : Locals) (v : Nat) (next : Processor) :
    transition i.slots (transition i.slots (transition i.slots next)) (choose i) [v] l =
    if (if v = pack 1 then 1 else 0 : Nat) = 0 then next [(32,3)] [] l
    else next (project i) [] l := by
  rfl

theorem choose_run (h : Links i) (l : Locals) (v f : Nat) :
    run i.slots (f+15) (choose i) [v] l = selected (l 0) (l 3) v := by
  let is := i.slots
  rw [advance,advance,advance,choose_step]
  by_cases eq : v = pack 1
  · simp only [selected,eq,↓reduceIte,show ¬(1:Nat) = 0 by decide]
    simp only [project,List.cons_append,List.nil_append]
    rw [load is (f+11),load is (f+10),const_run is (f+9)]
    refine Eq.trans (keep h.field (f+8) _ [points,l 3] [l 0] l rfl) ?_
    apply congrArg (Trace.request _ _)
    funext p
    rw [word_run is 6 (f+2),call h.migrate (f+1) _ _ _ rfl]
    rfl
  · simp [selected,eq]; rfl

theorem version_step (i : Image) (b : Nat) (l : Locals) (next : Processor) :
    transition i.slots (transition i.slots next) (versionBranch i) [b] l =
      if b%2^32 = 0 then next ((66,pack 1)::choose i) [] l
      else next ((32,4)::(66,1)::(16,5)::(word 5 ++ choose i)) [] l := rfl

theorem version_run (h : Links i) (l : Locals) :
    run i.slots 34 (version i) [] l = readVersion i.writer.ptr (l 0) (l 3) := by
  let is := i.slots
  rw [version,literal_run h.sym 31,readVersion,longKey]
  apply congrArg (Trace.request _ _)
  funext w
  rw [load is 30,call h.pair 29 _ _ _ rfl,IndexedFrames.withKey]
  apply congrArg (Trace.request _ _)
  funext k
  rw [tee is 28,const_run is 27,call h.has 26 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext b
  rw [advance,advance,version_step,const_run is 23,load is 23,const_run is 22,
    choose_run h _ _ 8,call h.get 21 _ _ _ rfl,
    show update l 4 k 4 = k by simp [update]]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext v
  rw [word_run is 5 15,choose_run h _ _ 0]
  rfl

theorem score_step (i : Image) (b : Nat) (l : Locals) (next : Processor) :
    transition i.slots (transition i.slots next) (scoreBranch i) [b] l =
      if b%2^32 = 0 then next ((0,0)::(33,3)::version i) [] l else next
        ((32,1)::(66,1)::(16,5)::(TransferBranches.guardOps 2 76 ++ (33,3)::version i)) [] l := rfl

theorem main_run (h : Links i) (l : Locals) (ha : l 0 &&& 255 = 77) :
    run i.slots 59 (ops i) [] l = requests i.writer.ptr (l 0) := by
  let is := i.slots
  rw [ops,RemovalCallers.addr_run is 52 0 l _ ha,const_run is 52,load is 51,
    call h.pair 50 _ _ _ rfl,requests]
  apply congrArg (Trace.request _ _)
  funext k
  rw [tee is 49,const_run is 48,call h.has 47 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext b
  rw [advance,advance,score_step,load is 44,const_run is 43,call h.get 42 _ _ _ rfl,
    show update l 1 k 1 = k by simp [update]]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext m
  rw [TransferBranches.guard_run is 35,setLocal is 34,version_run h]
  simp [update]

def frame (i : Image) (body : Body) (fuel : Nat) (args : List Nat) : Trace := Id.run do
  let (11,0)::rev := body.2.reverse | return .invalid
  return run i.slots fuel rev.reverse [] (localArgs args)
theorem sound (ok : accepts i = true) :
    ScoreWrite.accepts i.writer = true ∧
    (∀ a, a &&& 255 = 77 → frame i i.main 59 [a] = requests i.writer.ptr a) ∧
    (∀ a p, frame i i.helper 13 [a,p] = migrating a p) := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w,sym⟩,empty⟩,add⟩,has⟩,get⟩,field⟩,pair⟩,set⟩,mig⟩,main⟩,helper⟩ := ok
  have h : Links i := ⟨sym,empty,add,has,get,field,pair,set,mig⟩
  refine ⟨w,?_,?_⟩
  · intro a ha
    simp [frame,main]
    exact main_run h (localArgs [a]) ha
  · intro a p
    simp [frame,helper]
    exact migration_run h (localArgs [a,p])

theorem selected_ends (a m v : Nat) : RankFrames.Ends (selected a m v) := by
  unfold selected
  split
  · apply Terminates.request
    intro p _
    split
    · exact .request fun _ _ => .result
    · exact .trap
  · exact .result

theorem ends (ptr a : Nat) : RankFrames.Ends (requests ptr a) := by
  unfold requests
  apply Terminates.request
  intro k _
  apply Terminates.request
  intro b _
  split
  · exact .trap
  apply Terminates.request
  intro m _
  split
  · unfold readVersion longKey IndexedFrames.withKey
    apply Terminates.request
    intro x _
    apply Terminates.request
    intro y _
    apply Terminates.request
    intro z _
    split
    · exact selected_ends _ _ _
    apply Terminates.request
    intro v _
    split
    · exact selected_ends _ _ _
    · exact .trap
  · exact .trap

theorem migration_ends (a p : Nat) : RankFrames.Ends (migrating a p) :=
  .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ => .result
end ScoreRead
