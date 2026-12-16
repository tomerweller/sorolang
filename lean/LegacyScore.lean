import ScoreRead
namespace LegacyScore
open WasmDecode WasmExecution WasmStorage
open WasmExpr (pack u32Guard)
open ScoreWrite (key points)
open IndexedFrames (pair)
open MemberFrames (newMap insert)
open SetterFrames (write keep tee)
open CheckedView (const_run call)
open CheckedRole (localArgs)
open RankFrames (load)
open ScoreRead (word word_run lookup advance)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Entry where
  main : CheckedRemoval.Function
  scores : ScoreWrite.Slot
  fields : CheckedTransfer.Fields
  deriving DecidableEq
def reviewed (put : Bool) : Entry :=
  let user := ("value","user","Address",0)
  let mk := ("construct","@Score","Score",1)
  let fields := [("points","u32")]
  let fn : CheckedRemoval.Function := if put then
    ("set_score",("user","Address")::fields,
      [("stmt","write","scores",2),user,mk,("value","points","u32",0)])
    else ("get_score",[("user","Address")],
      [("stmt","return","",1),("field",".points","u32",1),("default","@read_or","Score",2),
       ("read","#scores","Option<Score>",1),user,mk,("value","0","u32",0)])
  ⟨fn,("scores",1,"Score","Score"),fields⟩

structure Image where
  slots : List Import
  setter : Body
  getter : Body
  helper : CheckedRole.Helper
  idx : Nat

def decode (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let s ← d.lookup (← d.exports.lookup "set_score".toUTF8.toList)
  let g ← d.lookup (← d.exports.lookup "get_score".toUTF8.toList)
  guard (s.arity == 2 && g.arity == 1 && !(d.imports.any fun x => x.1.isEmpty))
  let j ← RemovalImage.atCall s.code 17
  let aux ← RemovalImage.helper d j 2
  let slots := d.imports ++ d.arities.zipIdx.map fun (n,k) =>
    if d.imports.length+k == j then pair else ([],[255],n)
  return ⟨slots,s.code,g.code,aux,j⟩

def putOps (i : Image) := RemovalCallers.addr 0 ++ (u32Guard 1 ++
  [(66,key),(32,0),(16,i.idx),(16,1),(66,points),(32,1),(16,2),(66,1),(16,3),(26,0),(66,2)])
def field : Ops := (66,points)::(16,6)::(word 3 ++ [])
def fallback : Ops := [(16,1),(66,points),(66,pack 0),(16,2)]
def branch : Ops := [(167,0),(4,126),(32,1),(66,1),(16,5)] ++
  TransferBranches.guardOps 2 76 ++ [(5,0)] ++ fallback ++ [(11,0)] ++ field
def getOps (i : Image) := RemovalCallers.addr 0 ++
  ((66,key)::(32,0)::(16,i.idx)::(34,1)::(66,1)::(16,4)::branch)
def accepts (i : Image) :=
  i.slots[1]? == some newMap && i.slots[2]? == some insert && i.slots[3]? == some write &&
  i.slots[4]? == some hasKey && i.slots[5]? == some fetch && i.slots[6]? == some lookup &&
  i.slots[i.idx]? == some pair &&
  WasmKeyMemory.check i.helper.imports 2 i.helper.body == some i.helper.ptr &&
  i.setter == (0,putOps i ++ [(11,0)]) && i.getter == (3,getOps i ++ [(11,0)])
def frame (i : Image) (body : Body) (args : List Nat) : Trace := Id.run do
  let (11,0)::rev := body.2.reverse | return .invalid
  return run i.slots 40 rev.reverse [] (localArgs args)
def put (a p : Nat) := Trace.request pair [key,a] fun k => .request newMap [] fun m =>
  .request insert [m,points,p] fun r => .request write [k,r,1] fun _ => .result 2
def project (r : Nat) := Trace.request lookup [r,points] fun p =>
  if p%2^32 = 4 then .result p else .trap
def get (a : Nat) := Trace.request pair [key,a] fun k => .request hasKey [k,1] fun b =>
  if b%2^32 = 0 then .request newMap [] fun m => .request insert [m,points,pack 0] project
  else .request fetch [k,1] fun r => if r &&& 255 = 76 then project r else .trap

theorem field_run {is : List Import} (h : is[6]? = some lookup) (f r : Nat) (l : Locals) :
    run is (f+9) field [r] l = project r := by
  rw [field,const_run is (f+8),call h (f+7) _ _ _ rfl,project]
  apply congrArg (Trace.request _ _)
  funext p
  rw [word_run is 3 (f+1)]
  rfl

theorem choose (is : List Import) (b : Nat) (l : Locals) (next : Processor) :
    transition is (transition is next) branch [b] l =
      if b%2^32 = 0 then next (fallback ++ field) [] l else next
        ((32,1)::(66,1)::(16,5)::(TransferBranches.guardOps 2 76 ++ field)) [] l := rfl

theorem sound {i : Image} (ok : accepts i = true) (a : Nat) (ha : a &&& 255 = 77) :
    CheckedRole.Valid i.helper ∧
    (∀ p, p%2^32 = 4 → frame i i.setter [a,p] = put a p) ∧
    frame i i.getter [a] = get a := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨blank,add⟩,save⟩,has⟩,read⟩,pr⟩,aux⟩,valid⟩,s⟩,g⟩ := ok
  let is := i.slots
  refine ⟨valid,?_,?_⟩
  · intro p hp
    let l := localArgs [a,p]
    have start : frame i i.setter [a,p] = run is 40 (putOps i) [] l := by simp [frame,s,is,l]
    rw [start,putOps,RemovalCallers.addr_run is 33 0 l _ ha,ScoreWrite.guard32 is 29 1 l _ hp,
      const_run is 28,load is 27,call aux 26 _ _ _ rfl,put]
    apply congrArg (Trace.request _ _)
    funext k
    refine Eq.trans (keep blank 25 _ [] [k] l rfl) ?_
    apply congrArg (Trace.request _ _)
    funext m
    rw [const_run is 24,load is 23]
    refine Eq.trans (keep add 22 _ [p,points,m] [k] l rfl) ?_
    apply congrArg (Trace.request _ _)
    funext r
    rw [const_run is 21,call save 20 _ _ _ rfl]
    rfl
  · let l := localArgs [a]
    have start : frame i i.getter [a] = run is 40 (getOps i) [] l := by simp [frame,g,is,l]
    rw [start,getOps,RemovalCallers.addr_run is 33 0 l _ ha,const_run is 33,load is 32,
      call aux 31 _ _ _ rfl,get]
    apply congrArg (Trace.request _ _)
    funext k
    rw [tee is 30,const_run is 29,call has 28 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext b
    rw [advance,advance,choose]
    split
    · rw [show fallback ++ field = (16,1)::(66,points)::(66,pack 0)::(16,2)::field by rfl,
        call blank 25 _ _ _ rfl]
      apply congrArg (Trace.request _ _)
      funext m
      rw [const_run is 24,const_run is 23,call add 22 _ _ _ rfl]
      exact congrArg (Trace.request _ _) (funext fun r => field_run pr 13 r _)
    · rw [load is 25,const_run is 24,call read 23 _ _ _ rfl,
        show update l 1 k 1 = k by simp [update]]
      apply congrArg (Trace.request _ _)
      funext r
      rw [TransferBranches.guard_run is 16,field_run pr 7]

theorem ends (a : Nat) : RankFrames.Ends (get a) := by
  have proj (r : Nat) : RankFrames.Ends (project r) := by
    apply Terminates.request
    intro p _
    split
    · exact .result
    · exact .trap
  apply Terminates.request
  intro k _
  apply Terminates.request
  intro b _
  split
  · exact .request fun _ _ => .request fun r _ => proj r
  · apply Terminates.request
    intro r _
    split
    · exact proj r
    · exact .trap

open RemovalRuntime (Host Calls layer keyCall privateCall)
variable {m : Type → Type} [Monad m] [LawfulMonad m]
def localCall (i : Image) (h : Host m) (g : Calls m) : RemovalRuntime.Local m :=
  fun fn xs => if fn = pair then keyCall h g i.helper xs else h.invalid
structure Common (h : Host m) (g : Calls m) (a k blank : Nat) : Prop where
  tag : a &&& 255 = 77
  bound : a < 2^64
  vector : g.vector [key,a] = pure k
  empty : h.call newMap [] .ready = pure (blank,.ready)
theorem build {i : Image} {h : Host m} {g : Calls m} {a k blank : Nat}
    (c : Common h g a k blank) (ok : CheckedRole.Valid i.helper) (next : Nat → Trace) :
    play (layer h (localCall i h g)) (.request pair [key,a] next) .ready =
      play (layer h (localCall i h g)) (next k) .ready := by
  have bound : ∀ j, j < 2 → localArgs [key,a] j < 2^64 := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact (show key < 2^64 by decide)
    · exact c.bound
  obtain ⟨out,exec,words,_⟩ := WasmKeyMemory.checked ok _ (fun _ => 0) bound
  rw [privateCall _ _ _ rfl]
  have eq : localCall i h g pair [key,a] = pure k := by
    simp only [localCall,↓reduceIte,keyCall,exec,List.length_cons,List.length_nil,true_and,words]
    exact c.vector
  rw [eq,pure_bind]
end LegacyScore
