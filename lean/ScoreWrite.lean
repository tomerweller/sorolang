import ManagerUpgrade
namespace ScoreWrite
open WasmDecode WasmExecution
open WasmExpr (pack shortSymbol u32Guard U)
open CheckedView (call const_run)
open RankFrames (load)
open SetterFrames (write keep drop_run)
open MemberFrames (newMap insert)
open CountFrames (literal literal_run fromBytes longKey)
open IndexedFrames (pair)
open CheckedRole (localArgs)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev Slot := String × Nat × String × String
structure Entry where
  main : CheckedRemoval.Function
  versions : Slot
  scores : Slot
  fields : CheckedTransfer.Fields
  deriving DecidableEq
def reviewed : Entry :=
  let user := ("value","user","Address",0)
  let fields := [("points","u32"),("level","u32")]
  ⟨("set_score",("user","Address")::fields,
    [("stmt","write","versions",2),user,("value","2","u32",0),
     ("stmt","write","scores",2),user,("construct","@Score","Score",2),
     ("value","points","u32",0),("value","level","u32",0)]),
   ("versions",1,"ScoreVersion","u32"),("scores",1,"Score","Score"),fields⟩

structure Image where
  slots : List Import
  code : Body
  helper : CheckedRole.Helper
  idx : Nat
  ptr : Nat

def decode (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let main ← d.lookup (← d.exports.lookup "set_score".toUTF8.toList)
  guard (main.arity == 3 && !(d.imports.any fun x => x.1.isEmpty))
  let j ← RemovalImage.atCall main.code 26
  let aux ← RemovalImage.helper d j 2
  let ptr := RemovalImage.offset main.code 22
  guard (ptr+12 ≤ aux.ptr && RenounceImage.literal d.data ptr 12 "ScoreVersion")
  let slots := d.imports ++ d.arities.zipIdx.map fun (n,k) =>
    if d.imports.length+k == j then pair else ([],[255],n)
  return ⟨slots,main.code,aux,j,ptr⟩

def key := shortSymbol "Score"
def points := shortSymbol "points"
def level := shortSymbol "level"
def body (i : Image) : Ops := literal i.ptr 12 0 ++
  [(32,0),(16,i.idx),(66,pack 2),(66,1),(16,1),(26,0),
   (66,key),(32,0),(16,i.idx),(16,2),(66,points),(32,1),(16,3),
   (66,level),(32,2),(16,3),(66,1),(16,1),(26,0),(66,2)]
def ops (i : Image) := RemovalCallers.addr 0 ++ (u32Guard 1 ++ (u32Guard 2 ++ body i))
def accepts (i : Image) :=
  i.slots[0]? == some fromBytes && i.slots[1]? == some write &&
  i.slots[2]? == some newMap && i.slots[3]? == some insert &&
  i.slots[i.idx]? == some pair &&
  WasmKeyMemory.check i.helper.imports 2 i.helper.body == some i.helper.ptr &&
  i.code == (0,ops i ++ [(11,0)])

def record (p l : Nat) (k : Nat → Trace) := Trace.request newMap [] fun m =>
  .request insert [m,points,p] fun t => .request insert [t,level,l] k
def requests (ptr a p l : Nat) := longKey ptr 12 a fun v =>
  .request write [v,pack 2,1] fun _ => .request pair [key,a] fun k =>
    record p l fun m => .request write [k,m,1] fun _ => .result 2
def frame (i : Image) (a p l : Nat) : Trace := Id.run do
  let (11,0)::rev := i.code.2.reverse | return .invalid
  return run i.slots 46 rev.reverse [] (localArgs [a,p,l])

theorem guard32 (is : List Import) (f j : Nat) (l : Locals) (t : Ops) (ok : l j % 2^32 = 4) :
    run is (f+5) (u32Guard j ++ t) [] l = run is f t [] l := by
  refine Eq.trans (b := if (if l j % 2^32 = 4 then 0 else 1 : Nat) = 0 then
    run is f t [] l else run is f ((0,0)::t) [] l) ?_ ?_
  · rfl
  simp only [ok,↓reduceIte]

theorem sound {i : Image} (ok : accepts i = true) (a p l : Nat)
    (ha : a &&& 255 = 77) (hp : p % 2^32 = 4) (hl : l % 2^32 = 4) :
    CheckedRole.Valid i.helper ∧ frame i a p l = requests i.ptr a p l := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨sym,put⟩,empty⟩,add⟩,aux⟩,valid⟩,code⟩ := ok
  refine ⟨valid,?_⟩
  let is := i.slots
  let loc := localArgs [a,p,l]
  have start : frame i a p l = run is 46 (ops i) [] loc := by simp [frame,code,is,loc]
  rw [start,ops,RemovalCallers.addr_run is 39 0 loc _ ha,
    guard32 is 35 1 loc _ hp,guard32 is 30 2 loc _ hl,body,literal_run sym 27,requests,longKey]
  apply congrArg (Trace.request _ _)
  funext v
  rw [load is 26,call aux 25 _ _ _ rfl,IndexedFrames.withKey]
  apply congrArg (Trace.request _ _)
  funext k
  rw [const_run is 24,const_run is 23,call put 22 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext _
  rw [drop_run is 21,const_run is 20,load is 19,call aux 18 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext s
  refine Eq.trans (keep empty 17 _ [] [s] loc rfl) ?_
  unfold record
  apply congrArg (Trace.request _ _)
  funext m
  rw [const_run is 16,load is 15]
  refine Eq.trans (keep add 14 _ [p,points,m] [s] loc rfl) ?_
  apply congrArg (Trace.request _ _)
  funext t
  rw [const_run is 13,load is 12]
  refine Eq.trans (keep add 11 _ [l,level,t] [s] loc rfl) ?_
  apply congrArg (Trace.request _ _)
  funext r
  rw [const_run is 10,call put 9 _ _ _ rfl]
  rfl

theorem ends (ptr a p l : Nat) : RankFrames.Ends (requests ptr a p l) :=
  .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ =>
    .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ => .result

open RemovalRuntime (Host Calls layer host privateCall keyCall)
structure Words where
  user : Nat
  version : Nat
  vec : List Nat → Nat
  blank : Nat
  half : Nat
  full : Nat

variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure Laws (h : Host m) (g : Calls m) (o : Words) (ptr p l : Nat)
    (version score : m Unit) : Prop where
  address : o.user &&& 255 = 77
  userBound : o.user < 2^64
  versionBound : o.version < 2^64
  vector : ∀ xs, g.vector xs = pure (o.vec xs)
  literal : h.call fromBytes [pack ptr,pack 12] .ready = pure (o.version,.ready)
  first : h.call write [o.vec [o.version,o.user],pack 2,1] .ready = (do version; pure (2,.ready))
  blank : h.call newMap [] .ready = pure (o.blank,.ready)
  points : h.call insert [o.blank,ScoreWrite.points,p] .ready = pure (o.half,.ready)
  level : h.call insert [o.half,ScoreWrite.level,l] .ready = pure (o.full,.ready)
  second : h.call write [o.vec [key,o.user],o.full,1] .ready = (do score; pure (2,.ready))

def dispatch (i : Image) (h : Host m) (g : Calls m) : RemovalRuntime.Local m :=
  fun fn xs => if fn = pair then keyCall h g i.helper xs else h.invalid

variable {i : Image} {h : Host m} {g : Calls m} {o : Words} {p l : Nat} {v s : m Unit}
theorem build (c : Laws h g o i.ptr p l v s) (ok : CheckedRole.Valid i.helper)
    (x : Nat) (hx : x < 2^64) (k : Nat → Trace) :
    play (layer h (dispatch i h g)) (.request pair [x,o.user] k) .ready =
      play (layer h (dispatch i h g)) (k (o.vec [x,o.user])) .ready := by
  have bound : ∀ j, j < 2 → localArgs [x,o.user] j < 2^64 := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact hx
    · exact c.userBound
  obtain ⟨out,exec,words,_⟩ := WasmKeyMemory.checked ok _ (fun _ => 0) bound
  rw [privateCall _ _ _ rfl]
  have eq : dispatch i h g pair [x,o.user] = pure (o.vec [x,o.user]) := by
    simp only [dispatch,↓reduceIte,keyCall,exec,List.length_cons,List.length_nil,
      true_and,words,c.vector]
    rfl
  rw [eq,pure_bind]

def execute (i : Image) (h : Host m) (g : Calls m) (a p l : Nat) :=
  play (layer h (dispatch i h g)) (frame i a p l) .ready

theorem agreement (ok : accepts i = true) (c : Laws h g o i.ptr p l v s)
    (hp : p % 2^32 = 4) (hl : l % 2^32 = 4) :
    execute i h g o.user p l = (do v; s; pure 2) := by
  obtain ⟨valid,eq⟩ := sound ok _ _ _ c.address hp hl
  let f := dispatch i h g
  rw [execute,eq,requests,longKey,play,host h f fromBytes (by decide),c.literal]
  simp only [IndexedFrames.withKey,pure_bind,build c valid _ c.versionBound]
  rw [play,host h f write (by decide),c.first]
  simp only [bind_assoc,pure_bind,build c valid key (by decide)]
  simp only [record,play,host h (dispatch i h g) newMap (by decide),
    host h (dispatch i h g) insert (by decide),host h (dispatch i h g) write (by decide),
    c.blank,c.points,c.level,c.second,pure_bind,bind_assoc]
end ScoreWrite
