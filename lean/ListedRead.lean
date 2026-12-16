import RemovalRuntime
namespace ListedRead
open WasmDecode WasmExecution WasmStorage
open IndexedFrames (pair probe renew withKey ttl)
open CheckedRole (Helper Valid localArgs Host machine)
open WasmExpr (pack)
open WasmKeyMemory (Memory)
open RemovalCallers (addr addr_run)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512

structure Entry where
  main : CheckedRemoval.Function
  index : Nat
  helper : CheckedRemoval.Function
  cls : Nat
  key : String
  deriving DecidableEq

def account := ("value","account","Address",0)
def reviewed (j : Nat) : Entry :=
  ⟨("allowed",[("account","Address")],[("stmt","return","",1),("branch","if:","bool",3),
    ("builtin","@present","bool",1),("read","#listed","Option<Unit>",1),account,
    ("call","@renew","bool",1),account,("value","false","bool",0)]),j,
   ("renew",[("account","Address")],[("stmt","extend","listed",3),account,
    ("value","501120","u32",0),("value","518400","u32",0),("stmt","return","",1),
    ("value","true","bool",0)]),1,"Allowed"⟩
def wrapper : CheckedRemoval.Function :=
  ("is_authorized",[("account","Address"),("_token","Address")],
    [("stmt","return","",1),("call","@allowed","bool",1),account])

def key := WasmExpr.shortSymbol "Allowed"
def check : Import := ([],[1],1)
def bump : Import := ([],[2],1)
structure Image where
  slots : List Import
  links : IndexedFrames.Links
  helper : Helper
  reader : Nat
  renewal : Nat
  main : Body
  aux : Body
  outer : Body

def decode (index : Nat) (bs md : Bytes) : Option Image := do
  let dir ← ExportSlice.directory md bs
  let r ← dir.exports.lookup "allowed".toUTF8.toList
  let is := dir.imports
  let j := is.length + index
  let main ← dir.lookup r
  let aux ← dir.lookup j
  let outer ← dir.lookup (← dir.exports.lookup "is_authorized".toUTF8.toList)
  guard (main.arity == 1 && aux.arity == 1 && outer.arity == 2 && !(is.any fun x => x.1.isEmpty))
  let k ← RemovalImage.atCall main.code 10
  let helper ← RemovalImage.helper dir k 2
  let slots := is ++ dir.arities.zipIdx.map fun (n,l) =>
    let i := is.length+l
    if i == r then check else if i == j then bump else if i == k then pair else ([],[255],n)
  return ⟨slots,⟨k,is.idxOf hasKey,is.idxOf fetch,is.idxOf ttl⟩,helper,r,j,main.code,aux.code,outer.code⟩

def branch (j : Nat) : Ops := [(4,126),(32,0),(16,j),(5,0),(66,0),(11,0)]
def readOps (i : Image) := addr 0 ++ (probe i.links key 1 ++ branch i.renewal)
def bumpOps (i : Image) := renew i.links key 501120 518400 ++ [(66,1)]
def outerOps (i : Image) := addr 0 ++ (addr 1 ++ [(32,0),(16,i.reader)])
def accepts (i : Image) :=
  let p := i.links
  i.slots[p.helper]? == some pair && i.slots[p.has]? == some hasKey &&
  i.slots[p.get]? == some fetch && i.slots[p.extend]? == some ttl &&
  i.slots[i.reader]? == some check && i.slots[i.renewal]? == some bump &&
  WasmKeyMemory.check i.helper.imports 2 i.helper.body == some i.helper.ptr &&
  i.main == (1,readOps i ++ [(11,0)]) && i.aux == (0,bumpOps i ++ [(11,0)]) &&
  i.outer == (0,outerOps i ++ [(11,0)])

def frame (i : Image) (body : Body) (args : List Nat) : Trace := Id.run do
  let (11,0)::rev := body.2.reverse | return .invalid
  return run i.slots 20 rev.reverse [] (localArgs args)
def query (x : Nat) := withKey key x fun k => .request hasKey [k,1] fun b =>
  if b%2^32 = 0 then .result 0 else .request bump [x] Trace.result
def extend (x : Nat) := withKey key x fun k =>
  .request ttl [k,1,pack 501120,pack 518400] fun _ => .result 1
structure Runs (i : Image) (x : Nat) : Prop where
  valid : Valid i.helper
  main : frame i i.main [x] = query x
  aux : frame i i.aux [x] = extend x
  outer : ∀ y, y &&& 255 = 77 → frame i i.outer [x,y] = .request check [x] Trace.result

variable {i : Image} {x : Nat}
theorem sound (ok : accepts i = true) (tag : x &&& 255 = 77) : Runs i x := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,valid⟩,main⟩,aux⟩,outer⟩ := ok
  have links : IndexedFrames.Linked i.slots i.links := ⟨a,b,c,d⟩
  refine ⟨valid,?_,?_,?_⟩
  · simp [frame,main]
    rw [readOps,addr_run _ 13 0 (localArgs [x]) _ tag,IndexedFrames.probe_run links 7,query]
    apply congrArg (withKey _ _)
    funext k
    apply congrArg (Trace.request _ _)
    funext w
    refine Eq.trans (b := if w%2^32 = 0 then Trace.result 0 else
      run i.slots 5 [(16,i.renewal)] [x] (update (localArgs [x]) 1 k)) ?_ ?_
    · rfl
    rw [CheckedView.call f 4 _ _ _ rfl]
    rfl
  · simp [frame,aux]
    rw [bumpOps,IndexedFrames.renew_run links 12]
    rfl
  · intro y hy
    simp [frame,outer]
    rw [outerOps,addr_run _ 13 0 (localArgs [x,y]) _ tag,addr_run _ 7 1 (localArgs [x,y]) _ hy,
      RankFrames.load i.slots 7,CheckedView.call e 6 _ _ _ rfl]
    rfl

theorem ends (r : Runs i x) : RankFrames.Ends (frame i i.main [x]) ∧
    RankFrames.Ends (frame i i.aux [x]) := by
  rw [r.main,r.aux]
  refine ⟨.request fun _ _ => .request fun _ _ => ?_,.request fun _ _ => .request fun _ _ => .result⟩
  split
  · exact .result
  · exact .request fun _ _ => .result

variable {m : Type → Type} [Monad m] [LawfulMonad m]
def layer (h : Host m) (marker : Import) (fn : List Nat → Trace) : Host m :=
  {h with call := fun op args st => do
    if op = marker then return (← play h (fn args) st,st)
    h.call op args st}
def reader (i : Image) (h : Host m) := layer (machine h i.helper) bump (frame i i.aux)
def caller (i : Image) (h : Host m) := layer (reader i h) check (frame i i.main)
structure Source (m : Type → Type) where
  present : m Bool
  renew : m Unit
def eval (s : Source m) : m Bool := do
  if ← s.present then
    s.renew
    return true
  return false
structure Laws (s : Source m) (h : Host m) (x vec : Nat) : Prop where
  tag : x &&& 255 = 77
  bound : x < 2^64
  vector : ∀ mem p, p+16 ≤ 65536 → WasmKeyMemory.slice mem p 2 = [key,x] →
    h.call WasmKeyMemory.fromMemory [pack p,pack 2] (.probe,mem) = pure (vec,.probe,mem)
  present : ∀ mem, h.call hasKey [vec,1] (.probe,mem) =
    (do let b ← s.present; pure (b.toNat,.probe,mem))
  renew : ∀ mem, h.call ttl [vec,1,pack 501120,pack 518400] (.probe,mem) =
    (do s.renew; pure (2,.probe,mem))

variable {s : Source m} {h : Host m} {vec : Nat}
omit [LawfulMonad m] in
theorem build (c : Laws s h x vec) (r : Runs i x) (mem : Memory) :
    ∃ out, (machine h i.helper).call pair [key,x] (.probe,mem) = pure (vec,.probe,out) := by
  have bound : ∀ j, j < 2 → localArgs [key,x] j < 2^64 := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact show key < 2^64 by decide
    · exact c.bound
  obtain ⟨out,exec,words,_⟩ := WasmKeyMemory.checked r.valid _ mem bound
  refine ⟨out,?_⟩
  simp only [machine,CheckedRole.dispatch,↓reduceIte,exec]
  apply c.vector _ _ _ words
  have valid := r.valid
  unfold Valid WasmKeyMemory.check at valid
  split at valid
  · dsimp only at valid
    split at valid
    · rename_i good
      cases valid
      exact good.2.1
    · contradiction
  · contradiction

theorem agreement (c : Laws s h x vec) (r : Runs i x) (mem : Memory) :
    play (reader i h) (frame i i.main [x]) (.probe,mem) =
      (do return (← eval s).toNat) := by
  obtain ⟨out,k⟩ := build c r mem
  obtain ⟨last,k'⟩ := build c r out
  have mk : (reader i h).call pair [key,x] (.probe,mem) = _ := k
  have probeEq : (reader i h).call hasKey [vec,1] (.probe,out) = _ := c.present out
  have ttlEq : (machine h i.helper).call ttl [vec,1,pack 501120,pack 518400] (.probe,last) = _ :=
    c.renew last
  simp only [r.main,query,withKey,play,mk,pure_bind,probeEq,bind_assoc,eval]
  congr 1
  funext b
  cases b with
  | false => simp [play]
  | true =>
    have nested : (reader i h).call bump [x] (.probe,out) =
        (do return (← play (machine h i.helper) (extend x) (.probe,out),.probe,out)) := by
      simp [reader,layer,r.aux]
    simp only [Bool.toNat_true,show ¬ (1:Nat)%2^32 = 0 by decide,↓reduceIte,play,nested,
      extend,withKey,k',pure_bind,ttlEq,bind_assoc]
theorem forwarded (c : Laws s h x vec) (r : Runs i x) (mem : Memory) (y : Nat) (hy : y &&& 255 = 77) :
    play (caller i h) (frame i i.outer [x,y]) (.probe,mem) =
      (do return (← eval s).toNat) := by
  rw [r.outer y hy]
  simp [caller,layer,play,agreement c r]
end ListedRead
