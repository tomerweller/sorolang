import ListedRead
import RemovalAgreement
namespace ScopedRead
open WasmDecode WasmExecution WasmStorage
open WasmExpr (pack)
open RemovalImage (frame)
open RemovalEffects (Links Linked)
open RemovalCallers (addr addr_run)
open CheckedView (call const_run)
open RankFrames (load)
open ListedRead (Entry Source eval)
open RemovalRuntime (Host layer host privateCall)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def token := ("value","token","Address",0)
def user := ("value","user","Address",0)
def params := [("token","Address"),("user","Address")]
def reviewed (j : Nat) : Entry :=
  ⟨("is_user_allowed",params,[("stmt","return","",1),("branch","if:","bool",3),
    ("builtin","@present","bool",1),("read","#allowed","Option<Unit>",2),token,user,
    ("call","@renew","bool",2),token,user,("value","false","bool",0)]),j,
   ("renew",params,[("stmt","extend","allowed",4),token,user,
    ("value","501120","u32",0),("value","518400","u32",0),("stmt","return","",1),
    ("value","true","bool",0)]),1,"AllowedUser"⟩
def bump : Import := ([],[23],2)
structure Image where
  shared : RemovalImage.Image
  main : Body
  aux : Body
  renewal : Nat
  ttl : Nat
  ptr : Nat
def decode (index : Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let s ← RemovalImage.decode bs md
  let r ← d.exports.lookup "is_user_allowed".toUTF8.toList
  let j := d.imports.length+index
  let main ← d.lookup r
  let aux ← d.lookup j
  let ptr := RemovalImage.offset main.code 17
  guard (main.arity == 2 && aux.arity == 2 &&
    RenounceImage.literal d.data ptr 11 "AllowedUser" && ptr+11 ≤ s.pair.ptr &&
    s.triple.all fun t => decide (ptr+11 ≤ t.ptr))
  return ⟨{s with slots := s.slots.set j bump},main.code,aux.code,j,d.imports.idxOf IndexedFrames.ttl,ptr⟩
def make (p : Links) (ptr : Nat) (tail : Ops) :=
  RenounceFrames.make p.base ptr 11 ++ (32,0)::(16,p.append)::(32,1)::(16,p.append)::tail
def withKey (ptr a b : Nat) (k : Nat → Trace) :=
  RenounceFrames.vec ptr 11 fun t => .request CheckedView.push [t,a] fun u =>
    .request CheckedView.push [u,b] k
def mainOps (i : Image) := addr 0 ++ (addr 1 ++ make i.shared.p i.ptr
  [(34,2),(66,1),(16,i.shared.p.has),(167,0),(4,126),(32,0),(32,1),(16,i.renewal),
   (5,0),(66,0),(11,0)])
def auxOps (i : Image) := make i.shared.p i.ptr
  [(66,1),(66,pack 501120),(66,pack 518400),(16,i.ttl),(26,0),(66,1)]
def accepts (i : Image) :=
  let s := i.shared
  RemovalImage.linked s.slots s.p s.q && s.slots[i.renewal]? == some bump &&
  s.slots[i.ttl]? == some IndexedFrames.ttl &&
  i.main == (1,mainOps i ++ [(11,0)]) && i.aux == (0,auxOps i ++ [(11,0)])
def query (ptr a b : Nat) := withKey ptr a b fun k => .request hasKey [k,1] fun w =>
  if w%2^32 = 0 then .result 0 else .request bump [a,b] Trace.result
def extend (ptr a b : Nat) := withKey ptr a b fun k =>
  .request IndexedFrames.ttl [k,1,pack 501120,pack 518400] fun _ => .result 1

theorem make_run {is : List Import} {p : Links} (h : Linked is p)
    (f ptr : Nat) (tail : Ops) (l : Locals) :
    run is (f+9) (make p ptr tail) [] l =
      withKey ptr (l 0) (l 1) fun k => run is f tail [k] l := by
  rw [make,RenounceFrames.make_run h.base (f+4),withKey]
  apply congrArg (RenounceFrames.vec _ _)
  funext t
  rw [load _ (f+3),call h.base.base.2.1 (f+2) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext u
  rw [load _ (f+1),call h.base.base.2.1 f _ _ _ rfl]
  rfl
structure Runs (i : Image) (a b : Nat) : Prop where
  main : frame i.shared i.main 30 [a,b] = query i.ptr a b
  aux : frame i.shared i.aux 16 [a,b] = extend i.ptr a b
variable {i : Image} {a b : Nat}
theorem sound (ok : accepts i = true) (ha : a &&& 255 = 77) (hb : b &&& 255 = 77) :
    Runs i a b := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨linked,j⟩,ttl⟩,main⟩,aux⟩ := ok
  have h := (RemovalImage.links linked).1
  let l := CheckedRole.localArgs [a,b]
  constructor
  · rw [RemovalImage.frame_run _ _ _ _ _ _ main,mainOps,addr_run _ 23 0 l _ ha,
      addr_run _ 17 1 l _ hb,make_run h 9,query]
    apply congrArg (withKey _ _ _)
    funext k
    rw [SetterFrames.tee _ 8,const_run _ 7,call h.base.base.2.2.1 6 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext w
    refine Eq.trans (b := if w%2^32 = 0 then Trace.result 0 else
      run i.shared.slots 2 [(16,i.renewal)] [b,a] (update l 2 k)) ?_ ?_
    · rfl
    rw [call j 1 _ _ _ rfl]
    rfl
  · rw [RemovalImage.frame_run _ _ _ _ _ _ aux,auxOps,make_run h 7,extend]
    apply congrArg (withKey _ _ _)
    funext k
    rw [const_run _ 6,const_run _ 5,const_run _ 4,call ttl 3 _ _ _ rfl]
    rfl
theorem ends (r : Runs i a b) :
    RankFrames.Ends (frame i.shared i.main 30 [a,b]) ∧ RankFrames.Ends (frame i.shared i.aux 16 [a,b]) := by
  rw [r.main,r.aux]
  refine ⟨.request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ =>
    .request fun _ _ => .request fun _ _ => ?_,.request fun _ _ => .request fun _ _ =>
    .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ => .result⟩
  split
  · exact .result
  · exact .request fun _ _ => .result
structure Objects where
  empty : Nat
  sym : Nat
  first : Nat
  second : Nat
  key : Nat
variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure KeyLaws (h : Host m) (o : Objects) (ptr a b : Nat) : Prop where
  empty : h.call CheckedView.vector [] .ready = pure (o.empty,.ready)
  label : h.call CountFrames.fromBytes [pack ptr,pack 11] .ready = pure (o.sym,.ready)
  start : h.call CheckedView.push [o.empty,o.sym] .ready = pure (o.first,.ready)
  token : h.call CheckedView.push [o.first,a] .ready = pure (o.second,.ready)
  user : h.call CheckedView.push [o.second,b] .ready = pure (o.key,.ready)
structure Laws (s : Source m) (h : Host m) (o : Objects) (ptr a b : Nat) : Prop
    extends KeyLaws h o ptr a b where
  tokenTag : a &&& 255 = 77
  userTag : b &&& 255 = 77
  probe : h.call hasKey [o.key,1] .ready = (do return ((← s.present).toNat,.ready))
  renew : h.call IndexedFrames.ttl [o.key,1,pack 501120,pack 518400] .ready =
    (do s.renew; pure (2,.ready))
def localCall (i : Image) (h : Host m) : RemovalRuntime.Local m
  | ([],[23],2),args => play h (frame i.shared i.aux 16 args) .ready
  | _,_ => h.invalid
def reader (i : Image) (h : Host m) (a b : Nat) :=
  play (layer h (localCall i h)) (frame i.shared i.main 30 [a,b]) .ready
variable {h : Host m} {s : Source m} {o : Objects} {ptr : Nat}
theorem key_eq (c : KeyLaws h o ptr a b) (k : Nat → Trace) :
    play h (withKey ptr a b k) .ready = play h (k o.key) .ready := by
  simp only [withKey,RenounceFrames.vec,play,c.empty,c.label,c.start,c.token,c.user,pure_bind]
omit [LawfulMonad m] in
theorem lifted (c : KeyLaws h o ptr a b) (f : RemovalRuntime.Local m) :
    KeyLaws (layer h f) o ptr a b :=
  ⟨c.empty,c.label,c.start,c.token,c.user⟩
theorem agreement (c : Laws s h o i.ptr a b) (r : Runs i a b) :
    reader i h a b = (do return (← eval s).toNat) := by
  let f := localCall i h
  have aux : f bump [a,b] = (do s.renew; pure 1) := by
    change play h (frame i.shared i.aux 16 [a,b]) .ready = _
    rw [r.aux,extend,key_eq c.toKeyLaws]
    simp only [play,c.renew,bind_assoc,pure_bind]
  unfold reader
  rw [r.main,query,key_eq (lifted c.toKeyLaws f),play,host h f hasKey (by decide),c.probe]
  simp only [eval,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext hit
  cases hit
  · simp [play]
  simp only [Bool.toNat_true,show ¬ (1:Nat)%2^32 = 0 by decide,↓reduceIte,
    privateCall h f bump rfl,aux,bind_assoc,pure_bind,play]
end ScopedRead
