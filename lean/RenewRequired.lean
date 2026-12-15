import CountImage
import RemovalCallers
import CheckedRemoval
import RequiredRead
namespace RenewRequired
open WasmExecution WasmDecode WasmStorage
open WasmExpr (pack)
open CountFrames (longKey literal literal_run fromBytes)
open IndexedFrames (pair ttl)
open CountImage (Image initial)
open CheckedRole (dispatch Host Helper localArgs)
open CheckedCount (KeyReady hostCall)
open WasmKeyMemory (Memory)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Entry where
  main : CheckedRemoval.Function
  view : Bool
  cls : Nat
  key : String
  error : Nat
  deriving DecidableEq
def reviewed (slot : String) : Entry :=
  let token := ("value","token","Address",0)
  ⟨("get_compliance_address",[("token","Address")],
    [("stmt","let","controller",1),("require","ComplianceNotSet","Address",1),
     ("read","#" ++ slot,"Option<Address>",1),token,("stmt","extend",slot,3),token,
     ("value","501120","u32",0),("value","518400","u32",0),
     ("stmt","return","",1),("value","controller","Address",0)]),false,1,"Compliance",398⟩
def text := "Compliance".toUTF8.toList
def decode := CountImage.decodeAt "get_compliance_address" 1 8 12
def read : RequiredRead.Read := ⟨1,2,3,1,77,398⟩
abbrev slots (i : Image) := IndexedImage.slots i.toImage
def links (i : Image) : RenounceFrames.Links :=
  ⟨⟨0,0,i.links.has,i.links.get⟩,i.idx,0,0,(slots i).idxOf MemberFrames.fail,0,0,0⟩
def renew (i : Image) := literal i.ptr 10 i.idx ++
  [(32,0),(16,i.links.helper),(66,1),(66,pack 501120),(66,pack 518400),
   (16,i.links.extend),(26,0),(32,3)]
def ops (i : Image) := RemovalCallers.addr 0 ++ (literal i.ptr 10 i.idx ++
  ((32,0)::(16,i.links.helper)::RequiredRead.ops (links i) read (renew i)))
def accepts (i : Image) := CountImage.checks i 10 text &&
  (slots i)[(links i).abort]? == some MemberFrames.fail &&
  i.code == (3,ops i ++ [(11,0)])
def trace (i : Image) (a : Nat) : Trace := Id.run do
  let (11,0)::rev := i.code.2.reverse | return .invalid
  return run (slots i) 39 rev.reverse [] (localArgs [a])
def after (ptr a w : Nat) := longKey ptr 10 a fun k =>
  .request ttl [k,1,pack 501120,pack 518400] fun _ => .result w
def requests (ptr a : Nat) := longKey ptr 10 a fun k => RequiredRead.requests read k (after ptr a)
theorem sound {i : Image} (ok : accepts i = true) (a : Nat) (tag : a &&& 255 = 77) :
    KeyReady 10 text i.helper i.ptr (initial i) ∧ trace i a = requests i.ptr a := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨checks,fail⟩,code⟩ := ok
  obtain ⟨ready,h,sym⟩ := CountImage.checked _ _ _ checks
  refine ⟨ready,?_⟩
  let is := slots i
  let l := localArgs [a]
  have start : trace i a = run is 39 (ops i) [] l := by simp [trace,code,is,l]
  rw [start,ops,RemovalCallers.addr_run is 32 0 l _ tag,show 32+1 = 30+3 by rfl,
    literal_run sym 30,requests,longKey]
  apply congrArg (Trace.request _ _)
  funext name
  rw [RankFrames.load is 29,CheckedView.call h.1 28 _ _ _ rfl,IndexedFrames.withKey]
  apply congrArg (Trace.request _ _)
  funext k
  rw [RequiredRead.runLinked (p := links i) h.2.1 h.2.2.1 fail _ _ _ _ 12]
  apply congrArg (RequiredRead.requests _ _)
  funext w
  rw [renew,literal_run sym 9,after,longKey]
  apply congrArg (Trace.request _ _)
  funext name
  rw [RankFrames.load is 8,CheckedView.call h.1 7 _ _ _ rfl,IndexedFrames.withKey]
  apply congrArg (Trace.request _ _)
  funext v
  rw [CheckedView.const_run is 6,CheckedView.const_run is 5,CheckedView.const_run is 4,
    CheckedView.call h.2.2.2 3 _ _ _ rfl]
  rfl

theorem ends (ptr a : Nat) : RankFrames.Ends (requests ptr a) :=
  .request fun _ _ => .request fun k _ => RequiredRead.ends read k _ fun _ =>
    .request fun _ _ => .request fun _ _ => .request fun _ _ => .result

variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure Source (m : Type → Type) where
  get : m (Option String)
  reject : m String
  extend : m Unit
def eval (s : Source m) : m String := do
  match ← s.get with
  | none => s.reject
  | some w => s.extend; pure w

structure Laws (s : Source m) (h : Host m) (a name vec : Nat) (addr : String → Nat) : Prop where
  tag : a &&& 255 = 77
  keyBound : name < 2^64
  argBound : a < 2^64
  symbol : ∀ st mem p, p+10 ≤ 65536 → CheckedCount.bytes mem p 10 = text →
    h.call fromBytes [pack p,pack 10] (st,mem) = pure (name,st,mem)
  vector : ∀ st mem p, p+16 ≤ 65536 → WasmKeyMemory.slice mem p 2 = [name,a] →
    h.call WasmKeyMemory.fromMemory [pack p,pack 2] (st,mem) = pure (vec,st,mem)
  probe : ∀ mem, h.call hasKey [vec,1] (.probe,mem) =
    (do let v ← s.get
        pure (v.isSome.toNat,(v.map CheckedRole.ReadStage.cached).getD .read,mem))
  fail : ∀ mem, h.call MemberFrames.fail [MemberFrames.errorWord 398] (.read,mem) =
    (do let _ ← s.reject; pure (2,.read,mem))
  fetch : ∀ w mem, h.call WasmStorage.fetch [vec,1] (.cached w,mem) = pure (addr w,.read,mem)
  address : ∀ w, addr w &&& 255 = 77
  extend : ∀ mem, h.call ttl [vec,1,pack 501120,pack 518400] (.read,mem) =
    (do s.extend; pure (2,.read,mem))

theorem agreement {s : Source m} {h : Host m} {a name vec ptr : Nat} {addr : String → Nat}
    {d : Helper} {mem : Memory} (c : Laws s h a name vec addr)
    (stop : ∀ f g : String → m Nat, (s.reject >>= f) = (s.reject >>= g))
    (ready : KeyReady 10 text d ptr mem) :
    play (dispatch pair h d) (requests ptr a) (.probe,mem) = (do return addr (← eval s)) := by
  obtain ⟨out,ok,eq⟩ := CheckedCount.buildPair ready .probe
    (fun k => RequiredRead.requests read k (after ptr a)) c.keyBound c.argBound
    (c.symbol _ _ _) (c.vector _)
  rw [requests,eq]
  simp only [RequiredRead.requests,read,play,hostCall h d hasKey (by decide),c.probe,
    bind_assoc,pure_bind,eval]
  apply congrArg (Bind.bind _)
  funext hit
  cases hit with
  | none =>
    simp only [Option.isSome_none,Bool.toNat_false,Nat.zero_mod,↓reduceIte,Option.map_none,
      Option.getD_none,TransferBranches.abort,play,hostCall h d MemberFrames.fail (by decide),
      c.fail,bind_assoc,pure_bind]
    exact stop _ _
  | some w =>
    obtain ⟨_,_,again⟩ := CheckedCount.buildPair ok .read
      (fun k => .request ttl [k,1,pack 501120,pack 518400] fun _ => .result (addr w))
      c.keyBound c.argBound (c.symbol _ _ _) (c.vector _)
    simp [hostCall h d fetch (by decide),c.fetch,c.address,after,again,play,
      hostCall h d ttl (by decide),c.extend]
end RenewRequired
