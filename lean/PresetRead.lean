import RenewRequired
import ListedRead
namespace PresetRead
open WasmExecution WasmDecode WasmStorage
open WasmExpr (pack)
open CountFrames (longKey literal literal_run fromBytes)
open IndexedFrames (pair ttl withKey)
open CountImage (Image initial)
open CheckedRole (dispatch Host Helper localArgs)
open CheckedCount (KeyReady hostCall)
open WasmKeyMemory (Memory)
open CheckedView (call const_run)
open RankFrames (load)
open ListedRead (Source eval)
open RenewRequired (slots)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
structure Entry where
  main : CheckedRemoval.Function
  cls : Nat
  key : String
  deriving DecidableEq
def reviewed : Entry :=
  let token := ("value","token","Address",0)
  let done := ("value","done","bool",0)
  ⟨("is_preset_completed",[("token","Address")],
    [("stmt","let","done",1),("builtin","@present","bool",1),
     ("read","#finalized","Option<Unit>",1),token,("stmt","$if","",1),done,
     ("stmt","extend","finalized",3),token,("value","501120","u32",0),
     ("value","518400","u32",0),("stmt","$end","",0),("stmt","return","",1),done]),
   1,"PresetCompleted"⟩
def text := "PresetCompleted".toUTF8.toList
def decode := CountImage.decodeAt "is_preset_completed" 1 8 12
def renew (i : Image) := literal i.ptr 15 i.idx ++
  [(32,0),(16,i.links.helper),(66,1),(66,pack 501120),(66,pack 518400),(16,i.links.extend),(26,0)]
def branch (i : Image) := [(34,2),(167,0),(4,64)] ++ renew i ++ [(11,0),(32,2)]
def ops (i : Image) := RemovalCallers.addr 0 ++ (literal i.ptr 15 i.idx ++
  ((32,0)::(16,i.links.helper)::(34,1)::(66,1)::(16,i.links.has)::branch i))
def accepts (i : Image) := CountImage.checks i 15 text && i.code == (2,ops i ++ [(11,0)])
def trace (i : Image) (a : Nat) : Trace := Id.run do
  let (11,0)::rev := i.code.2.reverse | return .invalid
  return run (slots i) 29 rev.reverse [] (localArgs [a])
def after (ptr a b : Nat) := longKey ptr 15 a fun k =>
  .request ttl [k,1,pack 501120,pack 518400] fun _ => .result b
def requests (ptr a : Nat) := longKey ptr 15 a fun k => .request hasKey [k,1] fun b =>
  if b%2^32 = 0 then .result b else after ptr a b
theorem choose (i : Image) (b : Nat) (l : Locals) :
    run (slots i) 15 (branch i) [b] l = if b%2^32 = 0 then .result b else
      run (slots i) 12 (renew i ++ [(32,2)]) [] (update l 2 b) := rfl
theorem sound {i : Image} (ok : accepts i = true) (a : Nat) (tag : a &&& 255 = 77) :
    KeyReady 15 text i.helper i.ptr (initial i) ∧ trace i a = requests i.ptr a := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨ready,h,sym⟩ := CountImage.checked _ _ _ ok.1
  refine ⟨ready,?_⟩
  let is := slots i
  let l := localArgs [a]
  have start : trace i a = run is 29 (ops i) [] l := by simp [trace,ok.2,is,l]
  rw [start,ops,RemovalCallers.addr_run is 22 0 l _ tag,literal_run sym 20,requests,longKey]
  apply congrArg (Trace.request _ _)
  funext name
  rw [load is 19,call h.1 18 _ _ _ rfl,withKey]
  apply congrArg (Trace.request _ _)
  funext k
  rw [SetterFrames.tee is 17,const_run is 16,call h.2.1 15 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext b
  rw [choose]
  split
  · rfl
  rw [renew,List.append_assoc,literal_run sym 9,after,longKey]
  apply congrArg (Trace.request _ _)
  funext name
  simp only [List.cons_append,List.nil_append]
  rw [load is 8,call h.1 7 _ _ _ rfl,withKey]
  apply congrArg (Trace.request _ _)
  funext v
  rw [const_run is 6,const_run is 5,const_run is 4,call h.2.2.2 3 _ _ _ rfl]
  rfl
theorem ends (ptr a : Nat) : RankFrames.Ends (requests ptr a) := by
  refine .request fun _ _ => .request fun _ _ => .request fun _ _ => ?_
  split
  · exact .result
  · exact .request fun _ _ => .request fun _ _ => .request fun _ _ => .result
variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure Laws (s : Source m) (h : Host m) (a name vec : Nat) : Prop where
  tag : a &&& 255 = 77
  keyBound : name < 2^64
  argBound : a < 2^64
  symbol : ∀ st mem p, p+15 ≤ 65536 → CheckedCount.bytes mem p 15 = text →
    h.call fromBytes [pack p,pack 15] (st,mem) = pure (name,st,mem)
  vector : ∀ st mem p, p+16 ≤ 65536 → WasmKeyMemory.slice mem p 2 = [name,a] →
    h.call WasmKeyMemory.fromMemory [pack p,pack 2] (st,mem) = pure (vec,st,mem)
  probe : ∀ mem, h.call hasKey [vec,1] (.probe,mem) =
    (do let v ← s.present; pure (v.toNat,.read,mem))
  extend : ∀ mem, h.call ttl [vec,1,pack 501120,pack 518400] (.read,mem) =
    (do s.renew; pure (2,.read,mem))
theorem agreement {s : Source m} {h : Host m} {a name vec ptr : Nat}
    {d : Helper} {mem : Memory} (c : Laws s h a name vec) (ready : KeyReady 15 text d ptr mem) :
    play (dispatch pair h d) (requests ptr a) (.probe,mem) = (do return (← eval s).toNat) := by
  obtain ⟨out,ok,eq⟩ := CheckedCount.buildPair ready .probe
    (fun k => .request hasKey [k,1] fun b => if b%2^32 = 0 then .result b else after ptr a b)
    c.keyBound c.argBound (c.symbol _ _ _) (c.vector _)
  rw [requests,eq]
  simp only [play,hostCall h d hasKey (by decide),c.probe,bind_assoc,pure_bind,eval]
  apply congrArg (Bind.bind _)
  funext hit
  cases hit with
  | false => simp [play]
  | true =>
    obtain ⟨_,_,again⟩ := CheckedCount.buildPair ok .read
      (fun k => .request ttl [k,1,pack 501120,pack 518400] fun _ => .result 1)
      c.keyBound c.argBound (c.symbol _ _ _) (c.vector _)
    simp [after,again,play,hostCall h d ttl (by decide),c.extend]
end PresetRead
