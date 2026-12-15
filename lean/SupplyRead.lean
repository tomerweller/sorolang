import PresetRead
import EmptyHook
import SignedLimbs
namespace SupplyRead
open WasmDecode WasmExecution WasmStorage
open CountFrames (probeAt probeAt_run extendAt extendAt_run longKey fromBytes)
open IndexedFrames (Linked Links pair ttl withKey)
open WasmExpr (pack)
open CountImage (Image initial)
open CheckedRole (localArgs ReadStage Helper dispatch)
open CheckedCount (KeyReady hostCall)
open WasmKeyMemory (Memory)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Entry := PresetRead.Entry
def reviewed (fn slot key : String) : Entry :=
  let token := ("value","token","Address",0)
  let read := ("read","#" ++ slot,"Option<i128>",1)
  ⟨(fn,[("token","Address")],
    [("stmt","$if","",1),("builtin","@present","bool",1),read,token,
     ("stmt","extend",slot,3),token,("value","501120","u32",0),("value","518400","u32",0),
     ("stmt","$end","",0),("stmt","return","",1),("default","@read_or","i128",2),
     read,token,("value","0i128","i128",0)]),1,key⟩

def guardWord : Ops := [(34,3),(66,255),(131,0),(34,4),(66,11),(82,0),(32,4),
  (66,69),(82,0),(113,0),(4,64),(0,0),(11,0),(32,3)]
def lastOps (p : Links) (ptr idx size : Nat) := probeAt p ptr idx 2 size ++
  ([(4,126),(32,2),(66,1),(16,p.get)] ++ guardWord ++ [(5,0),(66,11),(11,0)])
def ops (p : Links) (ptr idx size : Nat) := RemovalCallers.addr 0 ++
  (probeAt p ptr idx 1 size ++ ((4,64)::(extendAt p ptr idx size 501120 518400 ++
    ((11,0)::lastOps p ptr idx size))))
def decode (name : String) := CountImage.decodeAt name 1 8 12
def accepts (text : Bytes) (i : Image) := CountImage.checks i text.length text &&
  i.code == (4,ops i.links i.ptr i.idx text.length ++ [(11,0)])
def trace (i : Image) (a : Nat) : Trace := Id.run do
  let (11,0)::rev := i.code.2.reverse | return .invalid
  return run (RenewRequired.slots i) 55 rev.reverse [] (localArgs [a])
def checked (w : Nat) : Trace :=
  if w &&& 255 = 11 ∨ w &&& 255 = 69 then .result w else .trap
def finish (size ptr a : Nat) := longKey ptr size a fun k =>
  .request hasKey [k,1] fun b => if b%2^32 = 0 then .result 11 else
    .request fetch [k,1] checked
def requests (size ptr a : Nat) := longKey ptr size a fun k =>
  .request hasKey [k,1] fun b => if b%2^32 = 0 then finish size ptr a else
    longKey ptr size a fun v =>
      .request ttl [v,1,pack 501120,pack 518400] fun _ => finish size ptr a

theorem guard_run (is : List Import) (f w : Nat) (l : Locals) :
    run is (f+16) guardWord [w] l = checked w := by
  refine Eq.trans (b := if ((if w &&& 255 = 11 then 0 else 1 : Nat) &&&
    (if w &&& 255 = 69 then 0 else 1 : Nat)) = 0 then Trace.result w else .trap) ?_ ?_
  · rfl
  unfold checked
  by_cases a : w &&& 255 = 11 <;> by_cases b : w &&& 255 = 69 <;> simp [a,b]
theorem choose (is : List Import) (f i b : Nat) (l : Locals) :
    run is (f+3) ([(4,126),(32,2),(66,1),(16,i)] ++ guardWord ++ [(5,0),(66,11),(11,0)]) [b] l =
      if b = 0 then Trace.result 11 else run is f ((16,i)::guardWord) [1,l 2] l := rfl
variable {is : List Import} {p : Links} {idx size : Nat}
theorem last_run (h : Linked is p) (link : is[idx]? = some fromBytes)
    (f ptr : Nat) (l : Locals) :
    run is (f+29) (lastOps p ptr idx size) [] l = finish size ptr (l 0) := by
  rw [lastOps,probeAt_run h link (f+20) _ _ _ _ size]
  unfold finish longKey withKey
  iterate 3 (apply congrArg (Trace.request _ _); funext b)
  rw [choose is (f+17),CheckedView.call h.2.2.1 (f+16) _ _ _ rfl]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext w
  exact guard_run is f w _
theorem cond_run (is : List Import) (p : Links) (ptr idx b : Nat) (l : Locals) :
    run is 40 ((4,64)::(extendAt p ptr idx size 501120 518400 ++ ((11,0)::lastOps p ptr idx size))) [b] l =
      if b = 0 then run is 39 (lastOps p ptr idx size) [] l
      else run is 39 (extendAt p ptr idx size 501120 518400 ++ lastOps p ptr idx size) [] l := rfl
theorem sound {i : Image} {text : Bytes} (ok : accepts text i = true) (a : Nat)
    (tag : a &&& 255 = 77) :
    KeyReady text.length text i.helper i.ptr (initial i) ∧ trace i a = requests text.length i.ptr a := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨ready,h,link⟩ := CountImage.checked _ _ _ ok.1
  refine ⟨ready,?_⟩
  let is := IndexedImage.slots i.toImage
  have start : trace i a = run is 55 (ops i.links i.ptr i.idx text.length) [] (localArgs [a]) := by
    simp [trace,ok.2,is,RenewRequired.slots]
  rw [start,ops,RemovalCallers.addr_run is 48 0 (localArgs [a]) _ tag,
    probeAt_run h link 40 _ _ _ _ text.length]
  unfold requests longKey withKey
  iterate 3 (apply congrArg (Trace.request _ _); funext b)
  rw [cond_run,last_run h link 10,extendAt_run h link 29 _ _ _ text.length 501120 518400]
  simp only [last_run h link 0]
  <;> rfl
theorem ends (size ptr a : Nat) : RankFrames.Ends (requests size ptr a) := by
  have last : RankFrames.Ends (finish size ptr a) := by
    refine .request fun _ _ => .request fun _ _ => .request fun _ _ => ?_
    split
    · exact .result
    apply Terminates.request
    intro w _
    unfold checked
    split
    · exact .result
    · exact .trap
  refine .request fun _ _ => .request fun _ _ => .request fun _ _ => ?_
  split
  · exact last
  · exact .request fun _ _ => .request fun _ _ => .request fun _ _ => last

abbrev Amount := {n : Int // SignedLimbs.fits n}
abbrev Host (m : Type → Type) := Runtime m (ReadStage Amount × Memory)
structure Source (m : Type → Type) extends ListedRead.Source m where
  read : m (Option Int)
variable {m : Type → Type} [Monad m] [LawfulMonad m]
def eval (s : Source m) : m Int := do
  if ← s.present then s.renew
  return (← s.read).getD 0
def validate (bad : m Amount) (n : Int) : m Amount :=
  if h : -(2^127) ≤ n ∧ n < 2^127 then pure ⟨n,h⟩ else bad
def result (bad : m Amount) (enc : Int → Nat) (n : Int) : m Nat := do
  return enc (← validate bad n).val
structure Laws (s : Source m) (h : Host m) (text : Bytes) (a name vec : Nat)
    (enc : Int → Nat) (bad : m Amount) : Prop where
  tag : a &&& 255 = 77
  bound : a < 2^64
  key : name < 2^64
  immediate : ∀ n, SignedLimbs.small n → enc n = SignedLimbs.immediate n 11
  boxed : ∀ n : Amount, ¬ SignedLimbs.small n.val → enc n.val &&& 255 = 69
  symbol : ∀ st mem p, p+text.length ≤ 65536 → CheckedCount.bytes mem p text.length = text →
    h.call fromBytes [pack p,pack text.length] (st,mem) = pure (name,st,mem)
  vector : ∀ st mem p, p+16 ≤ 65536 → WasmKeyMemory.slice mem p 2 = [name,a] →
    h.call WasmKeyMemory.fromMemory [pack p,pack 2] (st,mem) = pure (vec,st,mem)
  probe : ∀ mem, h.call hasKey [vec,1] (.probe,mem) =
    (do let b ← s.present; pure (b.toNat,.read,mem))
  renew : ∀ mem, h.call ttl [vec,1,pack 501120,pack 518400] (.read,mem) =
    (do s.renew; pure (2,.read,mem))
  read : ∀ mem, h.call hasKey [vec,1] (.read,mem) =
    (do match ← s.read with
        | none => pure (0,.read,mem)
        | some n => pure (1,.cached (← validate bad n),mem))
  fetch : ∀ v mem, h.call WasmStorage.fetch [vec,1] (.cached v,mem) =
    pure (enc v.val,.read,mem)

variable {s : Source m} {h : Host m} {text : Bytes} {a name vec ptr : Nat}
  {enc : Int → Nat} {bad : m Amount} {d : Helper} {mem : Memory}
omit [LawfulMonad m] in
theorem tag_ok (c : Laws s h text a name vec enc bad) (v : Amount) :
    checked (enc v.val) = .result (enc v.val) := by
  unfold checked
  apply ite_eq_left
  by_cases small : SignedLimbs.small v.val
  · left
    rw [c.immediate _ small,SignedLimbs.immediate,show (255 : Nat) = 2^8-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  · exact .inr (c.boxed v small)
theorem final_ok (c : Laws s h text a name vec enc bad) (ok : KeyReady text.length text d ptr mem) :
    play (dispatch pair h d) (finish text.length ptr a) (.read,mem) =
      (do let v ← s.read; result bad enc (v.getD 0)) := by
  obtain ⟨_,_,built⟩ := CheckedCount.buildPair ok .read (fun k =>
    .request hasKey [k,1] fun b => if b%2^32 = 0 then .result 11 else
      .request fetch [k,1] checked) c.key c.bound (c.symbol _ _ _) (c.vector _)
  rw [finish,built]
  simp only [play,hostCall h d hasKey (by decide),c.read,bind_assoc]
  apply congrArg (Bind.bind _)
  funext v
  cases v with
  | none =>
    simp [play,result,validate,c.immediate 0 (by unfold SignedLimbs.small; decide),
      SignedLimbs.immediate]
  | some n =>
    simp [play,result,hostCall h d fetch (by decide),c.fetch,tag_ok c]
theorem agreement (c : Laws s h text a name vec enc bad) (ok : KeyReady text.length text d ptr mem) :
    play (dispatch pair h d) (requests text.length ptr a) (.probe,mem) =
      (do result bad enc (← eval s)) := by
  let extend := fun v => Trace.request ttl [v,1,pack 501120,pack 518400] fun _ => finish text.length ptr a
  obtain ⟨out,ready,built⟩ := CheckedCount.buildPair ok .probe (fun k =>
    .request hasKey [k,1] fun b => if b%2^32 = 0 then finish text.length ptr a else longKey ptr text.length a extend)
    c.key c.bound (c.symbol _ _ _) (c.vector _)
  unfold extend at built
  rw [requests,built]
  simp only [play,hostCall h d hasKey (by decide),c.probe,eval,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext hit
  cases hit
  · simp [final_ok c ready]
  · obtain ⟨_,lastOk,again⟩ := CheckedCount.buildPair ready .read extend
      c.key c.bound (c.symbol _ _ _) (c.vector _)
    unfold extend at again
    simp [again,play,hostCall h d ttl (by decide),c.renew,final_ok c lastOk]
end SupplyRead
