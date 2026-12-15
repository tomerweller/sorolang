import SupplyRead
import ScoreRead
namespace PeriodRead
open WasmDecode WasmExecution WasmStorage
open WasmExpr (pack U)
open CountFrames (probeAt probeAt_run extendAt extendAt_run longKey fromBytes)
open IndexedFrames (Linked Links pair ttl withKey)
open CheckedRole (localArgs ReadStage Helper dispatch)
open CheckedCount (KeyReady hostCall Host result)
open CountImage (Image initial)
open SupplyRead (Source eval)
open WasmKeyMemory (Memory)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def reviewed : SupplyRead.Entry :=
  let token := ("value","token","Address",0)
  let read := ("read","#periods","Option<u32>",1)
  ⟨("get_lockup_period",[("token","Address")],
    [("stmt","$if","",1),("builtin","@present","bool",1),read,token,
     ("stmt","extend","periods",3),token,("value","501120","u32",0),("value","518400","u32",0),
     ("stmt","$end","",0),("stmt","return","",1),("default","@read_or","u32",2),
     read,token,("value","0","u32",0)]),1,"LockupPeriod"⟩
def text := "LockupPeriod".toUTF8.toList
def decode := SupplyRead.decode "get_lockup_period"
def lastOps (p : Links) (ptr idx : Nat) := probeAt p ptr idx 2 12 ++
  ([(4,126),(32,2),(66,1),(16,p.get)] ++ ScoreRead.word 3 ++ [(5,0),(66,4),(11,0)])
def ops (p : Links) (ptr idx : Nat) := RemovalCallers.addr 0 ++
  (probeAt p ptr idx 1 12 ++ ((4,64)::(extendAt p ptr idx 12 501120 518400 ++
    ((11,0)::lastOps p ptr idx))))
def accepts (i : Image) := CountImage.checks i 12 text &&
  i.code == (3,ops i.links i.ptr i.idx ++ [(11,0)])
def finish (ptr a : Nat) := longKey ptr 12 a fun k =>
  .request hasKey [k,1] fun b => if b%2^32 = 0 then .result 4 else
    .request fetch [k,1] fun w => if w%2^32 = 4 then .result w else .trap
def requests (ptr a : Nat) := longKey ptr 12 a fun k =>
  .request hasKey [k,1] fun b => if b%2^32 = 0 then finish ptr a else
    longKey ptr 12 a fun v =>
      .request ttl [v,1,pack 501120,pack 518400] fun _ => finish ptr a
theorem choose (is : List Import) (f i b : Nat) (l : Locals) :
    run is (f+3) ([(4,126),(32,2),(66,1),(16,i)] ++ ScoreRead.word 3 ++ [(5,0),(66,4),(11,0)]) [b] l =
      if b = 0 then Trace.result 4 else run is f ((16,i)::ScoreRead.word 3) [1,l 2] l := rfl
theorem last_run {is : List Import} {p : Links} {idx : Nat}
    (h : Linked is p) (link : is[idx]? = some fromBytes) (f ptr : Nat) (l : Locals) :
    run is (f+29) (lastOps p ptr idx) [] l = finish ptr (l 0) := by
  rw [lastOps,probeAt_run h link (f+20) _ _ _ _ 12]
  unfold finish longKey withKey
  iterate 3 (apply congrArg (Trace.request _ _); funext b)
  rw [choose is (f+17),CheckedView.call h.2.2.1 (f+16) _ _ _ rfl]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext w
  rw [← List.append_nil (ScoreRead.word 3),ScoreRead.word_run is 3 (f+10)]
  rfl
theorem cond_run (is : List Import) (p : Links) (ptr idx b : Nat) (l : Locals) :
    run is 40 ((4,64)::(extendAt p ptr idx 12 501120 518400 ++ ((11,0)::lastOps p ptr idx))) [b] l =
      if b = 0 then run is 39 (lastOps p ptr idx) [] l
      else run is 39 (extendAt p ptr idx 12 501120 518400 ++ lastOps p ptr idx) [] l := rfl
theorem sound {i : Image} (ok : accepts i = true) (a : Nat) (tag : a &&& 255 = 77) :
    KeyReady 12 text i.helper i.ptr (initial i) ∧ SupplyRead.trace i a = requests i.ptr a := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨ready,h,link⟩ := CountImage.checked _ _ _ ok.1
  refine ⟨ready,?_⟩
  let is := IndexedImage.slots i.toImage
  have start : SupplyRead.trace i a = run is 55 (ops i.links i.ptr i.idx) [] (localArgs [a]) := by
    simp [SupplyRead.trace,ok.2,is,RenewRequired.slots]
  rw [start,ops,RemovalCallers.addr_run is 48 0 (localArgs [a]) _ tag,probeAt_run h link 40 _ _ _ _ 12]
  unfold requests longKey withKey
  iterate 3 (apply congrArg (Trace.request _ _); funext b)
  rw [cond_run,last_run h link 10,extendAt_run h link 29 _ _ _ 12 501120 518400]
  simp only [last_run h link 0]
  <;> rfl
theorem ends (ptr a : Nat) : RankFrames.Ends (requests ptr a) := by
  have last : RankFrames.Ends (finish ptr a) := by
    refine .request fun _ _ => .request fun _ _ => .request fun _ _ => ?_
    split
    · exact .result
    refine .request fun _ _ => ?_
    split
    · exact .result
    · exact .trap
  refine .request fun _ _ => .request fun _ _ => .request fun _ _ => ?_
  split
  · exact last
  · exact .request fun _ _ => .request fun _ _ => .request fun _ _ => last
variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure Laws (s : Source m) (h : Host m) (a name vec : Nat) (bad : m (Option U)) : Prop where
  tag : a &&& 255 = 77
  bound : a < 2^64
  key : name < 2^64
  symbol : ∀ st mem p, p+12 ≤ 65536 → CheckedCount.bytes mem p 12 = text →
    h.call fromBytes [pack p,pack 12] (st,mem) = pure (name,st,mem)
  vector : ∀ st mem p, p+16 ≤ 65536 → WasmKeyMemory.slice mem p 2 = [name,a] →
    h.call WasmKeyMemory.fromMemory [pack p,pack 2] (st,mem) = pure (vec,st,mem)
  probe : ∀ mem, h.call hasKey [vec,1] (.probe,mem) =
    (do let b ← s.present; pure (b.toNat,.read,mem))
  renew : ∀ mem, h.call ttl [vec,1,pack 501120,pack 518400] (.read,mem) =
    (do s.renew; pure (2,.read,mem))
  read : ∀ mem, h.call hasKey [vec,1] (.read,mem) =
    (do let v ← CheckedRank.checked bad (← s.read)
        pure (v.isSome.toNat,(v.map ReadStage.cached).getD .read,mem))
  fetch : ∀ v mem, h.call WasmStorage.fetch [vec,1] (.cached v,mem) = pure (pack v.val,.read,mem)
variable {s : Source m} {h : Host m} {a name vec ptr : Nat}
  {bad : m (Option U)} {d : Helper} {mem : Memory}
theorem final_ok (c : Laws s h a name vec bad) (ok : KeyReady 12 text d ptr mem) :
    play (dispatch pair h d) (finish ptr a) (.read,mem) =
      (do let v ← s.read; result bad (v.getD 0)) := by
  obtain ⟨_,_,built⟩ := CheckedCount.buildPair ok .read (fun k =>
    .request hasKey [k,1] fun b => if b%2^32 = 0 then .result 4 else
      .request fetch [k,1] fun w => if w%2^32 = 4 then .result w else .trap)
    c.key c.bound (c.symbol _ _ _) (c.vector _)
  rw [finish,built]
  simp only [play,hostCall h d hasKey (by decide),c.read,bind_assoc,pure_bind]
  congr 1
  funext v
  cases v with
  | none => simp [CheckedRank.checked,play,result,pack]
  | some n =>
    unfold result
    simp only [Option.getD_some]
    congr 1
    funext hit
    cases hit with
    | none => simp [play,pack]
    | some x =>
      have tag : pack x.val % 2^32 = 4 := by unfold pack; omega
      simp [play,hostCall h d fetch (by decide),c.fetch,tag]
theorem agreement (c : Laws s h a name vec bad) (ok : KeyReady 12 text d ptr mem) :
    play (dispatch pair h d) (requests ptr a) (.probe,mem) =
      (do result bad (← eval s)) := by
  let extend := fun v => Trace.request ttl [v,1,pack 501120,pack 518400] fun _ => finish ptr a
  obtain ⟨_,ready,built⟩ := CheckedCount.buildPair ok .probe (fun k =>
    .request hasKey [k,1] fun b => if b%2^32 = 0 then finish ptr a else longKey ptr 12 a extend)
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
end PeriodRead
