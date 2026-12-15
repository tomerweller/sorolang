import CountryFrames
import SupplyRuntime
namespace PeriodWrite
open WasmDecode WasmExecution
open RemovalCallers (addr addr_run)
open RemovalImage (frame frame_run)
open ListedWrite (gate guarded guardOps guard_run)
open CheckedRole (localArgs)
open PresetMark (Image outer)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 512
structure Entry where
  setter : PresetMark.Entry
  fields : List (String × String)
  deriving DecidableEq
def reviewed (g : Nat) : Entry :=
  let a := ("value","token","Address",0)
  let w := ("value","period","u32",0)
  ⟨⟨⟨("set_lockup_period",[("token","Address"),("period","u32"),("operator","Address")],
    [("stmt","do","",1),("call","@authorize","void",1),("value","operator","Address",0),
     ("stmt","write","periods",2),a,w,("stmt","emit","",3),
     ("value","'lockup_period_set'","Symbol",0),a,("construct","@LockupPeriodSet","LockupPeriodSet",1),w]),
    1,"LockupPeriod"⟩,(PresetMark.reviewed g).auth,2000⟩,[("period","u32")]⟩
def decode (g : Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let s ← RemovalImage.decode bs md
  let j := d.imports.length+g
  let main ← d.lookup (← d.exports.lookup "set_lockup_period".toUTF8.toList)
  let auth ← d.lookup j
  guard (main.arity == 3 && auth.arity == 1)
  let key := RemovalImage.offset main.code 26
  let topic := RemovalImage.offset main.code 36
  let limit := max (key+12) (topic+17)
  guard (RenounceImage.literal d.data key 12 "LockupPeriod" &&
    RenounceImage.literal d.data topic 17 "lockup_period_set" && limit ≤ s.pair.ptr &&
    s.triple.all fun t => decide (limit ≤ t.ptr))
  return ⟨{s with slots := s.slots.set j gate},main.code,auth.code,j,key,topic⟩
def data (i : Image) : SupplyEffect.Data := ⟨i.key,12,i.topic,17,WasmExpr.shortSymbol "period"⟩
def ops (i : Image) := addr 0 ++ (CountryRead.number ++ (addr 2 ++
  (32,2)::(16,i.g)::(26,0)::SupplyEffect.ops i.shared.p (data i)))
def accepts (i : Image) :=
  let s := i.shared
  RemovalImage.linked s.slots s.p s.q && s.slots[i.g]? == some gate &&
  WasmKeyMemory.check s.pair.imports 2 s.pair.body == some s.pair.ptr &&
  i.auth == (0,guardOps s ++ [(11,0)]) && i.main == (0,ops i ++ [(11,0)])
structure Runs (i : Image) (a w x : Nat) : Prop where
  valid : CheckedRole.Valid i.shared.pair
  entry : frame i.shared i.main 44 [a,w,x] =
    .request gate [x] fun _ => SupplyEffect.requests (data i) a w
  auth : frame i.shared i.auth 22 [x] = guarded x
variable {i : Image} {a w x : Nat}
theorem sound (ok : accepts i = true) (ha : a &&& 255 = 77) (hw : w % 2^32 = 4)
    (hx : x &&& 255 = 77) : Runs i a w x := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨links,g⟩,valid⟩,auth⟩,entry⟩ := ok
  obtain ⟨p,q⟩ := RemovalImage.links links
  refine ⟨valid,?_,?_⟩
  · let l := localArgs [a,w,x]
    rw [frame_run _ _ _ _ _ _ entry,ops,addr_run _ 37 0 l _ ha,CountryChange.number_run _ 33 l hw,
      addr_run _ 26 2 l _ hx,RankFrames.load _ 26,CheckedView.call g 25 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext _
    rw [SetterFrames.drop_run _ 24,SupplyEffect.sound p 0]
    rfl
  · rw [frame_run _ _ _ _ _ _ auth]
    exact guard_run _ p q.auth (localArgs [x])
theorem ends (r : Runs i a w x) :
    RankFrames.Ends (frame i.shared i.main 44 [a,w,x]) ∧ RankFrames.Ends (frame i.shared i.auth 22 [x]) := by
  rw [r.entry,r.auth]
  refine ⟨.request fun _ _ => SupplyEffect.ends _ _ _,.request fun _ _ => ?_⟩
  split
  · exact .request fun _ _ => .trap
  · exact .request fun _ _ => .result
open RemovalRuntime
variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure Laws (s : ListedWrite.Source m) (h : Host m) (g : Calls m)
    (o : ListedWrite.Objects) (i : Image) (name emptyMap a w x : Nat) : Prop extends
    SupplyWrite.EffectLaws s.change s.emit h g o (data i) name emptyMap a w where
  token : a &&& 255 = 77
  fail : h.call MemberFrames.fail [MemberFrames.errorWord 2000] .ready = (do s.deny; pure (2,.ready))
  auth : h.call CheckedAdmin.auth [x] .ready = (do s.auth; pure (2,.ready))
theorem agreement {s : ListedWrite.Source m} {h : Host m} {g : Calls m}
    {o : ListedWrite.Objects} {name emptyMap : Nat}
    (c : Laws s h g o i name emptyMap a w x) (r : Runs i a w x)
    (rank : g.rank x ManagerUpgrade.role = (do return CheckedRank.encode (← s.rank)))
    (stop : ∀ k t : Unit → m Nat, (s.deny >>= k) = (s.deny >>= t)) :
    play (layer h (outer i h g)) (frame i.shared i.main 44 [a,w,x]) .ready =
      (do ListedWrite.authorize s; s.change; s.emit; pure 2) := by
  let f := outer i h g
  have gateEq : f gate [x] = (do ListedWrite.authorize s; pure 2) := by
    change play (layer h (base i.shared h g)) (frame i.shared i.auth 22 [x]) .ready = _
    rw [r.auth,ListedWrite.manager_eq i.shared s c.fail c.auth rank stop]
  change play (layer h f) _ _ = _
  rw [r.entry,privateCall _ _ _ rfl,gateEq]
  simp only [bind_assoc,pure_bind,SupplyWrite.write_eq c.toEffectLaws i.shared r.valid f rfl]
end PeriodWrite
