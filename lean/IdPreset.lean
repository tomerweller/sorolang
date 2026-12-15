import IdBalance
import SupplyPresetRuntime
namespace IdPreset
open WasmDecode WasmExecution
open CheckedRole (localArgs)
open CheckedView (call const_run)
open RankFrames (load triple Ends)
open RemovalImage (frame frame_run)
open RemovalCallers (addr addr_run)
open ListedWrite (gate guarded)
open SupplyPreset (probe)
open SetterFrames (drop_run keep)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 512
def reviewed (g u : Nat) : SupplyPreset.Entry :=
  let a := ("value","token","Address",0)
  let b := ("value","identity","Address",0)
  let w := ("value","balance","i128",0)
  ⟨⟨⟨("preset_id_balance",[("token","Address"),("identity","Address"),("balance","i128"),("operator","Address")],
    [("stmt","do","",1),("call","@authorize","void",1),("value","operator","Address",0),
     ("stmt","do","",1),("call","@preset","void",3),a,b,w]),
    1,"IdBalance"⟩,(PresetMark.reviewed g).auth,2000⟩,
    (u,"preset",[("token","Address"),("identity","Address"),("balance","i128")],
      [("stmt","check","InvalidAmount",1),("compare",">=","bool",2),w,("value","0i128","i128",0),
       ("stmt","check","PresetAlreadyCompleted",1),("logic","!","bool",1),
       ("call","@is_preset_completed","bool",1),a,("stmt","write","holdings",3),a,b,w,
       ("stmt","emit","",4),("value","'id_balance_preset'","Symbol",0),a,b,
       ("construct","@IdBalancePreset","IdBalancePreset",1),w]),
    390,395,[("balance","i128")]⟩
def preset : Import := ([],[80],3)
structure Image where
  setter : PresetMark.Image
  helper : Body
  readIndex : Nat
  updateIndex : Nat
  keyIndex : Nat
def decode (g u : Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let s ← RemovalImage.decode bs md
  let j := d.imports.length+g
  let k := d.imports.length+u
  let r ← d.exports.lookup "is_preset_completed".toUTF8.toList
  let main ← d.lookup (← d.exports.lookup "preset_id_balance".toUTF8.toList)
  let auth ← d.lookup j
  let helper ← d.lookup k
  guard (main.arity == 4 && auth.arity == 1 && helper.arity == 3)
  let .localKey idx := s.p.build | none
  let some aux := s.triple | none
  let topic := RemovalImage.offset helper.code 40
  guard (RenounceImage.literal d.data topic 17 "id_balance_preset" &&
    topic+17 ≤ aux.ptr && topic+17 ≤ s.pair.ptr)
  let slots := ((s.slots.set j gate).set r probe).set k preset
  return ⟨⟨{s with slots := slots},main.code,auth.code,j,0,topic⟩,helper.code,r,k,idx⟩
def number : Ops := [(32,2),(66,255),(131,0),(34,4),(66,11),(82,0),(32,4),
   (66,69),(82,0),(113,0),(4,64),(0,0),(11,0)]
def mainOps (i : Image) := addr 0 ++ (addr 1 ++ (number ++ (addr 3 ++
  [(32,3),(16,i.setter.g),(26,0),(32,0),(32,1),(32,2),(16,i.updateIndex),(26,0),(66,2)])))
def field := WasmExpr.shortSymbol "balance"
def eventOps (i : Image) :=
  let p := i.setter.shared.p
  RenounceFrames.make p.base i.setter.topic 17 ++
    [(32,0),(16,p.append),(32,1),(16,p.append),(16,p.map),(66,field),(32,2),(16,p.add),(16,p.log),(26,0),(66,2)]
def writeOps (i : Image) :=
  [(66,IdBalance.key),(32,0),(32,1),(16,i.keyIndex),(32,2),(66,1),(16,i.setter.shared.p.put),(26,0)] ++ eventOps i
def tail (i : Image) := (32,0)::(16,i.readIndex)::(80,0)::
  (Nonnegative.guardOps i.setter.shared.p.abort 395 ++ writeOps i)
def helperOps (i : Image) := (32,2)::(Nonnegative.compareOps 3 i.setter.shared.q.cmp ++
  (Nonnegative.guardOps i.setter.shared.p.abort 390 ++ tail i))
def accepts (i : Image) :=
  let t := i.setter
  let s := t.shared
  RemovalImage.linked s.slots s.p s.q && s.slots[t.g]? == some gate &&
  s.slots[i.readIndex]? == some probe && s.slots[i.updateIndex]? == some preset &&
  s.slots[i.keyIndex]? == some triple &&
  s.triple.any (fun d => WasmKeyMemory.check d.imports 3 d.body == some d.ptr) &&
  t.auth == (0,ListedWrite.guardOps s ++ [(11,0)]) &&
  t.main == (1,mainOps i ++ [(11,0)]) && i.helper == (1,helperOps i ++ [(11,0)])
def emitted (i : Image) (a b w : Nat) := RenounceFrames.vec i.setter.topic 17 fun v =>
  .request CheckedView.push [v,a] fun t => .request CheckedView.push [t,b] fun ts =>
    .request MemberFrames.newMap [] fun m => .request MemberFrames.insert [m,field,w] fun obj =>
      .request SetterFrames.event [ts,obj] fun _ => .result 2
def effect (i : Image) (a b w : Nat) := Trace.request triple [IdBalance.key,a,b] fun k =>
  .request SetterFrames.write [k,w,1] fun _ => emitted i a b w
def updateTrace (i : Image) (a b w : Nat) := Nonnegative.test w 390 (.request probe [a] fun t =>
  if t = 0 then effect i a b w else Nonnegative.denied 395)
def requests (a b w x : Nat) := Trace.request gate [x] fun _ =>
  .request preset [a,b,w] fun _ => .result 2
structure Links (i : Image) : Prop where
  p : RemovalEffects.Linked i.setter.shared.slots i.setter.shared.p
  q : RemovalCallers.Bound i.setter.shared.slots i.setter.shared.q
  auth : i.setter.shared.slots[i.setter.g]? = some gate
  read : i.setter.shared.slots[i.readIndex]? = some probe
  save : i.setter.shared.slots[i.updateIndex]? = some preset
  key : i.setter.shared.slots[i.keyIndex]? = some triple
  valid : ∃ d, i.setter.shared.triple = some d ∧ WasmKeyMemory.check d.imports 3 d.body = some d.ptr
  gateCode : i.setter.auth = (0,ListedWrite.guardOps i.setter.shared ++ [(11,0)])
  entry : i.setter.main = (1,mainOps i ++ [(11,0)])
  helper : i.helper = (1,helperOps i ++ [(11,0)])
variable {i : Image}
theorem links (ok : accepts i = true) : Links i := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨base,g⟩,r⟩,u⟩,k⟩,v⟩,auth⟩,main⟩,helper⟩ := ok
  obtain ⟨p,q⟩ := RemovalImage.links base
  refine ⟨p,q,g,r,u,k,?_,auth,main,helper⟩
  cases e : i.setter.shared.triple with
  | none => simp [e] at v
  | some d => exact ⟨d,rfl,by simpa [e] using v⟩
theorem event_run (h : Links i) (f : Nat) (l : Locals) :
    run i.setter.shared.slots (f+17) (eventOps i) [] l = emitted i (l 0) (l 1) (l 2) := by
  rw [eventOps,RenounceFrames.make_run h.p.base (f+12),emitted]
  apply congrArg (RenounceFrames.vec _ _)
  funext v
  rw [load _ (f+11),call h.p.base.base.2.1 (f+10) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext t
  rw [load _ (f+9),call h.p.base.base.2.1 (f+8) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext ts
  let p := i.setter.shared.p
  refine Eq.trans (keep h.p.base.map (f+7) [(66,field),(32,2),(16,p.add),(16,p.log),(26,0),(66,2)]
    [] [ts] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext m
  rw [const_run _ (f+6),load _ (f+5)]
  refine Eq.trans (keep h.p.add (f+4) [(16,p.log),(26,0),(66,2)] [l 2,field,m] [ts] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext data
  exact call h.p.base.log (f+3) [(26,0),(66,2)] [data,ts] l rfl
theorem write_run (h : Links i) (f : Nat) (l : Locals) :
    run i.setter.shared.slots (f+25) (writeOps i) [] l = effect i (l 0) (l 1) (l 2) := by
  simp only [writeOps,List.cons_append,List.nil_append]
  rw [const_run _ (f+24),load _ (f+23),load _ (f+22),call h.key (f+21) _ _ _ rfl,effect]
  apply congrArg (Trace.request _ _)
  funext k
  rw [load _ (f+20),const_run _ (f+19),call h.p.put (f+18) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext _
  rw [drop_run _ (f+17),event_run h f]
theorem update_run (h : Links i) (a b w : Nat) :
    frame i.setter.shared i.helper 43 [a,b,w] = updateTrace i a b w := by
  rw [frame_run _ _ _ _ _ _ h.helper,helperOps,load _ 42,updateTrace]
  apply Nonnegative.guard_run h.q.cmp h.p.base.abort 27 3 w 390
  intro k
  rw [show 27+3+k = k+30 by omega,tail,load _ (k+29),call h.read (k+28) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext t
  rw [SupplyPreset.zero _ (k+27),Nonnegative.decision h.p.base.abort (k+22) 395 _ _ (t = 0),
    write_run h k]
  rfl
theorem number_run (is : List Import) (l : Locals) (t : Ops) (tag : EmptyHook.tagged (l 2)) :
    run is 27 (number ++ t) [] l = run is 16 t [] (update l 4 (l 2 &&& 255)) := by
  let u := update l 4 (l 2 &&& 255)
  refine Eq.trans (b := if ((if l 2 &&& 255 = 11 then 0 else 1 : Nat) &&&
    (if u 4 = 69 then 0 else 1 : Nat)) = 0 then run is 16 t [] u else .trap) ?_ ?_
  · rfl
  rw [show u 4 = l 2 &&& 255 by simp [u,update]]
  unfold u
  rcases tag with h|h <;> rw [h] <;> rfl
theorem entry_run (h : Links i) (a b w x : Nat) (ha : a &&& 255 = 77) (hb : b &&& 255 = 77)
    (hw : EmptyHook.tagged w) (hx : x &&& 255 = 77) :
    frame i.setter.shared i.setter.main 39 [a,b,w,x] = requests a b w x := by
  let l := localArgs [a,b,w,x]
  let u := update l 4 (l 2 &&& 255)
  rw [frame_run _ _ _ _ _ _ h.entry,mainOps,addr_run _ 32 0 l _ ha,addr_run _ 26 1 l _ hb,
    number_run _ l _ hw,addr_run _ 9 3 u _ hx,load _ 9,call h.auth 8 _ _ _ rfl,requests]
  apply congrArg (Trace.request _ _)
  funext _
  rw [drop_run _ 7,load _ 6,load _ 5,load _ 4,call h.save 3 _ _ _ rfl]
  rfl
theorem auth_run (h : Links i) (x : Nat) :
    frame i.setter.shared i.setter.auth 22 [x] = guarded x := by
  rw [frame_run _ _ _ _ _ _ h.gateCode]
  exact ListedWrite.guard_run _ h.p h.q.auth (localArgs [x])
end IdPreset
