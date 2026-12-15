import SupplyRuntime
namespace SupplyPreset
open WasmExecution WasmDecode
open RemovalImage (frame frame_run)
open CheckedRole (localArgs)
open ListedWrite (gate guardOps guarded)
open RankFrames (load)
open CheckedView (call)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 512
structure Entry where
  main : PresetMark.Entry
  helper : Nat × CheckedRemoval.Function
  invalid : Nat
  completed : Nat
  fields : List (String × String)
  deriving DecidableEq
def reviewed (g u : Nat) : Entry :=
  let a := ("value","token","Address",0)
  let w := ("value","supply","i128",0)
  ⟨⟨⟨("preset_supply_count",[("token","Address"),("supply","i128"),("operator","Address")],
    [("stmt","do","",1),("call","@authorize","void",1),("value","operator","Address",0),
     ("stmt","check","InvalidAmount",1),("compare",">=","bool",2),w,("value","0i128","i128",0),
     ("stmt","check","PresetAlreadyCompleted",1),("logic","!","bool",1),
     ("call","@is_preset_completed","bool",1),a,("stmt","do","",1),("call","@update","void",2),a,w]),
    1,"SupplyCount"⟩,(PresetMark.reviewed g).auth,2000⟩,
    (u,"update",[("token","Address"),("supply","i128")],
      [("stmt","write","counts",2),a,w,("stmt","emit","",3),
       ("value","'supply_count_updated'","Symbol",0),a,
       ("construct","@SupplyCountUpdated","SupplyCountUpdated",1),w]),
    390,395,[("supply","i128")]⟩
def probe : Import := ([],[60],1)
def save : Import := ([],[61],2)
structure Image where
  setter : PresetMark.Image
  helper : Body
  readIndex : Nat
  updateIndex : Nat
def data (i : Image) : SupplyEffect.Data :=
  ⟨i.setter.key,11,i.setter.topic,20,WasmExpr.shortSymbol "supply"⟩
def decode (g u : Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let s ← RemovalImage.decode bs md
  let j := d.imports.length+g
  let k := d.imports.length+u
  let r ← d.exports.lookup "is_preset_completed".toUTF8.toList
  let main ← d.lookup (← d.exports.lookup "preset_supply_count".toUTF8.toList)
  let auth ← d.lookup j
  let helper ← d.lookup k
  guard (main.arity == 3 && auth.arity == 1 && helper.arity == 2)
  let key := RemovalImage.offset helper.code 0
  let topic := RemovalImage.offset helper.code 10
  let limit := max (key+11) (topic+20)
  guard (RenounceImage.literal d.data key 11 "SupplyCount" &&
    RenounceImage.literal d.data topic 20 "supply_count_updated" && limit ≤ s.pair.ptr &&
    s.triple.all fun t => decide (limit ≤ t.ptr))
  let slots := ((s.slots.set j gate).set r probe).set k save
  return ⟨⟨{s with slots := slots},main.code,auth.code,j,key,topic⟩,helper.code,r,k⟩
def tail (i : Image) : Ops :=
  (32,0)::(16,i.readIndex)::(80,0)::(Nonnegative.guardOps i.setter.shared.p.abort 395 ++
    [(32,0),(32,1),(16,i.updateIndex),(26,0),(66,2)])
def accepts (i : Image) :=
  let t := i.setter
  let s := t.shared
  RemovalImage.linked s.slots s.p s.q && s.slots[t.g]? == some gate &&
  s.slots[i.readIndex]? == some probe && s.slots[i.updateIndex]? == some save &&
  WasmKeyMemory.check s.pair.imports 2 s.pair.body == some s.pair.ptr &&
  t.auth == (0,guardOps s ++ [(11,0)]) &&
  t.main == (2,SupplyWrite.prefixOps t (tail i) ++ [(11,0)]) &&
  i.helper == (0,SupplyEffect.ops s.p (data i) ++ [(11,0)])
def after (a w : Nat) := Trace.request probe [a] fun b =>
  if b = 0 then .request save [a,w] fun _ => .result 2 else Nonnegative.denied 395
def requests (a w x : Nat) := Trace.request gate [x] fun _ => Nonnegative.test w 390 (after a w)
theorem zero (is : List Import) (k b : Nat) (ops : Ops) (l : Locals) :
    run is (k+1) ((80,0)::ops) [b] l =
    run is k ops [if b = 0 then 1 else 0] l := rfl
structure Runs (i : Image) (a w x : Nat) : Prop where
  valid : CheckedRole.Valid i.setter.shared.pair
  entry : frame i.setter.shared i.setter.main 63 [a,w,x] = requests a w x
  auth : frame i.setter.shared i.setter.auth 22 [x] = guarded x
  effect : frame i.setter.shared i.helper 24 [a,w] = SupplyEffect.requests (data i) a w
variable {i : Image} {a w x : Nat}
theorem sound (ok : accepts i = true) (ha : a &&& 255 = 77) (hw : EmptyHook.tagged w)
    (hx : x &&& 255 = 77) : Runs i a w x := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨links,g⟩,read⟩,write⟩,valid⟩,auth⟩,entry⟩,effect⟩ := ok
  obtain ⟨p,q⟩ := RemovalImage.links links
  refine ⟨valid,?_,?_,?_⟩
  · apply SupplyWrite.prefix_run ha hw hx p q g (tail i) (after a w) entry
    intro k l a0 w1
    rw [tail,load _ (k+23),call read (k+22) _ _ _ rfl,after,a0]
    apply congrArg (Trace.request _ _)
    funext b
    rw [zero _ (k+21),Nonnegative.decision p.base.abort (k+16) 395 _ _ (b = 0),
      load _ (k+18),load _ (k+17),call write (k+16) _ _ _ rfl,a0,w1]
    rfl
  · rw [frame_run _ _ _ _ _ _ auth]
    exact ListedWrite.guard_run _ p q.auth (localArgs [x])
  · rw [frame_run _ _ _ _ _ _ effect,SupplyEffect.sound p 0]
    rfl
theorem ends (r : Runs i a w x) :
    RankFrames.Ends (frame i.setter.shared i.setter.main 63 [a,w,x]) ∧
    RankFrames.Ends (frame i.setter.shared i.setter.auth 22 [x]) ∧
    RankFrames.Ends (frame i.setter.shared i.helper 24 [a,w]) := by
  rw [r.entry,r.auth,r.effect]
  have tailEnd : RankFrames.Ends (after a w) := by
    refine .request fun _ _ => ?_
    split
    · exact .request fun _ _ => .result
    · exact .request fun _ _ => .trap
  have bad : RankFrames.Ends (Nonnegative.denied 390) := .request fun _ _ => .trap
  refine ⟨.request fun _ _ => ?_,.request fun _ _ => ?_,SupplyEffect.ends _ _ _⟩
  · unfold Nonnegative.test
    split
    · split <;> assumption
    · refine .request fun _ _ => ?_
      split <;> assumption
  · split
    · exact .request fun _ _ => .trap
    · exact .request fun _ _ => .result
end SupplyPreset
