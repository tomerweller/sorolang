import SupplyEffect
import EmptyHook
namespace SupplyWrite
open WasmDecode WasmExecution
open RemovalCallers (addr addr_run)
open RemovalImage (frame frame_run)
open ListedWrite (gate guarded guardOps guard_run)
open CheckedRole (localArgs)
open RankFrames (load)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 512
structure Entry where
  setter : PresetMark.Entry
  invalid : Nat
  fields : List (String × String)
  deriving DecidableEq
inductive Mode where
  | supply | balance
def Mode.fn : Mode → String
  | .supply => "set_supply_limit"
  | .balance => "set_max_balance"
def Mode.key : Mode → String
  | .supply => "SupplyLimit"
  | .balance => "MaxBalance"
def Mode.field : Mode → String
  | .supply => "limit"
  | .balance => "max"
def Mode.topic : Mode → String
  | .supply => "supply_limit_set"
  | .balance => "max_balance_set"
def reviewed (mode : Mode) (g : Nat) : Entry :=
  let a := ("value","token","Address",0)
  let w := ("value",mode.field,"i128",0)
  let record := mode.key ++ "Set"
  ⟨⟨⟨(mode.fn,[("token","Address"),(mode.field,"i128"),("operator","Address")],
    [("stmt","do","",1),("call","@authorize","void",1),("value","operator","Address",0),
     ("stmt","check","InvalidAmount",1),("compare",">=","bool",2),w,("value","0i128","i128",0),
     ("stmt","write","limits",2),a,w,("stmt","emit","",3),
     ("value","'" ++ mode.topic ++ "'","Symbol",0),a,("construct","@" ++ record,record,1),w]),
    1,mode.key⟩,(PresetMark.reviewed g).auth,2000⟩,390,[(mode.field,"i128")]⟩
abbrev Image := PresetMark.Image
def decode (mode : Mode) (g : Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let s ← RemovalImage.decode bs md
  let j := d.imports.length+g
  let main ← d.lookup (← d.exports.lookup mode.fn.toUTF8.toList)
  let auth ← d.lookup j
  guard (main.arity == 3 && auth.arity == 1)
  let key := RemovalImage.offset main.code 54
  let topic := RemovalImage.offset main.code 64
  let limit := max (key+mode.key.utf8ByteSize) (topic+mode.topic.utf8ByteSize)
  guard (RenounceImage.literal d.data key mode.key.utf8ByteSize mode.key &&
    RenounceImage.literal d.data topic mode.topic.utf8ByteSize mode.topic && limit ≤ s.pair.ptr &&
    s.triple.all fun t => decide (limit ≤ t.ptr))
  return ⟨{s with slots := s.slots.set j gate},main.code,auth.code,j,key,topic⟩
def data (mode : Mode) (i : Image) : SupplyEffect.Data :=
  ⟨i.key,mode.key.utf8ByteSize,i.topic,mode.topic.utf8ByteSize,WasmExpr.shortSymbol mode.field⟩
def prefixOps (i : Image) (tail : Ops) :=
  let s := i.shared
  addr 0 ++ (EmptyHook.number ++ (addr 2 ++ (32,2)::(16,i.g)::(26,0)::(32,1)::
    (Nonnegative.compareOps 4 s.q.cmp ++ (Nonnegative.guardOps s.p.abort 390 ++ tail))))
def ops (mode : Mode) (i : Image) := prefixOps i (SupplyEffect.ops i.shared.p (data mode i))
def accepts (mode : Mode) (i : Image) :=
  let s := i.shared
  RemovalImage.linked s.slots s.p s.q && s.slots[i.g]? == some gate &&
  WasmKeyMemory.check s.pair.imports 2 s.pair.body == some s.pair.ptr &&
  i.auth == (0,guardOps s ++ [(11,0)]) && i.main == (2,ops mode i ++ [(11,0)])
def requests (mode : Mode) (i : Image) (a w x : Nat) := Trace.request gate [x] fun _ =>
  Nonnegative.test w 390 (SupplyEffect.requests (data mode i) a w)
structure Runs (mode : Mode) (i : Image) (a w x : Nat) : Prop where
  valid : CheckedRole.Valid i.shared.pair
  entry : frame i.shared i.main 63 [a,w,x] = requests mode i a w x
  auth : frame i.shared i.auth 22 [x] = guarded x
variable {i : Image} {a w x : Nat}
theorem prefix_run (ha : a &&& 255 = 77) (hw : EmptyHook.tagged w) (hx : x &&& 255 = 77)
    (p : RemovalEffects.Linked i.shared.slots i.shared.p)
    (q : RemovalCallers.Bound i.shared.slots i.shared.q)
    (g : i.shared.slots[i.g]? = some gate) (tail : Ops) (next : Trace)
    (entry : i.main = (2,prefixOps i tail ++ [(11,0)]))
    (done : ∀ k l, l 0 = a → l 1 = w → run i.shared.slots (k+24) tail [] l = next) :
    frame i.shared i.main 63 [a,w,x] =
      Trace.request gate [x] fun _ => Nonnegative.test w 390 next := by
  let l := localArgs [a,w,x]
  let u := update l 3 (l 1 &&& 255)
  rw [frame_run _ _ _ _ _ _ entry,prefixOps,addr_run _ 56 0 l _ ha,EmptyHook.number_run _ l _ hw 45,
    addr_run _ 39 2 u _ hx,load _ 39,CheckedView.call g 38 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext _
  rw [SetterFrames.drop_run _ 37,load _ 36]
  apply Nonnegative.guard_run q.cmp p.base.abort 21 4 w 390
  intro k
  rw [show 21+3+k = k+24 by omega]
  exact done k _ rfl rfl
variable {mode : Mode}
theorem sound (ok : accepts mode i = true) (ha : a &&& 255 = 77) (hw : EmptyHook.tagged w)
    (hx : x &&& 255 = 77) : Runs mode i a w x := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨links,g⟩,valid⟩,auth⟩,entry⟩ := ok
  obtain ⟨p,q⟩ := RemovalImage.links links
  refine ⟨valid,?_,?_⟩
  · apply prefix_run ha hw hx p q g _ _ entry
    intro k l a0 w1
    rw [SupplyEffect.sound p k,a0,w1]
  · rw [frame_run _ _ _ _ _ _ auth]
    exact guard_run _ p q.auth (localArgs [x])
theorem ends (r : Runs mode i a w x) :
    RankFrames.Ends (frame i.shared i.main 63 [a,w,x]) ∧ RankFrames.Ends (frame i.shared i.auth 22 [x]) := by
  rw [r.entry,r.auth]
  have bad : RankFrames.Ends (Nonnegative.denied 390) := .request fun _ _ => .trap
  constructor
  · refine .request fun _ _ => ?_
    unfold Nonnegative.test
    split
    · split
      · exact SupplyEffect.ends _ _ _
      · exact bad
    · refine .request fun _ _ => ?_
      split
      · exact SupplyEffect.ends _ _ _
      · exact bad
  · refine .request fun _ _ => ?_
    split
    · exact .request fun _ _ => .trap
    · exact .request fun _ _ => .result
end SupplyWrite
