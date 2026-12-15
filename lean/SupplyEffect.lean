import Nonnegative
import PresetMark
namespace SupplyEffect
open WasmDecode WasmExecution RemovalEffects
open WasmExpr (shortSymbol)
open CountFrames (literal literal_run longKey)
open CheckedView (call const_run)
open SetterFrames (keep drop_run)
open RankFrames (load)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Data where
  key : Nat
  keyLen : Nat
  topic : Nat
  len : Nat
  field : Nat
def eventOps (p : Links) (d : Data) :=
  RenounceFrames.make p.base d.topic d.len ++
    [(32,0),(16,p.append),(16,p.map),(66,d.field),(32,1),(16,p.add),(16,p.log),(26,0),(66,2)]
def ops (p : Links) (d : Data) :=
  literal d.key d.keyLen p.sym ++
    (32,0)::(16,p.pair)::(32,1)::(66,1)::(16,p.put)::(26,0)::eventOps p d
def emitted (d : Data) (a w : Nat) := RenounceFrames.vec d.topic d.len fun v =>
  .request CheckedView.push [v,a] fun t => .request MemberFrames.newMap [] fun m =>
    .request MemberFrames.insert [m,d.field,w] fun obj =>
      .request SetterFrames.event [t,obj] fun _ => .result 2
def requests (d : Data) (a w : Nat) := longKey d.key d.keyLen a fun k =>
  .request SetterFrames.write [k,w,1] fun _ => emitted d a w

variable {is : List Import} {p : Links}
theorem event_run (h : Linked is p) (f : Nat) (d : Data) (l : Locals) :
    run is (f+15) (eventOps p d) [] l = emitted d (l 0) (l 1) := by
  rw [eventOps,RenounceFrames.make_run h.base (f+10),emitted]
  apply congrArg (RenounceFrames.vec _ _)
  funext v
  rw [load _ (f+9),call h.base.base.2.1 (f+8) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext t
  refine Eq.trans (keep h.base.map (f+7) [(66,d.field),(32,1),(16,p.add),(16,p.log),(26,0),(66,2)]
    [] [t] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext m
  rw [const_run _ (f+6),load _ (f+5)]
  refine Eq.trans (keep h.add (f+4) [(16,p.log),(26,0),(66,2)] [l 1,d.field,m] [t] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext data
  exact call h.base.log (f+3) [(26,0),(66,2)] [data,t] l rfl
theorem sound (h : Linked is p) (f : Nat) (d : Data) (l : Locals) :
    run is (f+24) (ops p d) [] l = requests d (l 0) (l 1) := by
  rw [ops,literal_run h.base.sym (f+21),requests,longKey]
  apply congrArg (Trace.request _ _)
  funext name
  rw [load _ (f+20),call h.pair (f+19) _ _ _ rfl,IndexedFrames.withKey]
  apply congrArg (Trace.request _ _)
  funext k
  rw [load _ (f+18),const_run _ (f+17),call h.put (f+16) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext _
  rw [drop_run _ (f+15),event_run h f]
theorem ends (d : Data) (a w : Nat) : RankFrames.Ends (requests d a w) :=
  .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ =>
    .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ =>
    .request fun _ _ => .request fun _ _ => .result
end SupplyEffect
