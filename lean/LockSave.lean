import LockFold
import LockRuntime
namespace LockSave
open WasmDecode WasmExecution
open WasmExpr (pack)
open CountFrames (fromBytes)
open MemberFrames (newMap insert)
open SingletonSeeds (module)
open CheckedView (push)
open RankFrames (triple Ends)
set_option maxRecDepth 16384
set_option maxHeartbeats 500000
def slots : List Import := LockMath.imports ++ List.replicate 6 ([],[],0) ++
  [SupplyPreset.probe,([],[],0),LockFold.sumFn] ++ List.replicate 15 ([],[],0) ++
  [ListedWrite.gate] ++ List.replicate 28 ([],[],0) ++ [triple]
def field : Ops := [(66,pack 35),(66,pack 12),(16,3)]
def eventOps : Ops := [(16,10),(66,pack 92),(66,pack 19),(16,3),(16,11),(32,0),(16,11),
  (32,1),(16,11),(16,8)] ++ field ++ [(32,9),(16,9),(16,12),(26,0),(66,2)]
def writeOps : Ops := [(16,8)] ++ field ++ [(32,9),(16,9),(66,LockDetails.locks),(32,2),
  (16,9),(66,1),(16,4),(26,0)] ++ eventOps
def ops : Ops := [(32,5),(33,9),(66,pack 47),(66,pack 13),(16,3),(32,0),(32,1),(16,86)] ++ writeOps
def event (a b z : Nat) := Trace.request CheckedView.vector [] fun v =>
  .request fromBytes [pack 92,pack 19] fun name => .request push [v,name] fun t =>
    .request push [t,a] fun u => .request push [u,b] fun topics =>
      .request newMap [] fun m => .request fromBytes [pack 35,pack 12] fun total =>
        .request insert [m,total,z] fun data => .request SetterFrames.event [topics,data] fun _ => .result 2
def write (a b v z k : Nat) := Trace.request newMap [] fun m =>
  .request fromBytes [pack 35,pack 12] fun total => .request insert [m,total,z] fun t =>
    .request insert [t,LockDetails.locks,v] fun record =>
      .request SetterFrames.write [k,record,1] fun _ => event a b z
def effect (a b v z : Nat) := Trace.request fromBytes [pack 47,pack 13] fun name =>
  .request triple [name,a,b] fun k => write a b v z k
def frame (f : Nat) := frames (module slots) f []
theorem event_run (l : Locals) :
    frame 19 eventOps [] l = event (l 0) (l 1) (l 9) := rfl
theorem write_step (f k : Nat) (l : Locals) :
    frame (f+12) writeOps [k] l = (Trace.request newMap [] fun m =>
    .request fromBytes [pack 35,pack 12] fun total => .request insert [m,total,l 9] fun t =>
      .request insert [t,LockDetails.locks,l 2] fun record =>
        .request SetterFrames.write [k,record,1] fun _ => frame f eventOps [] l) := rfl
theorem write_run (k : Nat) (l : Locals) :
    frame 31 writeOps [k] l = write (l 0) (l 1) (l 2) (l 9) k := by
  simp only [write_step 19,event_run,write]
theorem effect_run (l : Locals) :
    frame 39 ops [] l = effect (l 0) (l 1) (l 2) (l 5) := by
  refine Eq.trans (b := Trace.request fromBytes [pack 47,pack 13] fun name =>
    .request triple [name,l 0,l 1] fun k => frame 31 writeOps [k] (update l 9 (l 5))) ?_ ?_
  · rfl
  simp only [write_run,effect]
  rfl
theorem ends (a b v z : Nat) : Ends (effect a b v z) := by
  iterate 16 refine .request fun _ _ => ?_
  exact .result
theorem fold_run (l : Locals) (n : Nat) (bound : n < 2^32) :
    ∃ next, frame (n*23+54) (LockFold.entryOps ops) [] l =
      .request EmptySeeds.lengthFn [l 2] next ∧
      next (pack n) = LockFold.walk LockFold.sumFn (l 2) (effect (l 0) (l 1) (l 2)) n 0 11 := by
  apply LockFold.preset slots rfl rfl rfl ops 39 n bound
  intro u ha hb hv
  rw [← ha,← hb,← hv]
  exact effect_run u
end LockSave
