import RemovalEffects
namespace RemovalMove
open WasmExecution WasmDecode WasmStorage RemovalEffects
open CheckedView (call const_run)
open RankFrames (load withKey Builder)
open SetterFrames (tee drop_run write)
open TransferBranches (guardOps guard_run)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def reverseOps (p : Links) := rankOps 5 0 p.build ++ [(32,1),(66,1),(16,p.put),(26,0),(66,2)]
def replaceOps (p : Links) (d : Data) := memberOps p d.members 0 1 ++
  ((32,5)::(66,1)::(16,p.put)::(26,0)::reverseOps p)
def required (p : Links) (tail : Ops) := [(167,0),(4,126),(32,3),(66,1),(16,p.get)] ++
  (guardOps 4 77 ++ ([(5,0),(0,0),(11,0),(33,5)] ++ tail))
def ops (p : Links) (d : Data) := memberOps p d.members 0 2 ++
  ((34,3)::(66,1)::(16,p.has)::required p (replaceOps p d))

def replaced (b : Builder) (d : Data) (r i a : Nat) := memberKey d.members r i fun k =>
  .request write [k,a,1] fun _ => withKey b a r fun j => .request write [j,i,1] fun _ => .result 2
def requests (b : Builder) (d : Data) (r i last : Nat) := memberKey d.members r last fun k =>
  .request hasKey [k,1] fun hit => if hit%2^32 = 0 then .trap else
    .request fetch [k,1] fun a => if a &&& 255 = 77 then replaced b d r i a else .trap

def cost (p : Links) := 6+(RankFrames.make p.build).length
variable {is : List Import} {p : Links}
theorem replace_run (h : Linked is p) (d : Data) (l : Locals) :
    run is (cost p+15) (replaceOps p d) [] l = replaced p.build d (l 0) (l 1) (l 5) := by
  rw [replaceOps,member_run h (cost p+4),replaced]
  apply congrArg (memberKey _ _ _)
  funext k
  rw [load is (cost p+3),const_run is (cost p+2),call h.put (cost p+1) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  rw [drop_run is (cost p),reverseOps,cost,rank_run h.build 6]
  apply congrArg (withKey _ _ _)
  funext j
  exact call h.put 3 [(26,0),(66,2)] [1,l 1,j] l rfl

theorem branch (is : List Import) (p : Links) (f b : Nat) (tail : Ops) (l : Locals) :
    run is (f+4) (required p tail) [b] l =
      if b%2^32 = 0 then .trap else run is f ((16,p.get)::(guardOps 4 77 ++ (33,5)::tail))
        [1,l 3] l := rfl

theorem runs (h : Linked is p) (d : Data) (l : Locals) :
    run is (cost p+42) (ops p d) [] l = requests p.build d (l 0) (l 1) (l 2) := by
  let f := cost p
  rw [ops,member_run h (f+31),requests]
  apply congrArg (memberKey _ _ _)
  funext k
  rw [tee is (f+30),const_run is (f+29),call h.base.base.2.2.1 (f+28) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext b
  rw [branch is p (f+24),call h.base.base.2.2.2 (f+23) _ _ _ rfl]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext a
  rw [guard_run is (f+16),MemberFrames.setLocal is (f+15),replace_run h]
  rfl

theorem done (b : Builder) (d : Data) (r i last : Nat) : RankFrames.Ends (requests b d r i last) := by
  unfold requests memberKey MemberFrames.withRecord IndexedFrames.withKey
  iterate 6 (apply Terminates.request; intro _ _)
  split
  · exact .trap
  apply Terminates.request
  intro a _
  split
  · unfold replaced memberKey MemberFrames.withRecord IndexedFrames.withKey
    iterate 6 (apply Terminates.request; intro _ _)
    exact RankFrames.key_done _ _ _ _ fun _ => .request fun _ _ => .result
  · exact .trap
end RemovalMove
