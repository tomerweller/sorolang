import CheckedRank
namespace CountFrames
open WasmExecution WasmStorage WasmDecode IndexedFrames
open WasmExpr (pack)
open RankFrames (word word_run)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def fromBytes : Import := ([98],[106],2)
def literal (ptr len idx : Nat) : Ops := [(66,pack ptr),(66,pack len),(16,idx)]
def longKey (ptr len role : Nat) (k : Nat → Trace) :=
  Trace.request fromBytes [pack ptr,pack len] fun w => withKey w role k

variable {is : List Import} {p : Links} {idx : Nat}
theorem literal_run (link : is[idx]? = some fromBytes) (f ptr len : Nat)
    (tail : Ops) (l : Locals) :
    run is (f+3) (literal ptr len idx ++ tail) [] l =
      .request fromBytes [pack ptr,pack len] fun w => run is f tail [w] l :=
  CheckedView.call link f tail [pack len,pack ptr] l rfl

def probeAt (p : Links) (ptr idx j : Nat) (len : Nat := 17) := literal ptr len idx ++
  [(32,0),(16,p.helper),(34,j),(66,1),(16,p.has),(167,0)]
def extendAt (p : Links) (ptr idx : Nat) (len : Nat := 17)
    (threshold : Nat := 1537920) (target : Nat := 1555200) := literal ptr len idx ++
  [(32,0),(16,p.helper),(66,1),(66,pack threshold),(66,pack target),(16,p.extend),(26,0)]
def finalRead (p : Links) (ptr idx : Nat) := probeAt p ptr idx 3 ++
  ([(4,126),(32,3),(66,1),(16,p.get)] ++ word ++ [(5,0),(66,4),(11,0)])
def caller (p : Links) (ptr idx : Nat) : Ops :=
  (32,0)::(guardOps 1 ++ (probeAt p ptr idx 2 ++ ((4,64)::(extendAt p ptr idx ++
    ((11,0)::finalRead p ptr idx)))))

def finish (ptr r : Nat) := longKey ptr 17 r fun k =>
  .request hasKey [k,1] fun b => if b%2^32 = 0 then .result 4 else
    .request fetch [k,1] fun w => if w%2^32 = 4 then .result w else .trap
def count (ptr r : Nat) := longKey ptr 17 r fun k =>
  .request hasKey [k,1] fun b => if b%2^32 = 0 then finish ptr r else
    longKey ptr 17 r fun v =>
      .request ttl [v,1,pack 1537920,pack 1555200] fun _ => finish ptr r

theorem probeAt_run (h : Linked is p) (link : is[idx]? = some fromBytes)
    (f ptr j : Nat) (tail : Ops) (l : Locals) (len : Nat := 17) :
    run is (f+9) (probeAt p ptr idx j len ++ tail) [] l =
      longKey ptr len (l 0) fun k => .request hasKey [k,1] fun b =>
        run is f tail [b%2^32] (update l j k) := by
  rw [probeAt,List.append_assoc,literal_run link (f+6)]
  unfold longKey
  apply congrArg (Trace.request _ _)
  funext w
  simp only [List.cons_append,List.nil_append,withKey]
  rw [RankFrames.load is (f+5),CheckedView.call h.1 (f+4) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext k
  exact CheckedView.call h.2.1 (f+1) ((167,0)::tail) [1,k] (update l j k) rfl

theorem extendAt_run (h : Linked is p) (link : is[idx]? = some fromBytes)
    (f ptr : Nat) (tail : Ops) (l : Locals) (len : Nat := 17)
    (threshold : Nat := 1537920) (target : Nat := 1555200) :
    run is (f+10) (extendAt p ptr idx len threshold target ++ tail) [] l =
      longKey ptr len (l 0) fun k => .request ttl [k,1,pack threshold,pack target] fun _ =>
        run is f tail [] l := by
  rw [extendAt,List.append_assoc,literal_run link (f+7)]
  unfold longKey
  apply congrArg (Trace.request _ _)
  funext w
  simp only [List.cons_append,List.nil_append,withKey]
  rw [RankFrames.load is (f+6),CheckedView.call h.1 (f+5) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext k
  exact CheckedView.call h.2.2.2 (f+1) ((26,0)::tail) [pack target,pack threshold,1,k] l rfl

theorem choose (is : List Import) (f i b : Nat) (l : Locals) :
    run is (f+3) ([(4,126),(32,3),(66,1),(16,i)] ++ word ++ [(5,0),(66,4),(11,0)]) [b] l =
      if b = 0 then Trace.result 4 else run is f ((16,i)::word) [1,l 3] l := rfl

theorem final_run (h : Linked is p) (link : is[idx]? = some fromBytes)
    (f ptr : Nat) (l : Locals) :
    run is (f+21) (finalRead p ptr idx) [] l = finish ptr (l 0) := by
  rw [finalRead,probeAt_run h link (f+12)]
  unfold finish longKey withKey
  iterate 3 (apply congrArg (Trace.request _ _); funext b)
  rw [choose is (f+9),CheckedView.call h.2.2.1 (f+8) _ _ _ rfl]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext w
  exact word_run is f w _

theorem cond_run (is : List Import) (p : Links) (ptr idx b : Nat) (l : Locals) :
    run is 32 ((4,64)::(extendAt p ptr idx ++ ((11,0)::finalRead p ptr idx))) [b] l =
      if b = 0 then run is 31 (finalRead p ptr idx) [] l
      else run is 31 (extendAt p ptr idx ++ finalRead p ptr idx) [] l := rfl

theorem count_run (h : Linked is p) (link : is[idx]? = some fromBytes)
    (ptr r : Nat) (tag : symbol r) :
    run is 52 (caller p ptr idx) [] (CheckedRole.localArgs [r]) = count ptr r := by
  have test : ((if r &&& 255 = 14 then 0 else 1 : Nat) &&&
      (if r &&& 255 = 74 then 0 else 1 : Nat)) = 0 := by
    rcases tag with a|a <;> rw [a] <;> rfl
  unfold CheckedRole.localArgs
  rw [caller,first is 51,guard_run is 40,ite_eq_left test,probeAt_run h link 32]
  unfold count longKey withKey
  iterate 3 (apply congrArg (Trace.request _ _); funext b)
  rw [cond_run,final_run h link 10,extendAt_run h link 21]
  simp only [final_run h link 0]
  <;> rfl

theorem done (ptr r : Nat) : RankFrames.Ends (count ptr r) := by
  have last : RankFrames.Ends (finish ptr r) := by
    unfold finish longKey withKey
    iterate 3 (apply Terminates.request; intro w _)
    split
    · exact .result
    apply Terminates.request
    intro w _
    split
    · exact .result
    · exact .trap
  unfold count longKey withKey
  iterate 3 (apply Terminates.request; intro w _)
  split
  · exact last
  · exact .request fun _ _ => .request fun _ _ => .request fun _ _ => last
end CountFrames
