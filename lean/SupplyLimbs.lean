import SupplyPresetRuntime
namespace SupplyHook
open WasmExecution WasmDecode SignedLimbs
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def sub : Import := ([105],[119],2)
def add : Import := ([105],[118],2)
def hi : Import := ([105],[56],1)
def lo : Import := ([105],[55],1)
def join4 : Import := ([105],[103],4)
def limb1 : Import := ([105],[108],1)
def limb3 : Import := ([105],[106],1)
def limb2 : Import := ([105],[107],1)
def limb0 : Import := ([105],[109],1)
def join2 : Import := ([105],[54],2)
def imports : List Import :=
  [([98],[105],2),MemberFrames.fail,CheckedAdmin.auth,CountFrames.fromBytes,
   SetterFrames.write,WasmStorage.hasKey,WasmStorage.fetch,IndexedFrames.ttl,WideCompare.cmp,
   CheckedView.vector,CheckedView.push,MemberFrames.newMap,MemberFrames.insert,SetterFrames.event,
   join2,sub,add,([118],[51],1),([118],[49],2),([118],[100],2),([118],[50],2),
   RenounceFrames.remove,RenounceFrames.lookup,([120],[56],0),RenounceFrames.ledger,
   WasmKeyMemory.fromMemory,hi,lo,join4,limb1,limb3,limb2,limb0]
def wideOps : Ops := [(32,0),(34,1),(66,255),(131,0),(66,11),(81,0),(4,126),
  (32,1),(66,2),(124,0),(5,0),(32,1),(16,26),(34,2),(66,63),(135,0),(32,2),(66,63),
  (135,0),(32,2),(32,1),(16,27),(16,28),(11,0)]
def checkHigh (j : Nat) : Ops :=
  [(32,1),(16,j),(32,2),(66,63),(135,0),(82,0),(4,64),(0,0),(11,0)]
def narrowOps : Ops := [(32,0),(34,1),(66,255),(131,0),(66,13),(81,0),(4,126),
  (32,1),(66,2),(125,0),(5,0),(32,1),(16,29),(33,2)] ++ checkHigh 30 ++ checkHigh 31 ++
  [(32,2),(32,1),(16,32),(16,14),(11,0)]
def sign (w : Nat) := shrSigned64 w 63
def widen (x : Nat) : Trace :=
  if x &&& 255 = 11 then .result ((x+2)%2^64) else
  .request hi [x] fun h => .request lo [x] fun l => .request join4 [sign h,sign h,h,l] Trace.result
def narrow (x : Nat) : Trace :=
  if x &&& 255 = 13 then .result (sub64 x 2) else
  .request limb1 [x] fun h => .request limb3 [x] fun a =>
  if a = sign h then .request limb2 [x] fun b =>
    if b = sign h then .request limb0 [x] fun l => .request join2 [h,l] Trace.result else .trap
  else .trap
def helper (body : Body) (x : Nat) : Trace := Id.run do
  let (11,0)::rev := body.2.reverse | return .invalid
  return run imports 40 rev.reverse [] (CheckedRole.localArgs [x])
def wideBranch (x : Nat) :=
  if (if x &&& 255 = 11 then 1 else 0 : Nat) = 0 then
    Trace.request hi [x] fun h => .request lo [x] fun l =>
      .request join4 [sign h,sign h,h,l] Trace.result
  else .result ((x+2)%2^64)
theorem wide_eq (x : Nat) : wideBranch x = widen x := by
  by_cases h : x &&& 255 = 11 <;> simp [wideBranch,widen,h]
def narrowBranch (x : Nat) :=
  if (if x &&& 255 = 13 then 1 else 0 : Nat) = 0 then
    Trace.request limb1 [x] fun h => .request limb3 [x] fun a =>
      if (if a = sign h then 0 else 1 : Nat) = 0 then .request limb2 [x] fun b =>
        if (if b = sign h then 0 else 1 : Nat) = 0 then
          .request limb0 [x] fun l => .request join2 [h,l] Trace.result else .trap
      else .trap
  else .result (sub64 x 2)
theorem narrow_eq (x : Nat) : narrowBranch x = narrow x := by
  unfold narrowBranch
  by_cases small : x &&& 255 = 13
  · simp [small,narrow]
  simp only [small,↓reduceIte,narrow]
  iterate 2 (apply congrArg (Trace.request _ _); funext a)
  rename_i h
  by_cases top : a = sign h
  · simp only [top,↓reduceIte]
    apply congrArg (Trace.request _ _)
    funext b
    by_cases mid : b = sign h <;> simp [mid]
  · simp [top]
theorem wide_run (x : Nat) : helper (2,wideOps ++ [(11,0)]) x = widen x :=
  Eq.trans (b := wideBranch x) rfl (wide_eq x)
theorem narrow_run (x : Nat) : helper (2,narrowOps ++ [(11,0)]) x = narrow x :=
  Eq.trans (b := narrowBranch x) rfl (narrow_eq x)
theorem helpersEnd (x : Nat) : RankFrames.Ends (widen x) ∧ RankFrames.Ends (narrow x) := by
  constructor
  · unfold widen
    split
    · exact .result
    · exact .request fun _ _ => .request fun _ _ => .request fun _ _ => .result
  · unfold narrow
    split
    · exact .result
    refine .request fun _ _ => .request fun _ _ => ?_
    split
    · refine .request fun _ _ => ?_
      split
      · exact .request fun _ _ => .request fun _ _ => .result
      · exact .trap
    · exact .trap
end SupplyHook
