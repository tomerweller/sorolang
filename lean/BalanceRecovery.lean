import BalanceTransfer
namespace BalanceRecovery
open WasmDecode WasmExecution
open WasmExpr (pack)
open BalanceMath (imports)
open RankFrames (load Ends)
open CheckedView (call const_run vector push)
open AssetCall (invokeFn)
open CountFrames (fromBytes)
open TransferBranches (guardOps guard_run)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
def decode (idx : Nat) (bs md : Bytes) : Option Body := do
  let d ← ExportSlice.directory md bs
  let f ← d.lookup (d.imports.length+idx)
  let s ← RemovalImage.decode bs md
  let some triple := s.triple | none
  guard (d.imports == imports && f.arity == 2 &&
    RenounceImage.literal d.data 89 16 "get_recovered_to" &&
    RenounceImage.literal d.data 105 15 "stored_identity" &&
    120 ≤ s.pair.ptr && 120 ≤ triple.ptr)
  return f.code
def send (ptr n : Nat) (tail : Ops) : Ops :=
  (32,0)::(66,pack ptr)::(66,pack n)::(16,3)::(16,9)::tail
def invoke (tail : Ops) : Ops := (16,10)::(16,20)::tail
def selectWallet : Ops :=
  [(32,4),(66,2),(82,0),(4,126),(32,4),(34,5),(66,2),(81,0),(4,64),(0,0),(11,0),
   (32,5),(5,0),(32,1),(11,0)]
def optional : Ops :=
  [(34,2),(34,3),(66,2),(82,0),(4,64),(32,3),(66,255),(131,0),(66,77),(82,0),
   (4,64),(0,0),(11,0),(11,0),(32,2),(33,4)]
def finish := invoke (guardOps 6 77)
def identity := send 105 15 (selectWallet ++ finish)
def ops := send 89 16 ((32,1)::invoke (optional ++ identity))
def accepts (b : Body) := b == (5,ops ++ [(11,0)])
def trace (b : Body) (a w : Nat) := run imports 60 b.2.dropLast [] (CheckedRole.localArgs [a,w])
def query (a w ptr n : Nat) (next : Nat → Trace) :=
  Trace.request fromBytes [pack ptr,pack n] fun name => .request vector [] fun v =>
    .request push [v,w] fun args => .request invokeFn [a,name,args] next
def lookup (a w : Nat) := query a w 105 15 fun y => if y &&& 255 = 77 then .result y else .trap
def requests (a w : Nat) := query a w 89 16 fun y =>
  if y = 2 then lookup a w else if y &&& 255 = 77 then lookup a y else .trap
theorem query_run (f ptr n w : Nat) (l : Locals) (pre tail : Ops) (next : Nat → Trace)
    (step : ∀ name v, ∃ u g, run imports f pre [v,name,l 0] l =
      run imports (g+2) (invoke tail) [w,v,name,l 0] u ∧
      ∀ y, run imports g tail [y] u = next y) :
    run imports (f+5) (send ptr n pre) [] l = query (l 0) w ptr n next := by
  rw [send,load _ (f+4),const_run _ (f+3),const_run _ (f+2),query]
  refine (SetterFrames.keep (is := imports) (i := 3) (fn := fromBytes) rfl (f+1)
    _ [pack n,pack ptr] [l 0] l rfl).trans ?_
  apply congrArg (Trace.request _ _)
  funext name
  refine (SetterFrames.keep (is := imports) (i := 9) (fn := vector) rfl f
    _ [] [name,l 0] l rfl).trans ?_
  apply congrArg (Trace.request _ _)
  funext v
  obtain ⟨u,g,h,k⟩ := step name v
  rw [h,invoke]
  refine (SetterFrames.keep (is := imports) (i := 10) (fn := push) rfl (g+1)
    _ [w,v] [name,l 0] u rfl).trans ?_
  apply congrArg (Trace.request _ _)
  funext args
  rw [call (is := imports) (i := 20) (fn := invokeFn) rfl g _ _ _ rfl]
  exact congrArg (Trace.request _ _) (funext k)
theorem selected (f : Nat) (l : Locals) (s : List Nat) (tail : Ops) :
    run imports (f+10) (selectWallet ++ tail) s l =
      if l 4 = 2 then run imports (f+5) tail (l 1::s) l
      else run imports f tail (l 4::s) (update l 5 (l 4)) := by
  refine Eq.trans (b := if (if l 4 = 2 then 0 else 1 : Nat) = 0 then
    run imports (f+5) tail (l 1::s) l else
    if (if l 4 = 2 then 1 else 0 : Nat) = 0 then
      run imports f tail (l 4::s) (update l 5 (l 4)) else .trap) ?_ ?_
  · rfl
  by_cases h : l 4 = 2 <;> simp [h]
theorem result (f y : Nat) (l : Locals) :
    run imports (f+8) (guardOps 6 77) [y] l =
      if y &&& 255 = 77 then .result y else .trap := by
  rw [← List.append_nil (guardOps 6 77),guard_run _ (f+1)]
  rfl
theorem identity_run (f : Nat) (l : Locals) :
    run imports (f+25) identity [] l = lookup (l 0) (if l 4 = 2 then l 1 else l 4) := by
  apply query_run (f+20) _ _ _ _ _ (guardOps 6 77)
  intro name v
  rw [selected (f+10)]
  split
  · exact ⟨l,f+13,rfl,fun y => result (f+5) y l⟩
  · exact ⟨update l 5 (l 4),f+8,rfl,fun y => result f y _⟩
def saved (l : Locals) (y : Nat) := update (update (update l 2 y) 3 y) 4 y
theorem optional_run (f y : Nat) (l : Locals) (tail : Ops) :
    run imports (f+13) (optional ++ tail) [y] l =
      if y = 2 then run imports (f+6) tail [] (saved l y)
      else if y &&& 255 = 77 then run imports f tail [] (saved l y) else .trap := by
  refine Eq.trans (b := if (if y = 2 then 0 else 1 : Nat) = 0 then
    run imports (f+6) tail [] (saved l y) else
    if (if y &&& 255 = 77 then 0 else 1 : Nat) = 0 then
      run imports f tail [] (saved l y) else .trap) ?_ ?_
  · rfl
  by_cases h : y = 2 <;> by_cases t : y &&& 255 = 77 <;> simp [h,t]
theorem sound {b : Body} (ok : accepts b = true) (a w : Nat) :
    trace b a w = requests a w := by
  simp only [accepts,beq_iff_eq] at ok
  simp only [trace,ok,List.dropLast_concat]
  let l := CheckedRole.localArgs [a,w]
  apply query_run 55 89 16 w l ((32,1)::invoke (optional ++ identity)) (optional ++ identity)
  intro name v
  refine ⟨l,52,load imports 54 _ _ _ _,?_⟩
  intro y
  rw [optional_run 39,identity_run 20,identity_run 14]
  change (if y = 2 then lookup a (if y = 2 then w else y)
    else if y &&& 255 = 77 then lookup a (if y = 2 then w else y) else .trap) = _
  by_cases h : y = 2 <;> simp [h]
theorem ends {b : Body} (ok : accepts b = true) (a w : Nat) : Ends (trace b a w) := by
  have done (v : Nat) : Ends (lookup a v) := by
    refine .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ => ?_
    split
    · exact .result
    · exact .trap
  rw [sound ok]
  refine .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun y _ => ?_
  split
  · exact done w
  split
  · exact done y
  · exact .trap
end BalanceRecovery
