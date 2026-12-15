import BalanceRuntime
namespace BalanceMath
open WasmDecode WasmExecution
open SupplyHook (join2 limit sub add arithmetic le leOps)
open RankFrames (load Ends)
open CheckedView (call const_run)
open WideCompare (saved)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
def storeOps : Ops := [(66,IdBalance.key),(32,0),(32,1),(16,86),(32,7)] ++ save
def guard (tail : Ops) : Ops := [(80,0),(4,64),(66,MemberFrames.errorWord 393),(16,1),(0,0),(11,0)] ++ tail
def rejectOps := guard storeOps
def compareOps : Ops := (leOps 8 393 []).take 18
def capOps : Ops := (32,7)::(32,0)::(16,40)::(compareOps ++ (173,0)::rejectOps)
def chooseOps : Ops := [(33,7),(32,3),(167,0),(4,126),(66,1),(5,0),(32,7),(32,0),(16,40)] ++
  compareOps ++ (173,0)::(11,0)::rejectOps
def increaseOps : Ops := [(32,4),(16,87),(32,2),(16,87),(16,19),(16,88)] ++ chooseOps
def roomOps : Ops := [(32,2),(66,2^63-1),(66,2^64-1),(16,17),(16,87),(32,4),(16,87),(16,18),(16,88)] ++
  leOps 5 391 increaseOps
def creditOps := (32,0)::(32,1)::(16,41)::(33,4)::roomOps
def creditImage (idx : Nat) (bs md : Bytes) : Option Debit := do
  let i ← decode bs md
  let d ← ExportSlice.directory md bs
  let f ← d.lookup (d.imports.length + idx)
  _root_.guard (f.arity == 4)
  return ⟨i,f.code⟩
def validCredit (d : Debit) := accepts d.math && d.code == (6,creditOps ++ [(11,0)])
def credit (d : Debit) (a b w : Nat) (ex : Bool) :=
  run slots 77 d.code.2.dropLast [] (CheckedRole.localArgs [a,b,w,ex.toNat])
def store (a b z : Nat) := Trace.request RankFrames.triple [IdBalance.key,a,b] fun k => write k z
def cap (a b z : Nat) := Trace.request limit [a] fun c => le z c 393 (store a b z)
def increase (a b w n ex : Nat) := arithmetic add n w fun z =>
  if ex % 2^32 = 0 then cap a b z else store a b z
def room (a b w n ex : Nat) := Trace.request join2 [2^63-1,2^64-1] fun mx =>
  arithmetic sub mx n fun r => le w r 391 (increase a b w n ex)
def creditRequests (a b w ex : Nat) := Trace.request holding [a,b] fun n => room a b w n ex
theorem store_run (f : Nat) (l : Locals) :
    run slots (f+10) storeOps [] l = store (l 0) (l 1) (l 7) := by
  simp only [storeOps,List.cons_append,List.nil_append]
  rw [const_run _ (f+9),load _ (f+8),load _ (f+7),
    call (is := slots) (i := 86) (fn := RankFrames.triple) (by decide +kernel)
      (f+6) _ [l 1,l 0,IdBalance.key] _ rfl,store]
  apply congrArg (Trace.request _ _)
  funext k
  rw [load _ (f+5),save_run]
theorem check (f : Nat) (l : Locals) (p : Prop) [Decidable p] (tail : Ops) :
    run slots (f+6) ((173,0)::guard tail) [if p then 1 else 0] l =
      if p then run slots (f+3) tail [] l else Nonnegative.denied 393 := by
  by_cases hp : p <;> simp only [hp,↓reduceIte]
  · rfl
  · change run slots (f+2) ((16,1)::(0,0)::tail) [MemberFrames.errorWord 393] l = _
    rw [call (is := slots) (i := 1) (fn := MemberFrames.fail) rfl (f+1) _ _ _ rfl]
    rfl
theorem arm (f x y : Nat) (l : Locals) :
    run slots (f+14) ((87,0)::(173,0)::rejectOps) [y,x] l =
      if signed64 x ≤ signed64 y then store (l 0) (l 1) (l 7) else Nonnegative.denied 393 := by
  rw [run_succ,transition,SupplyHook.signedStep,← store_run f l]
  exact check (f+7) l (signed64 x ≤ signed64 y) storeOps
  all_goals simp
def compareTail : Ops := (173,0)::rejectOps
theorem branch (f x y : Nat) (l : Locals) :
    run slots (f+10) (compareOps ++ compareTail) [y,x] l =
      if (if (x ||| y) &&& 64 = 0 then 1 else 0 : Nat) = 0 then
        run slots f ((16,8)::(66,0)::(87,0)::compareTail) [y,x] (saved l 8 x y)
      else run slots f ((87,0)::compareTail) [y,x] (saved l 8 x y) := rfl
theorem compare_run (f x y : Nat) (l : Locals) :
    run slots (f+26) (compareOps ++ compareTail) [y,x] l =
      le x y 393 (store (l 0) (l 1) (l 7)) := by
  rw [branch (f+16),compareTail,arm (f+2),WideCompare.call_run (is := slots) (fn := 8) rfl (f+15),le]
  by_cases small : (x ||| y) &&& 64 = 0
  · simp only [small,↓reduceIte,show (1:Nat) ≠ 0 by decide]
    rfl
  simp only [small,↓reduceIte]
  apply congrArg (Trace.request _ _)
  funext r
  rw [WideCompare.constant slots (f+14),arm f,show signed64 0 = 0 by decide]
  rfl
theorem cap_run (f : Nat) (l : Locals) :
    run slots (f+29) capOps [] l = cap (l 0) (l 1) (l 7) := by
  rw [capOps,load _ (f+28),load _ (f+27),
    SupplyHook.one (slots := slots) (j := 40) (fn := limit) (by decide +kernel) rfl (f+26),cap]
  apply congrArg (Trace.request _ _)
  funext c
  exact compare_run f _ _ _
theorem choose_branch (f z : Nat) (l : Locals) :
    run slots (f+4) chooseOps [z] l =
      if l 3 % 2^32 = 0 then run slots f capOps [] (update l 7 z)
      else run slots f ((66,1)::rejectOps) [] (update l 7 z) := rfl
theorem bypass (f : Nat) (tail : Ops) (l : Locals) :
    run slots (f+3) ((66,1)::guard tail) [] l = run slots f tail [] l := rfl
theorem choose_run (f z : Nat) (l : Locals) :
    run slots (f+33) chooseOps [z] l =
      if l 3 % 2^32 = 0 then cap (l 0) (l 1) z else store (l 0) (l 1) z := by
  rw [choose_branch (f+29),cap_run,rejectOps,
    bypass (f+26),store_run (f+16)]
  rfl
theorem increase_run (f : Nat) (l : Locals) :
    run slots (f+39) increaseOps [] l = increase (l 0) (l 1) (l 2) (l 4) (l 3) := by
  simp only [increaseOps,List.cons_append,List.nil_append,load slots (f+38),
    math_run (j := 19) (fn := add) rfl rfl (f+33),choose_run,increase]
theorem room_run (f : Nat) (l : Locals) :
    run slots (f+66) roomOps [] l = room (l 0) (l 1) (l 2) (l 4) (l 3) := by
  simp only [roomOps,List.cons_append,List.nil_append,load slots (f+65),
    WideCompare.constant slots (f+64),WideCompare.constant slots (f+63),
    SupplyHook.two (slots := slots) (j := 17) (fn := join2) rfl rfl (f+62),
    math_run (j := 18) (fn := sub) rfl rfl (f+57),room]
  apply congrArg (Trace.request _ _)
  funext mx
  apply congrArg (arithmetic _ _ _)
  funext r
  apply SupplyHook.le_run (slots := slots) rfl rfl (f+39)
  intro k
  rw [show f+39+3+k = f+k+3+39 by omega,increase_run (f+k+3)]
  rfl
theorem credit_start (l : Locals) :
    run slots 77 creditOps [] l = creditRequests (l 0) (l 1) (l 2) (l 3) := by
  rw [creditOps,load _ 76,load _ 75,creditRequests,
    call (is := slots) (i := 41) (fn := holding) (by decide +kernel) 74 _ [l 1,l 0] l rfl]
  apply congrArg (Trace.request _ _)
  funext n
  have set (f : Nat) (tail : Ops) : run slots (f+1) ((33,4)::tail) [n] l =
      run slots f tail [] (update l 4 n) := rfl
  rw [set 73,room_run 7]
  rfl
theorem credit_run {d : Debit} (ok : validCredit d = true) (a b w : Nat) (ex : Bool) :
    credit d a b w ex = creditRequests a b w ex.toNat := by
  have body := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp ok).2
  simp only [credit,body,List.dropLast_concat]
  exact credit_start (CheckedRole.localArgs [a,b,w,ex.toNat])
theorem credit_ends {d : Debit} (ok : validCredit d = true) (a b w : Nat) (ex : Bool) :
    Ends (credit d a b w ex) := by
  rw [credit_run ok]
  have done (z : Nat) : Ends (store a b z) := .request fun _ _ => .request fun _ _ => .result
  refine .request fun n _ => .request fun mx _ => SupplyHook.arithmeticEnds sub mx n _ fun r =>
    SupplyHook.leEnds w r 391 (SupplyHook.arithmeticEnds add n w _ fun z => ?_)
  split
  · exact .request fun c _ => SupplyHook.leEnds z c 393 (done z)
  · exact done z
end BalanceMath
