import BalanceRecovery
import TransferHook
namespace BalanceMove
open WasmExecution WasmDecode
open WasmExpr (shortSymbol pack)
open RankFrames (load Ends)
open CheckedView (call const_run)
open TransferKind (sized)
open BalanceEntry (effect)
open EmptySeeds (lengthFn itemFn)
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
def slots := (BalanceMath.slots.set 49 (effect true)).set 50 (effect false)
def decode (idx credit debit : Nat) (bs md : Bytes) : Option Body := do
  let d ← ExportSlice.directory md bs
  let aux ← d.lookup (d.imports.length+idx)
  let c ← d.lookup 49
  let b ← d.lookup 50
  guard (d.imports == BalanceMath.imports && d.imports.length+credit == 49 &&
    d.imports.length+debit == 50 && c.arity == 4 && b.arity == 3 && aux.arity == 5)
  return aux.code
def finish : Ops := [(33,11),(32,0),(32,2),(32,3),(32,11),(16,49),(26,0),(66,2)]
def payload : Ops :=
  [(32,6),(66,pack 1),(16,15),(66,255),(131,0),(66,77),(82,0),(4,64),(0,0),(11,0)]
def hit (del : Bool) (z : Nat) : Ops :=
  [(32,6),(16,16),(66,pack (if del then 2 else 1)),(82,0),(4,64),(0,0),(11,0)] ++
    (if del then payload else []) ++ [(66,z)]
def rest (del : Bool) (z : Nat) (miss : Ops) :=
  hit del z ++ (5,0)::(miss ++ [(11,0)])
def arm (j : Nat) (name : String) (del : Bool) (z : Nat) (miss : Ops) :=
  UnionTag.ops j (shortSymbol name) 8 ++ (4,126)::rest del z miss
def recovery := (32,5)::arm 10 "Recovery" false 1 [(0,0)]
def forced := (32,5)::arm 9 "Forced" false 1 recovery
def delegated := (32,5)::arm 8 "Delegated" true 0 forced
def standard := arm 7 "Standard" false 0 delegated
def ops : Ops := [(32,0),(32,1),(32,3),(16,50),(26,0),(32,4),(34,6),(66,pack 0),
  (16,15),(34,5)] ++ standard ++ finish
def accepts (b : Body) := b == (7,ops ++ [(11,0)])
def trace (b : Body) (a s d w v : Nat) :=
  run slots 81 b.2.dropLast [] (CheckedRole.localArgs [a,s,d,w,v])
def credit (l : Locals) (z : Nat) := Trace.request (effect true) [l 0,l 2,l 3,z] fun _ => .result 2
def last (l : Locals) :=
  UnionTag.test (l 5) (shortSymbol "Recovery") (sized (l 6) false (credit l 1)) .trap
def force (l : Locals) :=
  UnionTag.test (l 5) (shortSymbol "Forced") (sized (l 6) false (credit l 1)) (last l)
def delegate (l : Locals) :=
  UnionTag.test (l 5) (shortSymbol "Delegated") (sized (l 6) true (credit l 0)) (force l)
def choose (l : Locals) :=
  UnionTag.test (l 5) (shortSymbol "Standard") (sized (l 6) false (credit l 0)) (delegate l)
def locals (a s d w v t : Nat) :=
  update (update (CheckedRole.localArgs [a,s,d,w,v]) 6 v) 5 t
def requests (a s d w v : Nat) := Trace.request (effect false) [a,s,w] fun _ =>
  .request itemFn [v,pack 0] fun t => choose (locals a s d w v t)
theorem finish_run (f z : Nat) (l : Locals) :
    run slots (f+10) finish [z] l = credit l z := by
  refine (call (is := slots) (i := 49) (fn := effect true) (by decide +kernel) (f+4)
    [(26,0),(66,2)] [z,l 3,l 2,l 0] (update l 11 z) rfl).trans ?_
  rfl
theorem payload_run (f : Nat) (tail : Ops) (l : Locals) :
    run slots (f+9) (payload ++ tail) [] l = .request itemFn [l 6,pack 1] fun w =>
      if w &&& 255 = 77 then run slots (f+1) tail [] l else .trap := by
  simp only [payload,List.cons_append,List.nil_append]
  rw [load _ (f+8),const_run _ (f+7),call (is := slots) (i := 15) (fn := itemFn) rfl (f+6) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  refine Eq.trans (b := if (if w &&& 255 = 77 then 0 else 1 : Nat) = 0 then
    run slots (f+1) tail [] l else .trap) ?_ ?_
  · rfl
  by_cases tag : w &&& 255 = 77 <;> simp [tag]
theorem length_run (f n : Nat) (tail : Ops) (l : Locals) :
    run slots (f+6) ([(32,6),(16,16),(66,n),(82,0),(4,64),(0,0),(11,0)] ++ tail) [] l =
    .request lengthFn [l 6] fun w => if w = n then run slots (f+1) tail [] l else .trap := by
  simp only [List.cons_append,List.nil_append]
  rw [load _ (f+5),call (is := slots) (i := 16) (fn := lengthFn) rfl (f+4) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  refine Eq.trans (b := if (if w = n then 0 else 1 : Nat) = 0 then
    run slots (f+1) tail [] l else .trap) ?_ ?_
  · rfl
  by_cases eq : w = n <;> simp [eq]
theorem hit_run (f w : Nat) (del : Bool) (l : Locals) :
    run slots (f+24) (hit del w ++ finish) [] l = sized (l 6) del (credit l w) := by
  rw [hit,List.append_assoc,List.append_assoc,length_run (f+18),sized]
  apply congrArg (Trace.request _ _)
  funext n
  cases del <;> simp only [Bool.false_eq_true,↓reduceIte,List.nil_append,List.cons_append]
  · rw [const_run _ (f+18),finish_run (f+8)]
  · rw [payload_run (f+10)]
    simp only [const_run _ (f+10),finish_run f]
theorem arm_run (f j w z : Nat) (name : String) (del : Bool)
    (miss : Ops) (l : Locals) (next : Trace)
    (splitEq : arms 0 [] none (rest del z miss ++ finish) = some (hit del z,miss,finish))
    (cont : ∀ k, run slots (f+24+k) (miss ++ finish) [] (update l j w) = next) :
    run slots (f+35) (arm j name del z miss ++ finish) [w] l =
    UnionTag.test w (shortSymbol name) (sized (update l j w 6) del (credit (update l j w) z)) next := by
  rw [arm,List.append_assoc,List.cons_append]
  have cmp : slots[8]? = some WideCompare.cmp := by decide +kernel
  apply UnionTag.cases_run cmp (f+24) _ _ _ _ _ _ _ _ splitEq
  · intro k
    rw [show f+24+k = f+k+24 by omega]
    exact hit_run _ _ _ _
  · exact cont
theorem recovery_run (f : Nat) (l : Locals) :
    run slots (f+36) (recovery ++ finish) [] l = last l := by
  rw [recovery,List.cons_append,load _ (f+35)]
  exact arm_run f 10 (l 5) 1 "Recovery" false [(0,0)] l .trap rfl (fun k => by
    rw [show f+24+k = f+k+23+1 by omega]
    rfl)
theorem forced_run (f : Nat) (l : Locals) :
    run slots (f+48) (forced ++ finish) [] l = force l := by
  rw [forced,List.cons_append,load _ (f+47)]
  exact arm_run (f+12) 9 (l 5) 1 "Forced" false recovery l (last l) rfl (fun k => by
    rw [show f+12+24+k = f+k+36 by omega]
    exact recovery_run (f+k) (update l 9 (l 5)))
theorem delegated_run (f : Nat) (l : Locals) :
    run slots (f+60) (delegated ++ finish) [] l = delegate l := by
  rw [delegated,List.cons_append,load _ (f+59)]
  exact arm_run (f+24) 8 (l 5) 0 "Delegated" true forced l (force l) rfl (fun k => by
    rw [show f+24+24+k = f+k+48 by omega]
    exact forced_run (f+k) (update l 8 (l 5)))
theorem standard_run (f : Nat) (l : Locals) :
    run slots (f+71) (standard ++ finish) [l 5] l = choose l := by
  exact arm_run (f+36) 7 (l 5) 0 "Standard" false delegated l (delegate l) rfl (fun k => by
    rw [show f+36+24+k = f+k+60 by omega]
    exact delegated_run (f+k) (update l 7 (l 5)))
theorem sound {b : Body} (ok : accepts b = true) (a s d w v : Nat) :
    trace b a s d w v = requests a s d w v := by
  simp only [accepts,beq_iff_eq] at ok
  let l := CheckedRole.localArgs [a,s,d,w,v]
  simp only [trace,ok,List.dropLast_concat]
  simp only [ops,List.cons_append,List.nil_append]
  rw [load _ 80,load _ 79,load _ 78,
    call (is := slots) (i := 50) (fn := effect false) (by decide +kernel) 77 _ _ _ rfl,requests]
  apply congrArg (Trace.request _ _)
  funext r
  have drop (f : Nat) (tail : Ops) : run slots (f+1) ((26,0)::tail) [r] l = run slots f tail [] l := rfl
  rw [drop 76,load _ 75,SetterFrames.tee _ 74,const_run _ 73,
    call (is := slots) (i := 15) (fn := itemFn) rfl 72 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext t
  rw [SetterFrames.tee _ 71]
  exact standard_run 0 (locals a s d w v t)
theorem ends {b : Body} (ok : accepts b = true) (a s d w v : Nat) : Ends (trace b a s d w v) := by
  rw [sound ok]
  have cb (l : Locals) (z : Nat) : Ends (credit l z) := .request fun _ _ => .result
  exact .request fun _ _ => .request fun _ _ =>
    TransferKind.test_ends _ _ (TransferKind.sized_ends _ _ (cb _ _))
      (TransferKind.test_ends _ _ (TransferKind.sized_ends _ _ (cb _ _))
        (TransferKind.test_ends _ _ (TransferKind.sized_ends _ _ (cb _ _))
          (TransferKind.test_ends _ _ (TransferKind.sized_ends _ _ (cb _ _)) .trap)))
open TransferKind (VectorLaw Kind exempt test_eq sized_eq)
open RemovalRuntime (Host layer privateCall host)
variable {m : Type → Type} [Monad m] [LawfulMonad m] {h : Host m} {k : Kind} {v t : Nat}
theorem choose_eq (f : RemovalRuntime.Local m) (law : VectorLaw h k v t) (a s d w : Nat) :
    play (layer h f) (choose (locals a s d w v t)) .ready =
      play (layer h f) (credit (locals a s d w v t) (exempt k).toNat) .ready := by
  let l := locals a s d w v t
  have std := test_eq f law.tag .standard
  have del := test_eq f law.tag .delegated
  have forcedEq := test_eq f law.tag .forced
  have recov := test_eq f law.tag .recovery
  simp only [TransferKind.label] at std del forcedEq recov
  simp only [choose,delegate,force,last,show locals a s d w v t 5 = t from rfl,
    show locals a s d w v t 6 = v from rfl]
  rw [std]
  cases k with
  | standard => exact sized_eq f law false rfl (credit l 0)
  | delegated =>
    simp only [reduceCtorEq,↓reduceIte]
    rw [del]
    exact sized_eq f law true rfl (credit l 0)
  | forced =>
    simp only [reduceCtorEq,↓reduceIte]
    rw [del,ite_eq_right (by decide : Kind.forced ≠ .delegated),forcedEq]
    exact sized_eq f law false rfl (credit l 1)
  | recovery =>
    simp only [reduceCtorEq,↓reduceIte]
    rw [del,ite_eq_right (by decide : Kind.recovery ≠ .delegated),
      forcedEq,ite_eq_right (by decide : Kind.recovery ≠ .forced),recov]
    exact sized_eq f law false rfl (credit l 1)
theorem play_eq {b : Body} (ok : accepts b = true) (f : RemovalRuntime.Local m)
    (law : VectorLaw h k v t) (a s d w : Nat) :
    play (layer h f) (trace b a s d w v) .ready =
      (do let _ ← f (effect false) [a,s,w]
          let _ ← f (effect true) [a,d,w,(exempt k).toNat]
          pure 2) := by
  rw [sound ok,requests,privateCall _ _ _ rfl]
  simp only [play,host _ _ itemFn (by decide),law.read,pure_bind]
  simp only [choose_eq f law,credit,privateCall _ _ (effect true) rfl,play]
  rfl
end BalanceMove
