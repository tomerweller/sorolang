import LockMath
import SupplyHookFrames
import SupplyHookRuntime
namespace LockSum
open WasmExecution WasmDecode
open LockMath (minusFn)
open SupplyHook (arithmetic le add sub join2 wide thin)
open RankFrames (load Ends)
open WideCompare (saved)
set_option maxRecDepth 16384
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512
structure Entry where
  setter : PresetMark.Entry
  callback : Nat × CheckedRemoval.Function
  tokens : List (String × String)
  details : List (String × String)
  event : List (String × String)
  invalid : Nat
  overflow : Nat
  limit : Nat
  completed : Nat
  deriving DecidableEq
def reviewed (g j : Nat) : Entry :=
  let a := ("value","token","Address",0)
  let b := ("value","wallet","Address",0)
  let xs := ("value","locks","Vec<LockedTokens>",0)
  let total := ("value","total","i128",0)
  let zero := ("value","0i128","i128",0)
  let lock := ("value","lock","LockedTokens",0)
  let amt := ("field",".amount","i128",1)
  ⟨⟨⟨("preset_locks",[("token","Address"),("wallet","Address"),("locks","Vec<LockedTokens>"),("operator","Address")],
    [("stmt","do","",1),("call","@authorize","void",1),("value","operator","Address",0),
     ("stmt","check","PresetAlreadyCompleted",1),("logic","!","bool",1),("call","@is_preset_completed","bool",1),a,
     ("stmt","check","LockBoundExceeded",1),("compare","<=","bool",2),("builtin","@len","u32",1),xs,
     ("value","512","u32",0),("stmt","let","total",1),("builtin","@fold","i128",3),xs,zero,("call","sum","i128",0),
     ("stmt","write","schedules",3),a,b,("construct","@LockedDetails","LockedDetails",2),total,xs,
     ("stmt","emit","",4),("value","'lockup_state_preset'","Symbol",0),a,b,
     ("construct","@LockupStatePreset","LockupStatePreset",1),total]),1,"LockedDetails"⟩,(PresetMark.reviewed g).auth,2000⟩,
    (j,"sum",[("total","i128"),("lock","LockedTokens"),("i","u32")],
      [("stmt","check","InvalidAmount",1),("compare",">=","bool",2),amt,lock,zero,
       ("stmt","check","MathOverflow",1),("compare","<=","bool",2),amt,lock,("checked","-","i128",2),
       ("value","170141183460469231731687303715884105727i128","i128",0),total,
       ("stmt","return","",1),("checked","+","i128",2),total,amt,lock]),
    [("amount","i128"),("release_ledger","u32")],[("total_locked","i128"),("locks","Vec<LockedTokens>")],
    [("total_locked","i128")],390,391,389,395⟩
def slots := LockMath.slots ++ [minusFn]
def field : Import := ([109],[49],2)
def key := WasmExpr.shortSymbol "amount"
def plus : Ops := [(32,0),(16,87),(32,3),(16,87),(16,16),(16,88)]
def compare : Ops := [(33,7),(34,6),(32,7),(132,0),(66,64),(131,0),(80,0),(4,127),
  (32,6),(32,7),(87,0),(5,0),(32,6),(32,7),(16,14),(66,0),(87,0),(11,0)] ++
  (Nonnegative.guardOps 1 391 ++ plus)
def roomOps := (32,3)::(66,2^63-1)::(66,2^64-1)::(16,15)::(32,0)::(16,89)::compare
def testOps := Nonnegative.compareOps 5 14 ++ (Nonnegative.guardOps 1 390 ++ roomOps)
def amount : Ops := [(34,3),(66,255),(131,0),(34,4),(66,11),(82,0),(32,4),
  (66,69),(82,0),(113,0),(4,64),(0,0),(11,0),(32,3)]
def ops := (32,1)::(66,key)::(16,13)::(amount ++ testOps)
structure Image where
  math : LockMath.Image
  body : Body
def decode (j : Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let f ← d.lookup 41
  guard (d.imports.length+j == 41 && f.arity == 3)
  return ⟨← LockMath.decode bs md,f.code⟩
def accepts (i : Image) := LockMath.accepts i.math && i.body == (5,ops ++ [(11,0)])
def trace (i : Image) (n v idx : Nat) :=
  run slots 63 i.body.2.dropLast [] (CheckedRole.localArgs [n,v,idx])
def room (n w : Nat) := Trace.request join2 [2^63-1,2^64-1] fun mx =>
  .request minusFn [mx,n] fun r => le w r 391 (arithmetic add n w Trace.result)
def requests (n v : Nat) := Trace.request field [v,key] fun w =>
  if w &&& 255 = 11 ∨ w &&& 255 = 69 then Nonnegative.test w 390 (room n w) else .trap
theorem plus_run (f : Nat) (l : Locals) :
    run slots (f+7) plus [] l = arithmetic add (l 0) (l 3) Trace.result := by
  rw [plus,load _ (f+6),SupplyHook.arithmetic_run (slots := slots) (up := 87) (down := 88)
    (j := 16) (fn := add) rfl rfl rfl rfl (f+1)]
  rfl
theorem branch (f x y : Nat) (l : Locals) :
    run slots (f+10) compare [y,x] l =
      if (if (x ||| y) &&& 64 = 0 then 1 else 0 : Nat) = 0 then
        run slots f ((16,14)::(66,0)::(87,0)::(Nonnegative.guardOps 1 391 ++ plus)) [y,x] (saved l 6 x y)
      else run slots f ((87,0)::(Nonnegative.guardOps 1 391 ++ plus)) [y,x] (saved l 6 x y) := rfl
theorem compare_run (f x y : Nat) (l : Locals) :
    run slots (f+22) compare [y,x] l =
      le x y 391 (arithmetic add (l 0) (l 3) Trace.result) := by
  rw [branch (f+12),SupplyHook.selectArm (slots := slots) rfl (f+6),
    WideCompare.call_run (is := slots) (fn := 14) rfl (f+11),le,plus_run (f+2)]
  by_cases small : (x ||| y) &&& 64 = 0
  · simp [small,saved,update]
  simp only [small,↓reduceIte]
  apply congrArg (Trace.request _ _)
  funext r
  rw [WideCompare.constant slots (f+10),SupplyHook.selectArm (slots := slots) rfl (f+4),
    show signed64 0 = 0 by decide,plus_run f]
  rfl
theorem room_run (f : Nat) (l : Locals) :
    run slots (f+28) roomOps [] l = room (l 0) (l 3) := by
  rw [roomOps,load _ (f+27),WideCompare.constant _ (f+26),WideCompare.constant _ (f+25),
    SupplyHook.two (slots := slots) (j := 15) (fn := join2) rfl rfl (f+24),room]
  apply congrArg (Trace.request _ _)
  funext mx
  rw [load _ (f+23),SupplyHook.two (slots := slots) (j := 89) (fn := minusFn) rfl rfl (f+22)]
  simp only [compare_run f]
theorem amount_run (f w : Nat) (l : Locals) (tail : Ops) :
    run slots (f+13) (amount ++ tail) [w] l =
      if w &&& 255 = 11 ∨ w &&& 255 = 69 then
        run slots (f+1) tail [w] (update (update l 3 w) 4 (w &&& 255)) else .trap := by
  refine Eq.trans (b := if ((if w &&& 255 = 11 then 0 else 1 : Nat) &&&
    (if w &&& 255 = 69 then 0 else 1 : Nat)) = 0 then
      run slots (f+1) tail [w] (update (update l 3 w) 4 (w &&& 255)) else .trap) ?_ ?_
  · rfl
  by_cases a : w &&& 255 = 11 <;> by_cases b : w &&& 255 = 69 <;> simp [a,b]
theorem sound {i : Image} (ok : accepts i = true) (n v idx : Nat) :
    LockMath.accepts i.math = true ∧ trace i n v idx = requests n v := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  refine ⟨ok.1,?_⟩
  simp only [trace,ok.2,List.dropLast_concat]
  rw [ops,load _ 62,WideCompare.constant _ 61,
    SupplyHook.two (slots := slots) (j := 13) (fn := field) rfl rfl 60,requests]
  apply congrArg (Trace.request _ _)
  funext w
  rw [amount_run 47]
  split
  · apply Nonnegative.guard_run (is := slots) (fn := 14) (err := 1) rfl rfl 33
    intro k
    rw [show 33+3+k = k+8+28 by omega,room_run]
    rfl
  · rfl
theorem ends (n v : Nat) : Ends (requests n v) := by
  refine .request fun w _ => ?_
  have ok : Ends (room n w) := .request fun _ _ => .request fun r _ =>
    SupplyHook.leEnds w r 391 (SupplyHook.arithmeticEnds add n w Trace.result fun _ => .result)
  have bad : Ends (Nonnegative.denied 390) := .request fun _ _ => .trap
  split
  · unfold Nonnegative.test
    split
    · split <;> assumption
    · refine .request fun _ _ => ?_
      split <;> assumption
  · exact .trap
open SupplyRead (Amount validate)
open SupplyHook (Host Numeric Numbers maxValue)
variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure Source (m : Type → Type) where
  fail : Nat → m Amount
  overflow : m Amount
def eval (s : Source m) (n w : Amount) : m Amount := do
  if w.val < 0 then return ← s.fail 390
  let left ← validate s.overflow (maxValue.val - n.val)
  if w.val ≤ left.val then validate s.overflow (n.val+w.val) else s.fail 391
structure Laws (s : Source m) (h : Host m) (o : Numbers) (v : Nat) (w : Amount) : Prop where
  numeric : Numeric h o s.overflow
  amount : h.call field [v,key] () = pure (o.num w.val,())
  fail : ∀ code, code ∈ [390,391] → h.call MemberFrames.fail [MemberFrames.errorWord code] () =
    (do let _ ← s.fail code; pure (2,()))
  stop : ∀ code, code ∈ [390,391] → ∀ k t : Amount → m Nat, (s.fail code >>= k) = (s.fail code >>= t)
variable {s : Source m} {h : Host m} {o : Numbers} {v : Nat} {w : Amount}
theorem agreement {i : Image} (ok : accepts i = true) (c : Laws s h o v w) (n : Amount) (idx : Nat) :
    play (LockMath.machine h i.math) (trace i (o.num n.val) v idx) () =
      (do return o.num (← eval s n w).val) := by
  obtain ⟨math,eq⟩ := sound ok (o.num n.val) v idx
  let r := LockMath.machine h i.math
  have num : Numeric r o s.overflow := by
    have a := c.numeric
    exact ⟨a.rep,a.imm,a.bigImm,a.compare,a.signCmp,a.parts,a.subtract,a.plus,a.limbs,a.pair,a.maximum,a.trap⟩
  have bad (code : Nat) (mem : code ∈ [390,391]) :
      play r (Nonnegative.denied code) () = (do return o.num (← s.fail code).val) := by
    have fail : r.call MemberFrames.fail [MemberFrames.errorWord code] () =
        (do let _ ← s.fail code; pure (2,())) := c.fail code mem
    rw [Nonnegative.denied,play,fail,bind_assoc]
    exact c.stop code mem _ _
  have get : r.call field [v,key] () = pure (o.num w.val,()) := c.amount
  change play r _ _ = _
  rw [eq,requests,play,get,pure_bind]
  simp only [(num.rep w).tag,↓reduceIte]
  rw [Nonnegative.agreement r () _ _ _ _ (num.rep w) (num.signCmp w),eval]
  by_cases neg : w.val < 0
  · simp [neg,show ¬0 ≤ w.val by omega,bad 390 (by decide)]
  have minus := LockMath.minus_eq math c.numeric n
  change r.call minusFn _ _ = _ at minus
  simp only [neg,show w.val ≥ 0 by omega,↓reduceIte,room,play,num.maximum,pure_bind,minus,bind_assoc]
  apply congrArg (Bind.bind _)
  funext left
  rw [SupplyHook.le_ok num w left]
  split
  · exact LockMath.plus_eq math c.numeric n w
  · exact bad 391 (by decide)
end LockSum
