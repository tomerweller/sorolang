import SupplyNumbers
namespace SupplyHook
open WasmExecution WasmDecode
open SupplyRead (Amount validate)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
structure Nested (m : Type → Type) where
  controller : Nat → m Nat
  count : Nat → m Nat
  limit : Nat → m Nat
  write : Nat → Nat → m Nat
structure Source (m : Type → Type) where
  controller : m String
  auth : String → m Unit
  count : m Amount
  limit : m Amount
  write : Amount → m Unit
  fail : Nat → m Unit
  overflow : m Amount
variable {m : Type → Type} [Monad m] [LawfulMonad m]
def machine (h : Host m) (i : Image) (d : Nested m) : Host m := { h with
  call := fun fn args st =>
    match fn,args with
    | ([],[62],1),[t] => do return (← d.controller t,st)
    | ([],[63],1),[t] => do return (← d.limit t,st)
    | ([],[64],1),[t] => do return (← d.count t,st)
    | ([],[61],2),[t,w] => do return (← d.write t w,st)
    | ([],[65],1),[x] => do return (← play h (helper i.widenBody x) (),st)
    | ([],[66],1),[x] => do return (← play h (helper i.narrowBody x) (),st)
    | _,_ => h.call fn args st }
def afterCount (s : Source m) (create : Bool) (x b : Amount) : m Unit := do
  if create then
    let room ← validate s.overflow (maxValue.val-b.val)
    if x.val ≤ room.val then
      let y ← validate s.overflow (b.val+x.val)
      if y.val ≤ (← s.limit).val then s.write y else s.fail 394
    else s.fail 391
  else if x.val ≤ b.val then
    s.write (← validate s.overflow (b.val-x.val))
  else s.fail 392
def eval (s : Source m) (create : Bool) (x : Amount) : m Unit := do
  s.auth (← s.controller)
  if x.val ≥ 0 then afterCount s create x (← s.count) else s.fail 390
structure Laws (h : Host m) (i : Image) (d : Nested m) (s : Source m)
    (o : Numbers) (addr : String → Nat) (t : Nat) : Prop where
  numeric : Numeric h o s.overflow
  up : ∀ x, helper i.widenBody x = widen x
  down : ∀ x, helper i.narrowBody x = narrow x
  controller : d.controller t = (do return addr (← s.controller))
  auth : ∀ a, h.call CheckedAdmin.auth [addr a] () = (do s.auth a; pure (2,()))
  count : d.count t = (do return o.num (← s.count).val)
  limit : d.limit t = (do return o.num (← s.limit).val)
  write : ∀ x : Amount, d.write t (o.num x.val) = (do s.write x; pure 2)
  fail : ∀ n, n ∈ [390,391,392,394] →
    h.call MemberFrames.fail [MemberFrames.errorWord n] () = (do s.fail n; pure (2,()))
  stop : ∀ n, n ∈ [390,391,392,394] → ∀ k u : Unit → m Nat, (s.fail n >>= k) = (s.fail n >>= u)
variable {h : Host m} {i : Image} {d : Nested m} {s : Source m} {o : Numbers}
  {addr : String → Nat} {t : Nat}
omit [LawfulMonad m] in
theorem liftNumbers (c : Numeric h o s.overflow) (i : Image) (d : Nested m) :
    Numeric (machine h i d) o s.overflow :=
  ⟨c.rep,c.imm,c.bigImm,c.compare,c.signCmp,c.parts,c.subtract,c.plus,c.limbs,c.pair,c.maximum,c.trap⟩
theorem arithmetic_ok (c : Laws h i d s o addr t) (fn : Import) (x y : Amount) (z : Int)
    (range : -(2^128) ≤ z ∧ z < 2^128)
    (op : (machine h i d).call fn [o.big x.val,o.big y.val] () = pure (o.big z,()))
    (k : Nat → Trace) :
    play (machine h i d) (arithmetic fn (o.num x.val) (o.num y.val) k) () =
      (do let v ← validate s.overflow z; play (machine h i d) (k (o.num v.val)) ()) := by
  have up (v : Amount) : (machine h i d).call wide [o.num v.val] () = pure (o.big v.val,()) := by
    change (do return (← play h (helper i.widenBody (o.num v.val)) (),())) = _
    rw [c.up,widen_ok c.numeric v,pure_bind]
  have down : (machine h i d).call thin [o.big z] () =
      (do return (o.num (← validate s.overflow z).val,())) := by
    change (do return (← play h (helper i.narrowBody (o.big z)) (),())) = _
    rw [c.down,narrow_ok c.numeric z range,bind_assoc]
    simp
  rw [arithmetic,play,up x,pure_bind]
  simp only [play,up y,op,down,pure_bind,bind_assoc]
theorem subtract_ok (c : Laws h i d s o addr t) (x y : Amount) (k : Nat → Trace) :
    play (machine h i d) (arithmetic sub (o.num x.val) (o.num y.val) k) () =
      (do let v ← validate s.overflow (x.val-y.val); play (machine h i d) (k (o.num v.val)) ()) := by
  apply arithmetic_ok c sub x y _ _ (c.numeric.subtract x y)
  have hx := x.property
  have hy := y.property
  unfold SignedLimbs.fits at *
  omega
theorem add_ok (c : Laws h i d s o addr t) (x y : Amount) (k : Nat → Trace) :
    play (machine h i d) (arithmetic add (o.num x.val) (o.num y.val) k) () =
      (do let v ← validate s.overflow (x.val+y.val); play (machine h i d) (k (o.num v.val)) ()) := by
  apply arithmetic_ok c add x y _ _ (c.numeric.plus x y)
  have hx := x.property
  have hy := y.property
  unfold SignedLimbs.fits at *
  omega
theorem reject_ok (c : Laws h i d s o addr t) (n : Nat) (hn : n ∈ [390,391,392,394]) :
    play (machine h i d) (Nonnegative.denied n) () = (do s.fail n; pure 2) := by
  have eq : (machine h i d).call MemberFrames.fail [MemberFrames.errorWord n] () =
      (do s.fail n; pure (2,())) := c.fail n hn
  simp only [Nonnegative.denied,play,eq,bind_assoc,pure_bind]
  exact c.stop n hn _ _
theorem write_ok (c : Laws h i d s o addr t) (x : Amount) :
    play (machine h i d) (write t (o.num x.val)) () = (do s.write x; pure 2) := by
  simp [write,play,machine,SupplyPreset.save,c.write x]
theorem after_ok (c : Laws h i d s o addr t) (create : Bool) (x b : Amount) :
    play (machine h i d) (if create then createTrace t (o.num x.val) (o.num b.val)
      else destroy t (o.num x.val) (o.num b.val)) () = (do afterCount s create x b; pure 2) := by
  have num := liftNumbers (s := s) c.numeric i d
  cases create
  · simp only [Bool.false_eq_true,↓reduceIte,destroy,le_ok num x b,afterCount]
    split
    · rw [subtract_ok c b x,bind_assoc]
      apply congrArg (Bind.bind _)
      funext v
      exact write_ok c v
    · exact reject_ok c 392 (by decide)
  · simp only [↓reduceIte,createTrace,play,num.maximum,pure_bind,subtract_ok c maxValue b,
      afterCount,bind_assoc]
    apply congrArg (Bind.bind _)
    funext room
    rw [le_ok num x room]
    split
    · rw [increase,add_ok c b x,bind_assoc]
      apply congrArg (Bind.bind _)
      funext v
      have read : (machine h i d).call limit [t] () = (do return (o.num (← s.limit).val,())) := by
        change (do return (← d.limit t,())) = _
        simp [c.limit]
      simp only [play,read,bind_assoc,pure_bind]
      apply congrArg (Bind.bind _)
      funext cap
      rw [le_ok num v cap]
      split
      · exact write_ok c v
      · exact reject_ok c 394 (by decide)
    · exact reject_ok c 391 (by decide)
theorem agreement (c : Laws h i d s o addr t) (create : Bool) (x : Amount) :
    play (machine h i d) (requests create (o.num x.val) t) () = (do eval s create x; pure 2) := by
  have ctl : (machine h i d).call controller [t] () = (do return (addr (← s.controller),())) := by
    change (do return (← d.controller t,())) = _
    simp [c.controller]
  have auth (a : String) : (machine h i d).call CheckedAdmin.auth [addr a] () =
      (do s.auth a; pure (2,())) := c.auth a
  simp only [requests,play,ctl,auth,bind_assoc,pure_bind,eval]
  apply congrArg (Bind.bind _)
  funext a
  apply congrArg (Bind.bind _)
  funext _
  rw [Nonnegative.agreement (machine h i d) () _ _ _ _ (c.numeric.rep x) (c.numeric.signCmp x)]
  split
  · have read : (machine h i d).call count [t] () = (do return (o.num (← s.count).val,())) := by
      change (do return (← d.count t,())) = _
      simp [c.count]
    simp only [play,read,bind_assoc,pure_bind]
    apply congrArg (Bind.bind _)
    funext b
    exact after_ok c create x b
  · exact reject_ok c 390 (by decide)
theorem leEnds (x y code : Nat) {k : Trace} (ok : RankFrames.Ends k) : RankFrames.Ends (le x y code k) := by
  have bad : RankFrames.Ends (Nonnegative.denied code) := .request fun _ _ => .trap
  unfold le
  split
  · split <;> assumption
  · refine .request fun _ _ => ?_
    split <;> assumption
theorem arithmeticEnds (op : Import) (x y : Nat) (k : Nat → Trace)
    (ok : ∀ w, RankFrames.Ends (k w)) : RankFrames.Ends (arithmetic op x y k) :=
  .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun w _ => ok w
theorem ends (create : Bool) (w t : Nat) : RankFrames.Ends (requests create w t) := by
  have save (v : Nat) : RankFrames.Ends (write t v) := .request fun _ _ => .result
  have rest : RankFrames.Ends (.request count [t] fun b =>
      if create then createTrace t w b else destroy t w b) := by
    refine .request fun b _ => ?_
    split
    · refine .request fun max _ => arithmeticEnds _ max b _ fun room => leEnds w room 391 ?_
      exact arithmeticEnds _ b w _ fun z => .request fun cap _ => leEnds z cap 394 (save z)
    · exact leEnds w b 392 (arithmeticEnds _ b w _ save)
  have bad : RankFrames.Ends (Nonnegative.denied 390) := .request fun _ _ => .trap
  refine .request fun _ _ => .request fun _ _ => ?_
  unfold Nonnegative.test
  split
  · split <;> assumption
  · refine .request fun _ _ => ?_
    split <;> assumption
end SupplyHook
