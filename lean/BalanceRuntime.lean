import BalanceMath
namespace BalanceMath
open WasmExecution WasmDecode
open SupplyHook (Host Numbers Numeric wide thin arithmetic sub add)
open SupplyRead (Amount validate)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure Nested (m : Type → Type) where
  read : Nat → Nat → m Nat
  limit : Nat → m Nat
  key : List Nat → m Nat
  memory : WasmKeyMemory.Memory
def build (i : Image) (d : Nested m) (h : Host m) (args : List Nat) : m Nat :=
  match WasmKeyMemory.execute i.key.imports (CheckedRole.localArgs args) i.key.body.2 [] d.memory with
  | .request fn [p,n] mem =>
    if fn = WasmKeyMemory.fromMemory ∧ p = WasmExpr.pack i.key.ptr ∧ n = WasmExpr.pack 3 then
      d.key (WasmKeyMemory.slice mem i.key.ptr 3)
    else h.invalid
  | .trap => h.trap
  | _ => h.invalid
def machine (h : Host m) (i : Image) (d : Nested m) : Host m := { h with
  call := fun fn args st =>
    match fn,args with
    | ([],[83],2),[a,b] => do return (← d.read a b,st)
    | ([],[63],1),[a] => do return (← d.limit a,st)
    | ([],[],3),xs => do return (← build i d h xs,st)
    | ([],[65],1),[x] => do return (← play h (helper i.up x) (),st)
    | ([],[66],1),[x] => do return (← play h (helper i.down x) (),st)
    | _,_ => h.call fn args st }
structure Source (m : Type → Type) where
  read : m Amount
  save : Amount → m Unit
  overflow : m Amount
  fail : Nat → m Unit
def withdraw (s : Source m) (x : Amount) : m Unit := do
  let n ← s.read
  if x.val ≤ n.val then s.save (← validate s.overflow (n.val-x.val)) else s.fail 392
structure Laws (h : Host m) (d : Nested m) (s : Source m) (o : Numbers) (a b k : Nat) : Prop where
  numeric : Numeric h o s.overflow
  token : a < 2^64
  identity : b < 2^64
  key : d.key [IdBalance.key,a,b] = pure k
  read : d.read a b = (do return o.num (← s.read).val)
  save : ∀ n : Amount, h.call SetterFrames.write [k,o.num n.val,1] () = (do s.save n; pure (2,()))
  fail : ∀ n, n ∈ [391,392,393] →
    h.call MemberFrames.fail [MemberFrames.errorWord n] () = (do s.fail n; pure (2,()))
  stop : ∀ n, n ∈ [391,392,393] → ∀ f g : Unit → m Nat, (s.fail n >>= f) = (s.fail n >>= g)
variable {h : Host m} {i : Image} {d : Nested m} {s : Source m} {o : Numbers} {a b k : Nat}
omit [LawfulMonad m] in
theorem liftNumbers (c : Numeric h o s.overflow) (i : Image) (d : Nested m) :
    Numeric (machine h i d) o s.overflow :=
  ⟨c.rep,c.imm,c.bigImm,c.compare,c.signCmp,c.parts,c.subtract,c.plus,c.limbs,c.pair,c.maximum,c.trap⟩
theorem key_eq (ok : accepts i = true) (c : Laws h d s o a b k) :
    (machine h i d).call RankFrames.triple [IdBalance.key,a,b] () = pure (k,()) := by
  have bounds : ∀ j, j < 3 → CheckedRole.localArgs [IdBalance.key,a,b] j < 2^64 := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    · change IdBalance.key < 2^64
      decide +kernel
    · exact c.token
    · exact c.identity
  obtain ⟨out,exec,words,_⟩ := WasmKeyMemory.checked (helpers ok).1 _ d.memory bounds
  change (do return (← build i d h [IdBalance.key,a,b],())) = _
  simp only [build,exec,true_and,↓reduceIte,words]
  change (do return (← d.key [IdBalance.key,a,b],())) = _
  rw [c.key,pure_bind]
theorem arithmetic_eq (ok : accepts i = true) (c : Numeric h o s.overflow)
    (fn : Import) (x y : Amount) (z : Int) (range : -(2^128) ≤ z ∧ z < 2^128)
    (op : (machine h i d).call fn [o.big x.val,o.big y.val] () = pure (o.big z,()))
    (next : Nat → Trace) :
    play (machine h i d) (arithmetic fn (o.num x.val) (o.num y.val) next) () =
      (do let v ← validate s.overflow z; play (machine h i d) (next (o.num v.val)) ()) := by
  obtain ⟨_,up,down⟩ := helpers ok
  have widen (v : Amount) : (machine h i d).call wide [o.num v.val] () = pure (o.big v.val,()) := by
    change (do return (← play h (helper i.up (o.num v.val)) (),())) = _
    rw [up,SupplyHook.widen_ok c v,pure_bind]
  have narrow : (machine h i d).call thin [o.big z] () =
      (do return (o.num (← validate s.overflow z).val,())) := by
    change (do return (← play h (helper i.down (o.big z)) (),())) = _
    rw [down,SupplyHook.narrow_ok c z range,bind_assoc]
    simp
  rw [arithmetic,play,widen x,pure_bind]
  simp only [play,widen y,op,narrow,pure_bind,bind_assoc]
theorem write_eq (c : Laws h d s o a b k) (i : Image) (n : Amount) :
    play (machine h i d) (write k (o.num n.val)) () = (do s.save n; pure 2) := by
  have save : (machine h i d).call SetterFrames.write [k,o.num n.val,1] () =
      (do s.save n; pure (2,())) := c.save n
  simp only [write,play,save,bind_assoc,pure_bind]
theorem reject_eq (c : Laws h d s o a b k) (i : Image) (n : Nat) (mem : n ∈ [391,392,393]) :
    play (machine h i d) (Nonnegative.denied n) () = (do s.fail n; pure 2) := by
  have fail : (machine h i d).call MemberFrames.fail [MemberFrames.errorWord n] () =
      (do s.fail n; pure (2,())) := c.fail n mem
  simp only [Nonnegative.denied,play,fail,bind_assoc,pure_bind]
  exact c.stop n mem _ _
theorem decrease_eq (ok : accepts i = true) (c : Laws h d s o a b k) (n x : Amount) :
    play (machine h i d) (decrease a b (o.num x.val) (o.num n.val)) () =
      (do s.save (← validate s.overflow (n.val-x.val)); pure 2) := by
  have range : -(2^128) ≤ n.val-x.val ∧ n.val-x.val < 2^128 := by
    have hn := n.property
    have hx := x.property
    unfold SignedLimbs.fits at *
    omega
  simp only [decrease,play,key_eq ok c,pure_bind]
  rw [arithmetic_eq (s := s) (d := d) ok c.numeric sub n x _ range (c.numeric.subtract n x)]
  simp only [write_eq c]
theorem debit_eq {v : Debit} (ok : validDebit v = true) (c : Laws h d s o a b k) (x : Amount) :
    play (machine h v.math d) (debit v a b (o.num x.val)) () = (do withdraw s x; pure 2) := by
  have valid := (Bool.and_eq_true _ _ |>.mp ok).1
  have read : (machine h v.math d).call holding [a,b] () = (do return (o.num (← s.read).val,())) := by
    change (do return (← d.read a b,())) = _
    rw [c.read,bind_assoc]
    simp
  simp only [debit_run ok,requests,play,read,withdraw,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext n
  rw [SupplyHook.le_ok (liftNumbers (s := s) c.numeric v.math d) x n]
  split
  · rw [bind_assoc]
    exact decrease_eq valid c n x
  · exact reject_eq c _ _ (by decide)
end BalanceMath
