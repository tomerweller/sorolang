import BalanceCredit
namespace BalanceMath
open WasmExecution
open SupplyRead (Amount validate)
open SupplyHook (Numbers Host maxValue join2 sub add limit)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
variable {m : Type → Type} [Monad m] [LawfulMonad m]
def enforce (s : Source m) (read : m Amount) (ex : Bool) (z : Amount) : m Unit := do
  if ex then s.save z
  else if z.val ≤ (← read).val then s.save z else s.fail 393
def deposit (s : Source m) (read : m Amount) (x : Amount) (ex : Bool) : m Unit := do
  let n ← s.read
  let r ← validate s.overflow (maxValue.val-n.val)
  if x.val ≤ r.val then enforce s read ex (← validate s.overflow (n.val+x.val))
  else s.fail 391
variable {h : Host m} {i : Image} {d : Nested m} {s : Source m} {o : Numbers}
  {a b k : Nat} {read : m Amount}
theorem store_eq (ok : accepts i = true) (c : Laws h d s o a b k) (z : Amount) :
    play (machine h i d) (store a b (o.num z.val)) () = (do s.save z; pure 2) := by
  simp only [store,play,key_eq ok c,pure_bind,write_eq c]
theorem enforce_eq (ok : accepts i = true) (c : Laws h d s o a b k)
    (get : d.limit a = (do return o.num (← read).val)) (ex : Bool) (z : Amount) :
    play (machine h i d) (if ex.toNat % 2^32 = 0 then cap a b (o.num z.val)
      else store a b (o.num z.val)) () = (do enforce s read ex z; pure 2) := by
  cases ex
  · have query : (machine h i d).call limit [a] () = (do return (o.num (← read).val,())) := by
      change (do return (← d.limit a,())) = _
      rw [get,bind_assoc]
      simp
    simp only [Bool.toNat_false,Nat.zero_mod,↓reduceIte,cap,play,query,bind_assoc,pure_bind,
      enforce,Bool.false_eq_true]
    apply congrArg (Bind.bind _)
    funext y
    rw [SupplyHook.le_ok (liftNumbers (s := s) c.numeric i d) z y]
    split
    · exact store_eq ok c z
    · exact reject_eq c _ _ (by decide)
  · exact store_eq ok c z
theorem increase_eq (ok : accepts i = true) (c : Laws h d s o a b k)
    (get : d.limit a = (do return o.num (← read).val)) (ex : Bool) (n x : Amount) :
    play (machine h i d) (increase a b (o.num x.val) (o.num n.val) ex.toNat) () =
      (do enforce s read ex (← validate s.overflow (n.val+x.val)); pure 2) := by
  have range : -(2^128) ≤ n.val+x.val ∧ n.val+x.val < 2^128 := by
    have hn := n.property
    have hx := x.property
    unfold SignedLimbs.fits at *
    omega
  rw [increase,arithmetic_eq (s := s) (d := d) ok c.numeric add n x _ range (c.numeric.plus n x)]
  apply congrArg (Bind.bind _)
  funext z
  exact enforce_eq ok c get ex z
theorem credit_eq {v : Debit} (ok : validCredit v = true) (c : Laws h d s o a b k)
    (get : d.limit a = (do return o.num (← read).val)) (x : Amount) (ex : Bool) :
    play (machine h v.math d) (credit v a b (o.num x.val) ex) () =
      (do deposit s read x ex; pure 2) := by
  have valid := (Bool.and_eq_true _ _ |>.mp ok).1
  have initial : (machine h v.math d).call holding [a,b] () = (do return (o.num (← s.read).val,())) := by
    change (do return (← d.read a b,())) = _
    rw [c.read,bind_assoc]
    simp
  have maximum : (machine h v.math d).call join2 [2^63-1,2^64-1] () =
      pure (o.num maxValue.val,()) := c.numeric.maximum
  simp only [credit_run ok,creditRequests,play,initial,deposit,bind_assoc,pure_bind,room,maximum]
  apply congrArg (Bind.bind _)
  funext n
  have range : -(2^128) ≤ maxValue.val-n.val ∧ maxValue.val-n.val < 2^128 := by
    have hn := n.property
    have hx := maxValue.property
    unfold SignedLimbs.fits at *
    omega
  rw [arithmetic_eq (s := s) (d := d) valid c.numeric sub maxValue n _ range (c.numeric.subtract maxValue n)]
  apply congrArg (Bind.bind _)
  funext r
  rw [SupplyHook.le_ok (liftNumbers (s := s) c.numeric v.math d) x r]
  split
  · rw [bind_assoc]
    exact increase_eq valid c get ex n x
  · exact reject_eq c _ _ (by decide)
end BalanceMath
