import SupplyNumbers
namespace LockMath
open WasmDecode WasmExecution SupplyHook
open CheckedRole (localArgs)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def imports : List Import := SupplyHook.imports.take 8 ++
  [MemberFrames.newMap,MemberFrames.insert,CheckedView.vector,CheckedView.push,SetterFrames.event,
   ([109],[49],2),WideCompare.cmp,join2,add,([118],[51],1),([118],[49],2),([120],[51],0),
   ([118],[100],2),([118],[50],2),([108],[50],2),([120],[56],0),WasmKeyMemory.fromMemory,
   hi,lo,join4,limb1,limb3,limb2,limb0,sub]
def slots := imports ++ List.replicate 54 ([],[],0) ++ [wide,thin]
def upOps : Ops := [(32,0),(34,1),(66,255),(131,0),(66,11),(81,0),(4,126),
  (32,1),(66,2),(124,0),(5,0),(32,1),(16,25),(34,2),(66,63),(135,0),(32,2),(66,63),
  (135,0),(32,2),(32,1),(16,26),(16,27),(11,0)]
def downOps : Ops := [(32,0),(34,1),(66,255),(131,0),(66,13),(81,0),(4,126),
  (32,1),(66,2),(125,0),(5,0),(32,1),(16,28),(33,2)] ++ checkHigh 29 ++ checkHigh 30 ++
  [(32,2),(32,1),(16,31),(16,15),(11,0)]
def fast : Ops := [(32,0),(66,255),(131,0),(66,11),(82,0),(13,0),
  (32,1),(66,255),(131,0),(66,11),(82,0),(13,0),
  (32,0),(66,8),(135,0),(33,2),(32,1),(66,8),(135,0),(33,3),
  (32,2),(32,3),(125,0),(34,4),(66,8),(134,0),(66,8),(135,0),(32,4),(82,0),(13,0),
  (32,4),(66,8),(134,0),(66,11),(132,0),(15,0)]
def slow : Ops := [(32,0),(16,87),(32,1),(16,87),(16,32),(16,88)]
structure Image where
  up : Body
  down : Body
  minus : Body
def decode (bs md : Bytes) : Option Image := do
  let dir ← ExportSlice.directory md bs
  guard (dir.imports == imports)
  let u ← dir.lookup 87
  let d ← dir.lookup 88
  let m ← dir.lookup 89
  guard (u.arity == 1 && d.arity == 1 && m.arity == 2)
  return ⟨u.code,d.code,m.code⟩
def accepts (i : Image) :=
  i.up == (2,upOps ++ [(11,0)]) && i.down == (2,downOps ++ [(11,0)]) &&
    i.minus == (3,(2,64)::(fast ++ (11,0)::slow ++ [(11,0)]))
def limbHelper (b : Body) (x : Nat) := run imports 40 b.2.dropLast [] (localArgs [x])
-- The fast path is a flat void block. A taken br_if 0 discards the
-- block stack and continues after the end; return exits the helper.
def inside (tail : Ops) : Ops → List Nat → Locals → Trace
  | [], [], l => run slots 7 tail [] l
  | [], _, _ => .invalid
  | (13,0)::xs, t::s, l => if t = 0 then inside tail xs s l else run slots 7 tail [] l
  | (15,_)::_, w::_, _ => .result w
  | op::xs, s, l =>
    match next Outcome.ok op s l with
    | .ok stack locals => inside tail xs stack locals
    | .trap => .trap
    | .invalid => .invalid
def subtract (i : Image) (x y : Nat) : Trace := Id.run do
  let (2,64)::xs := i.minus.2.dropLast | return .invalid
  let some (body,[],tail) := arms 0 [] none xs | return .invalid
  return inside tail body [] (localArgs [x,y])
theorem helpers {i : Image} (ok : accepts i = true) :
    (∀ x, limbHelper i.up x = widen x) ∧ (∀ x, limbHelper i.down x = narrow x) ∧
    ∀ x y, x &&& 255 ≠ 11 → subtract i x y = arithmetic sub x y Trace.result := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨up,down⟩,minus⟩ := ok
  refine ⟨fun x => ?_,fun x => ?_,?_⟩
  · rw [up]
    exact Eq.trans (b := wideBranch x) rfl (wide_eq x)
  · rw [down]
    exact Eq.trans (b := narrowBranch x) rfl (narrow_eq x)
  intro x y tag
  simp only [subtract,minus]
  change (if (if x &&& 255 = 11 then 0 else 1 : Nat) = 0 then
    inside slow (fast.drop 6) [] (localArgs [x,y]) else run slots 7 slow [] (localArgs [x,y])) = _
  simp only [tag,↓reduceIte]
  rfl
theorem room {m : Type → Type} [Monad m] {h : Host m} {o : Numbers}
    {overflow : m SupplyRead.Amount} (c : Numeric h o overflow) {i : Image}
    (ok : accepts i = true) (y : Nat) :
    subtract i (o.num maxValue.val) y = arithmetic sub (o.num maxValue.val) y Trace.result := by
  apply (helpers ok).2.2
  intro eq
  have small := (c.imm maxValue eq).1
  revert small
  unfold SignedLimbs.small
  decide +kernel
open SupplyRead (Amount validate)
variable {m : Type → Type} [Monad m] [LawfulMonad m] {h : Host m} {o : Numbers}
    {overflow : m Amount} {i : Image}
def limbs (h : Host m) (i : Image) : Host m := { h with
  call := fun fn args st =>
    match fn,args with
    | ([],[65],1),[x] => do return (← play h (limbHelper i.up x) (),st)
    | ([],[66],1),[x] => do return (← play h (limbHelper i.down x) (),st)
    | _,_ => h.call fn args st }
def minusFn : Import := ([],[90],2)
def machine (h : Host m) (i : Image) : Host m := { limbs h i with
  call := fun fn args st =>
    match fn,args with
    | ([],[90],2),[x,y] => do return (← play (limbs h i) (subtract i x y) (),st)
    | _,_ => (limbs h i).call fn args st }
theorem arithmetic_eq (ok : accepts i = true) (c : Numeric h o overflow)
    (r : Host m)
    (upCall : ∀ x, r.call wide [x] () = (limbs h i).call wide [x] ())
    (downCall : ∀ x, r.call thin [x] () = (limbs h i).call thin [x] ())
    (fn : Import) (x y : Amount) (z : Int) (range : -(2^128) ≤ z ∧ z < 2^128)
    (op : r.call fn [o.big x.val,o.big y.val] () = pure (o.big z,()))
    (next : Nat → Trace) :
    play r (arithmetic fn (o.num x.val) (o.num y.val) next) () =
      (do let v ← validate overflow z; play r (next (o.num v.val)) ()) := by
  obtain ⟨up,down,_⟩ := helpers ok
  have widen (v : Amount) : r.call wide [o.num v.val] () = pure (o.big v.val,()) := by
    rw [upCall]
    change (do return (← play h (limbHelper i.up (o.num v.val)) (),())) = _
    rw [up,SupplyHook.widen_ok c v,pure_bind]
  have narrow : r.call thin [o.big z] () =
      (do return (o.num (← validate overflow z).val,())) := by
    rw [downCall]
    change (do return (← play h (limbHelper i.down (o.big z)) (),())) = _
    rw [down,SupplyHook.narrow_ok c z range,bind_assoc]
    simp
  rw [arithmetic,play,widen x,pure_bind]
  simp only [play,widen y,op,narrow,pure_bind,bind_assoc]
theorem minus_eq (ok : accepts i = true) (c : Numeric h o overflow) (y : Amount) :
    (machine h i).call minusFn [o.num maxValue.val,o.num y.val] () =
      (do return (o.num (← validate overflow (maxValue.val-y.val)).val,())) := by
  change (do return (← play (limbs h i) (subtract i (o.num maxValue.val) (o.num y.val)) (),())) = _
  have range : -(2^128) ≤ maxValue.val-y.val ∧ maxValue.val-y.val < 2^128 := by
    have bound := y.property
    unfold SignedLimbs.fits at bound
    simp only [maxValue]
    omega
  rw [room c ok,arithmetic_eq ok c (limbs h i) (fun _ => rfl) (fun _ => rfl)
    sub maxValue y _ range (c.subtract maxValue y)]
  simp [play]
theorem plus_eq (ok : accepts i = true) (c : Numeric h o overflow) (x y : Amount) :
    play (machine h i) (arithmetic add (o.num x.val) (o.num y.val) Trace.result) () =
      (do return o.num (← validate overflow (x.val+y.val)).val) := by
  have range : -(2^128) ≤ x.val+y.val ∧ x.val+y.val < 2^128 := by
    have a := x.property
    have b := y.property
    unfold SignedLimbs.fits at a b
    omega
  rw [arithmetic_eq ok c (machine h i) (fun _ => rfl) (fun _ => rfl) add x y _ range (c.plus x y)]
  simp [play]
end LockMath
