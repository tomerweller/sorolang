import SettlementArithmetic
namespace SwapAgreement
open Soro Soro_Swap WasmExecution WasmByteRequests
open SettlementFrames (image name locals order body atLeast reject settle pay deposit changeDue
  method selfFn callFn authFn failFn)
open SettlementArithmetic (Machine compare_ok change_ok)
open SwapSource (Valid send)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Objects extends SettlementArithmetic.Numbers where
  addr : Address → Nat
  vec : List Nat → Nat
def scope (a b : Address) (x y : Int) : List Val :=
  [.text "Address" a,.text "Address" b,.number "i128" x,.number "i128" y]
structure Laws (h : Machine) (o : Objects) : Prop where
  numbers : SettlementArithmetic.Laws h o.toNumbers
  address : ∀ a, o.addr a &&& 255 = 77
  vector : h.call vectorFn [] () = pure (o.vec [],())
  push : ∀ xs v, h.call pushFn [o.vec xs,v] () = pure (o.vec (xs ++ [v]),())
  current : h.call selfFn [] () = (do return (o.addr (← get).self,()))
  lowB : h.call failFn [1*2^32+3] () = throw (.contract .err_TooLittleB)
  lowA : h.call failFn [2*2^32+3] () = throw (.contract .err_TooLittleA)
  auth : ∀ who a b x y, Valid x → Valid y →
    h.call authFn [o.addr who,o.vec [o.addr a,o.addr b,o.num x,o.num y]] () =
      (do authorize who true (scope a b x y); pure (2,()))
  transfer : ∀ asset src dst n, Valid n →
    h.call callFn [o.addr asset,method,o.vec [o.addr src,o.addr dst,o.num n]] () =
      (do send asset src dst n; pure (2,()))

theorem auth_ok (c : Laws h o) (who a b : Address) (x y : Int)
    (hx : Valid x) (hy : Valid y) (next : Trace) :
    play h (SettlementFrames.authorize (o.addr who) (o.addr a) (o.addr b)
      (o.num x) (o.num y) next) () =
      (do authorize who true (scope a b x y); play h next ()) := by
  simp only [SettlementFrames.authorize,play,c.vector,c.push,pure_bind,List.cons_append,
    List.nil_append,c.auth who a b x y hx hy,bind_assoc]

theorem send_ok (c : Laws h o) (asset src dst : Address) (n : Int) (hn : Valid n) (next : Trace) :
    play h (SettlementFrames.dispatch (o.addr asset) (o.vec [o.addr src,o.addr dst])
      (o.num n) next) () = (do send asset src dst n; play h next ()) := by
  simp only [SettlementFrames.dispatch,play,c.push,pure_bind,List.cons_append,List.nil_append,
    c.transfer asset src dst n hn,bind_assoc,↓reduceIte]

theorem deposit_ok (c : Laws h o) (asset seller : Address) (n : Int) (hn : Valid n) (next : Trace) :
    play h (deposit (o.addr asset) (o.addr seller) (o.num n) next) () =
      (do send asset seller (← get).self n; play h next ()) := by
  simp only [deposit,play,c.vector,c.push,c.current,pure_bind,List.cons_append,List.nil_append,
    bind_assoc,send_ok c asset seller _ n hn]

theorem pay_ok (c : Laws h o) (dst : Address) (k : Nat → Trace) :
    play h (pay (o.addr dst) k) () =
      (do play h (k (o.vec [o.addr (← get).self,o.addr dst])) ()) := by
  simp only [pay,play,c.vector,c.push,c.current,pure_bind,List.cons_append,List.nil_append,bind_assoc]

theorem refund_ok (c : Laws h o) (asset src dst : Address) (x y : Int) (hx : Valid x)
    (hy : Valid y) (next : Trace) :
    play h (changeDue (o.num x) (o.num y) fun z =>
      SettlementFrames.dispatch (o.addr asset) (o.vec [o.addr src,o.addr dst]) z next) () =
      (do let z ← checked 128 true (x-y); send asset src dst z; play h next ()) := by
  rw [change_ok c.numbers x y hx hy]
  by_cases valid : inRange 128 true (x-y) = true
  · simp [checked,valid,send_ok c asset src dst (x-y) valid]
  · simp [checked,valid]

theorem settle_ok (c : Laws h o) (asset seller buyer : Address) (x y : Int)
    (hx : Valid x) (hy : Valid y) (next : Trace) :
    play h (settle (o.addr asset) (o.addr seller) (o.addr buyer) (o.num x) (o.num y) next) () =
      (do f_settle asset seller buyer x y; play h next ()) := by
  simp only [settle,deposit_ok c asset seller x hx,pay_ok c,
    send_ok c asset _ buyer y hy,refund_ok c asset _ seller x y hx hy]
  simp [f_settle,send]

def words (o : Objects) (a b t u : Address) (x y z w : Int) :=
  [o.addr a,o.addr b,o.addr t,o.addr u,o.num x,o.num y,o.num z,o.num w]

theorem body_ok (c : Laws h o) (a b t u : Address) (x y z w : Int)
    (hx : Valid x) (hy : Valid y) (hz : Valid z) (hw : Valid w) :
    play h (body (locals (words o a b t u x y z w))) () =
      (do authorize a true (scope t u x y)
          authorize b true (scope u t z w)
          f_settle t a b x w
          f_settle u b a z y
          pure 2) := by
  simp only [body,locals,words,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    auth_ok c a t u x y hx hy,auth_ok c b u t z w hz hw,
    settle_ok c t a b x w hx hw,settle_ok c u b a z y hz hy,play]

theorem agreement (c : Laws h o) (f : Nat) (a b t u : Address) (x y z w : Int)
    (hx : Valid x) (hy : Valid y) (hz : Valid z) (hw : Valid w) :
    play h (enterExport image name (words o a b t u x y z w) (f+227)) () =
      (do f_swap a b t u x y z w; pure 2) := by
  rw [words,SettlementFrames.entry_run f _ _ _ _ _ _ _ _ (c.address a) (c.address b)
    (c.address t) (c.address u) (c.numbers.tag x hx) (c.numbers.tag y hy)
    (c.numbers.tag z hz) (c.numbers.tag w hw)]
  let l := locals (words o a b t u x y z w)
  change play h (atLeast (o.num z) (o.num y) 1 (atLeast (o.num x) (o.num w) 2 (body l))) () = _
  rw [compare_ok c.numbers z y hz hy]
  by_cases first : z ≥ y
  · rw [ite_eq_left first,compare_ok c.numbers x w hx hw]
    by_cases second : x ≥ w
    · rw [ite_eq_left second,body_ok c a b t u x y z w hx hy hz hw]
      simp [f_swap,scope,first,second]
    · rw [ite_eq_right second,reject,play,c.lowA]
      simp [f_swap,first,second]
      <;> rfl
  · rw [ite_eq_right first,reject,play,c.lowB]
    simp [f_swap,first]
    <;> rfl
end SwapAgreement
