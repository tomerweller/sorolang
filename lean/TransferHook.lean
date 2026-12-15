import TransferDispatch
namespace TransferKind
open WasmExecution WasmDecode
open WasmExpr (shortSymbol pack)
open RemovalRuntime (Host layer privateCall host)
open EmptySeeds (lengthFn itemFn)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
inductive Kind where
  | standard | delegated | forced | recovery
  deriving DecidableEq
def label : Kind → String
  | .standard => "Standard"
  | .delegated => "Delegated"
  | .forced => "Forced"
  | .recovery => "Recovery"
def exempt (k : Kind) := k == .forced || k == .recovery
variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure TagLaw (h : Host m) (k : Kind) (w : Nat) : Prop where
  small : w &&& 64 = 0 → w = shortSymbol (label k)
  large : w &&& 64 ≠ 0 → ∀ j, ∃ r,
    h.call WideCompare.cmp [w,shortSymbol (label j)] .ready = pure (r,.ready) ∧ (r = 0 ↔ k = j)
structure VectorLaw (h : Host m) (k : Kind) (v w : Nat) : Prop where
  tag : TagLaw h k w
  read : h.call itemFn [v,pack 0] .ready = pure (w,.ready)
  length : h.call lengthFn [v] .ready = pure (pack (if k = .delegated then 2 else 1),.ready)
  payload : k = .delegated → ∃ d, h.call itemFn [v,pack 1] .ready = pure (d,.ready) ∧ d &&& 255 = 77
variable {i : Image} {h : Host m} {k : Kind} {w v a b t : Nat}
theorem test_eq (f : RemovalRuntime.Local m) (law : TagLaw h k w) (j : Kind) (yes no : Trace) :
    play (layer h f) (UnionTag.test w (shortSymbol (label j)) yes no) .ready =
      play (layer h f) (if k = j then yes else no) .ready := by
  unfold UnionTag.test
  split
  · rename_i small
    rw [law.small small]
    have eq : shortSymbol (label k) = shortSymbol (label j) ↔ k = j := by
      cases k <;> cases j <;> decide +kernel
    simp only [eq]
  · rename_i large
    obtain ⟨r,call,eq⟩ := law.large large j
    rw [play,host _ _ WideCompare.cmp (by decide),call,pure_bind]
    simp only [eq]
theorem sized_eq (f : RemovalRuntime.Local m) (law : VectorLaw h k v w) (del : Bool) (hd : del = decide (k = .delegated))
    (next : Trace) :
    play (layer h f) (sized v del next) .ready = play (layer h f) next .ready := by
  rw [sized,play,host _ _ lengthFn (by decide),law.length,pure_bind,hd]
  simp only [decide_eq_true_eq,↓reduceIte]
  split
  · rename_i d
    obtain ⟨z,get,tag⟩ := law.payload d
    rw [play,host _ _ itemFn (by decide),get,pure_bind]
    simp only [tag,↓reduceIte]
  · rfl
theorem choose_eq (f : RemovalRuntime.Local m) (law : VectorLaw h k v w) (next : Trace) :
    play (layer h f) (choose v w next) .ready =
      if exempt k then pure 2 else play (layer h f) next .ready := by
  unfold choose
  have std := test_eq f law.tag .standard
  have del := test_eq f law.tag .delegated
  have force := test_eq f law.tag .forced
  have recov := test_eq f law.tag .recovery
  simp only [label] at std del force recov
  rw [std]
  cases k with
  | standard => exact sized_eq f law false rfl next
  | delegated =>
    simp only [reduceCtorEq,↓reduceIte]
    rw [del]
    exact sized_eq f law true rfl next
  | forced =>
    simp only [reduceCtorEq,↓reduceIte]
    rw [del,ite_eq_right (by decide : Kind.forced ≠ .delegated),force]
    exact sized_eq f law false rfl (.result 2)
  | recovery =>
    simp only [reduceCtorEq,↓reduceIte]
    rw [del,ite_eq_right (by decide : Kind.recovery ≠ .delegated),
      force,ite_eq_right (by decide : Kind.recovery ≠ .forced),recov]
    exact sized_eq f law false rfl (.result 2)

structure Ordinary (i : Image) (h : Host m) (a b t : Nat) (s u : ListedRead.Source m)
    (deny : m Unit) : Prop where
  fromAddr : ∃ x o, h.call fieldFn [a,shortSymbol "address"] .ready = pure (x,.ready) ∧
    ScopedRead.Laws s h o i.read.ptr t x
  toAddr : ∃ y p, h.call fieldFn [b,shortSymbol "address"] .ready = pure (y,.ready) ∧
    ScopedRead.Laws u h p i.read.ptr t y
  fail : h.call MemberFrames.fail [MemberFrames.errorWord 388] .ready = (do deny; pure (2,.ready))
variable {s u : ListedRead.Source m} {deny : m Unit}
def eval (k : Kind) (s u : ListedRead.Source m) (deny : m Unit) : m Unit := do
  if exempt k then pure () else
    if !(← permitted s u) then deny
theorem agreement (ok : privateOK i = true) (law : VectorLaw h k v w)
    (ordinary : exempt k = false → Ordinary i h a b t s u deny)
    (stop : ∀ f g : Unit → m Nat, (deny >>= f) = (deny >>= g)) :
    play (layer h (outer i h)) (requests a b v t) .ready = (do eval k s u deny; pure 2) := by
  rw [requests,play,host _ _ itemFn (by decide),law.read,pure_bind]
  change play (layer h (outer i h)) (choose v w (fields a b t)) .ready = _
  rw [choose_eq _ law,eval]
  cases ex : exempt k with
  | true => simp
  | false =>
    have c := ordinary ex
    obtain ⟨x,o,left,laws⟩ := c.fromAddr
    obtain ⟨y,p,right,lawt⟩ := c.toAddr
    simp only [Bool.false_eq_true,↓reduceIte,fields]
    rw [play,host _ _ fieldFn (by decide),left,pure_bind]
    simp only [laws.userTag,↓reduceIte]
    rw [play,host _ _ fieldFn (by decide),right,pure_bind]
    simp only [lawt.userTag,↓reduceIte]
    rw [privateCall _ _ _ rfl,private_eq ok laws lawt]
    simp only [bind_assoc,pure_bind]
    apply congrArg (Bind.bind _)
    funext value
    cases value
    · simp only [checked,Bool.toNat_false,↓reduceIte,play,host _ _ MemberFrames.fail (by decide),
        c.fail,bind_assoc,pure_bind,Bool.not_false]
      exact stop _ _
    · simp [checked,play]
open RankFrames (Ends)
theorem test_ends (w name : Nat) {yes no : Trace} (y : Ends yes) (n : Ends no) :
    Ends (UnionTag.test w name yes no) := by
  unfold UnionTag.test
  split
  · split <;> assumption
  · refine .request fun _ _ => ?_
    split <;> assumption
theorem sized_ends (v : Nat) (del : Bool) {next : Trace} (h : Ends next) : Ends (sized v del next) := by
  refine .request fun _ _ => ?_
  split
  · split
    · refine .request fun _ _ => ?_
      split
      · exact h
      · exact .trap
    · exact .trap
  · split
    · exact h
    · exact .trap
theorem ends (a b v t : Nat) : Ends (requests a b v t) := by
  have proj : Ends (fields a b t) := by
    refine .request fun _ _ => ?_
    split
    · refine .request fun _ _ => ?_
      split
      · refine .request fun _ _ => ?_
        unfold checked
        split
        · exact .request fun _ _ => .trap
        · exact .result
      · exact .trap
    · exact .trap
  exact .request fun _ _ => test_ends _ _ (sized_ends _ _ proj)
    (test_ends _ _ (sized_ends _ _ proj) (test_ends _ _ (sized_ends _ _ .result)
      (test_ends _ _ (sized_ends _ _ .result) .trap)))
end TransferKind
