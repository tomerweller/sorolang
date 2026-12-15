import AddressFold
import LockSum
namespace LockFold
open WasmDecode WasmExecution
open SingletonSeeds (module labels call body loadTwo)
open EmptySeeds (itemFn)
open AddressFold (back loads resume)
open WasmExpr (pack)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

-- Record folds keep the final accumulator. The field projection before
-- some folds reserves another local, so the limit and scratch may move.
structure Layout where
  base : Nat
  limit : Nat
  item : Nat
  callback : Nat
  ordered : base + 2 < limit ∧ limit < item
def guardOps (j : Nat) : Ops := [(34,j),(66,255),(131,0),(66,76),(82,0),(4,64),(0,0),(11,0)]
def iter (p : Layout) := body p.base (p.base+1) (p.base+2) p.limit p.item 18 p.callback (guardOps p.item)
def rest (p : Layout) := (32,p.item)::(32,p.base+2)::(16,p.callback)::back p.base
def exec (is : List Import) (p : Layout) (tail : Ops) (f : Nat) (l : Locals) :=
  frames (module is) f (labels (iter p) tail) (iter p) [] l
def step (p : Layout) (l : Locals) (w a : Nat) :=
  update (update (update l p.item w) (p.base+1) a) (p.base+2) ((l (p.base+2)+2^32)%2^64)
def walk (fn : Import) (v : Nat) (k : Nat → Trace) : Nat → Nat → Nat → Trace
  | 0,_,a => k a
  | n+1,j,a => .request itemFn [v,pack j] fun w =>
    if w &&& 255 = 76 then .request fn [a,w,pack j] (walk fn v k n (j+1)) else .trap
theorem branch (is : List Import) (p : Layout) (tail : Ops) (f : Nat) (l : Locals) :
    exec is p tail (f+4) l =
    if (if l (p.base+2) ≥ l p.limit then 1 else 0 : Nat) = 0 then
      frames (module is) f (labels (iter p) tail)
        ((32,p.base+1)::(32,p.base)::(32,p.base+2)::(16,18)::(guardOps p.item ++ rest p)) [] l
    else frames (module is) f [] tail [] l := rfl
theorem test (m : Module) (f j w a : Nat) (ls : List Label) (tail : Ops) (l : Locals) :
    frames m (f+7) ls (guardOps j ++ tail) [w,a] l =
    if w &&& 255 = 76 then frames m (f+1) ls tail [a] (update l j w) else .trap := by
  refine Eq.trans (b := if (if w &&& 255 = 76 then 0 else 1 : Nat) = 0 then
    frames m (f+1) ls tail [a] (update l j w) else .trap) ?_ ?_
  · rfl
  by_cases tag : w &&& 255 = 76 <;> simp [tag]
variable {is : List Import} {p : Layout} {fn : Import}
theorem more (hg : is[18]? = some itemFn) (hc : is[p.callback]? = some fn)
    (arity : fn.2.2 = 3) (tail : Ops) (f : Nat) (l : Locals) (lt : ¬l (p.base+2) ≥ l p.limit) :
    exec is p tail (f+23) l = .request itemFn [l p.base,l (p.base+2)] fun w =>
      if w &&& 255 = 76 then .request fn [l (p.base+1),w,l (p.base+2)] fun a =>
        exec is p tail f (step p l w a) else .trap := by
  rw [branch _ _ _ (f+19),ite_eq_right lt,ite_eq_left rfl,loads _ (f+16)]
  let ls := labels (iter p) tail
  refine Eq.trans (call hg (f+15) ls (guardOps p.item ++ rest p)
    [l (p.base+2),l p.base] [l (p.base+1)] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext w
  rw [test _ (f+8)]
  split
  · have ord := p.ordered
    have idx : update l p.item w (p.base+2) = l (p.base+2) := by
      simp [update,show p.base+2 ≠ p.item by omega]
    rw [rest,loadTwo _ (f+7),idx,show update l p.item w p.item = w by simp [update]]
    refine Eq.trans (call hc (f+6) ls (back p.base) [l (p.base+2),w,l (p.base+1)] []
      (update l p.item w) arity) ?_
    apply congrArg (Trace.request _ _)
    funext a
    refine (resume _ (iter p) tail p.base f a (update l p.item w)).trans ?_
    rw [idx]
    rfl
  · rfl
theorem loop_run (hg : is[18]? = some itemFn) (hc : is[p.callback]? = some fn)
    (arity : fn.2.2 = 3) (tail : Ops) (fuel : Nat) (k : Nat → Trace) (inv : Locals → Prop)
    (preserve : ∀ l w a, inv l → inv (step p l w a))
    (finish : ∀ l, inv l → frames (module is) fuel [] tail [] l = k (l (p.base+1)))
    (v n j limit a : Nat) (l : Locals) (count : j+n = limit) (bound : limit < 2^32)
    (valid : inv l) (vec : l p.base = v) (acc : l (p.base+1) = a)
    (idx : l (p.base+2) = pack j) (size : l p.limit = pack limit) :
    exec is p tail (n*23+fuel+4) l = walk fn v k n j a := by
  have ord := p.ordered
  induction n generalizing j a l with
  | zero =>
    have ge : l (p.base+2) ≥ l p.limit := by rw [idx,size]; unfold pack; omega
    rw [Nat.zero_mul,Nat.zero_add,branch,ite_eq_left ge,ite_eq_right (by decide : (1:Nat) ≠ 0),
      finish l valid,acc,walk]
  | succ n ih =>
    have lt : ¬l (p.base+2) ≥ l p.limit := by rw [idx,size]; unfold pack; omega
    have inc : (l (p.base+2) + 2^32)%2^64 = pack (j+1) := by
      rw [idx]; unfold pack; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [show (n+1)*23+fuel+4 = n*23+fuel+4+23 by omega,more hg hc arity _ _ _ lt,walk]
    have next (w b : Nat) : exec is p tail (n*23+fuel+4) (step p l w b) = walk fn v k n (j+1) b := by
      apply ih (j+1) b _ (by omega) (preserve _ _ _ valid)
      · simp [step,update,vec,show p.base ≠ p.item by omega]
      · simp [step,update]
      · simp only [step,update,↓reduceIte,inc]
      · simp [step,update,size,show p.limit ≠ p.item by omega,show p.limit ≠ p.base+1 by omega,
          show p.limit ≠ p.base+2 by omega]
    simp only [next,vec,idx,acc]
theorem ends (fn : Import) (v n j a : Nat) (k : Nat → Trace) (done : ∀ z, RankFrames.Ends (k z)) :
    RankFrames.Ends (walk fn v k n j a) := by
  induction n generalizing j a with
  | zero => exact done _
  | succ n ih =>
    refine .request fun _ _ => ?_
    split
    · exact .request fun _ _ => ih _ _
    · exact .trap
variable {m : Type → Type} [Monad m] [LawfulMonad m] {α β σ : Type}
def fold (cb : β → α → Nat → m β) : List α → Nat → β → m β
  | [],_,a => pure a
  | x::xs,j,a => do fold cb xs (j+1) (← cb a x j)
theorem walk_eq (h : Runtime m σ) (st : σ) (v : Nat) (word : α → Nat) (enc : β → Nat)
    (cb : β → α → Nat → m β) (k : Nat → Trace) (xs : List α) (j : Nat) (a : β)
    (get : ∀ t x, xs[t]? = some x →
      h.call itemFn [v,pack (j+t)] st = pure (word x,st))
    (applyOne : ∀ t x, xs[t]? = some x → word x &&& 255 = 76 ∧
      ∀ z, h.call fn [enc z,word x,pack (j+t)] st = (do return (enc (← cb z x (j+t)),st))) :
    play h (walk fn v k xs.length j (enc a)) st =
      (do play h (k (enc (← fold cb xs j a))) st) := by
  induction xs generalizing j a with
  | nil => simp [walk,fold]
  | cons x xs ih =>
    have next (z : β) := ih (j+1) z (fun t y hy => by
      rw [show j+1+t = j+(t+1) by omega]
      exact get (t+1) y hy) (fun t y hy => by
      rw [show j+1+t = j+(t+1) by omega]
      exact applyOne (t+1) y hy)
    obtain ⟨tag,eq⟩ := applyOne 0 x rfl
    have first := get 0 x rfl
    rw [Nat.add_zero] at first eq
    rw [List.length_cons,walk,play,first]
    simp only [pure_bind,tag,↓reduceIte,play,eq,bind_assoc,next,fold]
theorem fold_eq (cb : β → α → Nat → m β) (logical : Int → α → Int → m Int) (val : β → Int)
    (same : ∀ a x (j : Nat), (do return val (← cb a x j)) = logical (val a) x j)
    (xs : List α) (j : Nat) (a : β) :
    (do return val (← fold cb xs j a)) =
      (xs.zipIdx j).foldlM (fun z p => logical z p.1 p.2) (val a) := by
  induction xs generalizing j a with
  | nil => simp [fold]
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.foldlM_cons,← same a x j,fold]
    simp only [bind_assoc,pure_bind,ih]

def layout : Layout := ⟨4,7,8,41,by decide⟩
def sumFn : Import := ([],[91],3)
def slots := LockMath.imports ++ List.replicate 8 ([],[],0) ++ [sumFn]
def entryOps (tail : Ops) : Ops := [(32,2),(33,4),(66,11),(33,5),(32,4),(16,17),
  (33,7),(66,pack 0),(33,6),(2,64),(3,64)] ++ iter layout ++ [(11,0),(11,0)] ++ tail
def seed (l : Locals) := update (update l 4 (l 2)) 5 11
def start (l : Locals) (n : Nat) := update (update (seed l) 7 (pack n)) 6 (pack 0)
def afterLength (tail : Ops) : Ops :=
  (33,7)::(66,pack 0)::(33,6)::(2,64)::(3,64)::(iter layout ++ [(11,0),(11,0)] ++ tail)
theorem setup (m : Module) (f : Nat) (rest : Ops) (l : Locals) :
    frames m (f+5) [] ((32,2)::(33,4)::(66,11)::(33,5)::(32,4)::rest) [] l =
      frames m f [] rest [l 2] (seed l) := rfl
theorem init (is : List Import) (f n : Nat) (tail : Ops) (l : Locals) :
    frames (module is) (f+5) [] (afterLength tail) [pack n] (seed l) =
      exec is layout tail f (start l n) := rfl
theorem preset (is : List Import) (hl : is[17]? = some EmptySeeds.lengthFn)
    (hg : is[18]? = some itemFn) (hc : is[41]? = some sumFn)
    (tail : Ops) (fuel n : Nat) (bound : n < 2^32) (l : Locals) (k : Nat → Trace)
    (finish : ∀ u : Locals, u 0 = l 0 → u 1 = l 1 → u 2 = l 2 →
      frames (module is) fuel [] tail [] u = k (u 5)) :
    ∃ next, frames (module is) (n*23+fuel+15) [] (entryOps tail) [] l =
      .request EmptySeeds.lengthFn [l 2] next ∧ next (pack n) = walk sumFn (l 2) k n 0 11 := by
  have first := setup (module is) (n*23+fuel+10) ((16,17)::afterLength tail) l
  refine ⟨_,first.trans (call hl (n*23+fuel+9) [] (afterLength tail) [l 2] [] (seed l) rfl),?_⟩
  rw [init is (n*23+fuel+4)]
  let inv := fun u : Locals => u 0 = l 0 ∧ u 1 = l 1 ∧ u 2 = l 2
  exact loop_run (p := layout) hg hc rfl tail fuel k inv
    (fun _ _ _ h => h) (fun u h => finish u h.1 h.2.1 h.2.2)
    (l 2) n 0 n 11 (start l n) (Nat.zero_add _) bound ⟨rfl,rfl,rfl⟩ rfl rfl rfl rfl
def decode (bs md : Bytes) : Option Ops := do
  let d ← ExportSlice.directory md bs
  let f ← d.lookup (← d.exports.lookup "preset_locks".toUTF8.toList)
  guard (d.imports == LockMath.imports && f.arity == 4 && f.code.1 == 6)
  return (f.code.2.drop 54).take 39
def accepts (ops : Ops) := ops == entryOps [(32,5)]
def trace (ops : Ops) (n v : Nat) :=
  frames (module slots) (n*23+2+15) [] ops [] (CheckedRole.localArgs [0,0,v])
theorem sound {ops : Ops} (ok : accepts ops = true) (n v : Nat) (bound : n < 2^32) :
    ∃ next, trace ops n v = .request EmptySeeds.lengthFn [v] next ∧
      next (pack n) = walk sumFn v Trace.result n 0 11 := by
  rw [accepts,beq_iff_eq] at ok
  rw [trace,ok]
  exact preset slots rfl rfl rfl [(32,5)] 2 n bound _ Trace.result fun _ _ _ _ => rfl
end LockFold
