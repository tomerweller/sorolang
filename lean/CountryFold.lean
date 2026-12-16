import ScopedBatch
namespace CountryFold
open WasmDecode WasmExecution
open SingletonSeeds (module labels body call)
open EmptySeeds (lengthFn itemFn)
open WasmExpr (pack)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def guardOps : Ops := [(34,6),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0)]
def iter (get cb : Nat) := body 2 3 4 5 6 get cb guardOps
-- One source body discards the final accumulator, the others bind it.
def tail (discard : Bool) : Ops := [(32,3),if discard then (26,0) else (33,7),(66,2)]
def loop (discard : Bool) (get cb : Nat) :=
  [(33,5),(66,pack 0),(33,4),(2,64),(3,64)] ++ iter get cb ++ [(11,0),(11,0)] ++ tail discard
def ops (discard : Bool) (len get cb : Nat) :=
  [(32,1),(33,2),(32,0),(33,3),(32,2),(16,len)] ++ loop discard get cb
def stack (discard : Bool) (get cb : Nat) := labels (iter get cb) (tail discard)
def exec (is : List Import) (discard : Bool) (get cb f : Nat) (l : Locals) :=
  frames (module is) f (stack discard get cb) (iter get cb) [] l
def back : Ops := [(33,3),(32,4),(66,2^32),(124,0),(33,4),(12,0)]
def calls (cb : Nat) : Ops := (32,6)::(32,4)::(16,cb)::back
def advance (l : Locals) (w a : Nat) :=
  update (update (update l 6 w) 3 a) 4 ((l 4 + 2^32)%2^64)
def walk (fn : Import) (v : Nat) : Nat → Nat → Nat → Trace
  | 0,_,_ => .result 2
  | n+1,j,a => .request itemFn [v,pack j] fun w =>
    if w % 2^32 = 4 then .request fn [a,w,pack j] (walk fn v n (j+1)) else .trap

variable {is : List Import} {get cb len : Nat} {fn : Import}
theorem branch (is : List Import) (d : Bool) (get cb f : Nat) (l : Locals) :
    exec is d get cb (f+4) l =
    if (if l 4 ≥ l 5 then 1 else 0 : Nat) = 0 then
      frames (module is) f (stack d get cb)
        ((32,3)::(32,2)::(32,4)::(16,get)::(guardOps ++ calls cb)) [] l
    else frames (module is) f [] (tail d) [] l := rfl
theorem test (m : Module) (f w a : Nat) (ls : List Label) (rest : Ops) (l : Locals) :
    frames m (f+6) ls (guardOps ++ rest) [w,a] l =
    if w % 2^32 = 4 then frames m (f+1) ls rest [a] (update l 6 w) else .trap := by
  refine Eq.trans (b := if (if w % 2^32 = 4 then 0 else 1 : Nat) = 0 then
    frames m (f+1) ls rest [a] (update l 6 w) else .trap) ?_ ?_
  · rfl
  by_cases tag : w % 2^32 = 4 <;> simp [tag]
theorem resume (m : Module) (code rest : Ops) (f a : Nat) (l : Locals) :
    frames m (f+6) (labels code rest) back [a] l =
      frames m f (labels code rest) code [] (update (update l 3 a) 4 ((l 4 + 2^32)%2^64)) := rfl
theorem loads (m : Module) (f : Nat) (ls : List Label) (rest : Ops) (l : Locals) :
    frames m (f+3) ls ((32,3)::(32,2)::(32,4)::rest) [] l =
      frames m f ls rest [l 4,l 2,l 3] l := rfl
theorem more (hg : is[get]? = some itemFn) (hc : is[cb]? = some fn)
    (arity : fn.2.2 = 3) (d : Bool) (f : Nat) (l : Locals) (lt : ¬l 4 ≥ l 5) :
    exec is d get cb (f+22) l = .request itemFn [l 2,l 4] fun w =>
      if w % 2^32 = 4 then .request fn [l 3,w,l 4] fun a =>
        exec is d get cb f (advance l w a) else .trap := by
  rw [branch _ _ _ _ (f+18),ite_eq_right lt,ite_eq_left rfl,loads _ (f+15)]
  let ls := stack d get cb
  refine Eq.trans (call hg (f+14) ls (guardOps ++ calls cb) [l 4,l 2] [l 3] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext w
  rw [test _ (f+8)]
  split
  · rw [calls,SingletonSeeds.loadTwo _ (f+7)]
    refine Eq.trans (call hc (f+6) ls back [l 4,w,l 3] [] (update l 6 w) arity) ?_
    apply congrArg (Trace.request _ _)
    funext a
    exact resume _ (iter get cb) (tail d) f a (update l 6 w)
  · rfl
theorem loop_run (hg : is[get]? = some itemFn) (hc : is[cb]? = some fn)
    (arity : fn.2.2 = 3) (d : Bool) (v n j limit a : Nat) (l : Locals)
    (count : j+n = limit) (bound : limit < 2^32)
    (vec : l 2 = v) (acc : l 3 = a) (idx : l 4 = pack j) (size : l 5 = pack limit) :
    exec is d get cb (n*22+8) l = walk fn v n j a := by
  induction n generalizing j a l with
  | zero =>
    have ge : l 4 ≥ l 5 := by rw [idx,size]; unfold pack; omega
    rw [show 0*22+8 = 4+4 from rfl,branch,ite_eq_left ge,ite_eq_right (by decide : (1:Nat) ≠ 0)]
    cases d <;> rfl
  | succ n ih =>
    have lt : ¬l 4 ≥ l 5 := by rw [idx,size]; unfold pack; omega
    have inc : (l 4 + 2^32)%2^64 = pack (j+1) := by
      rw [idx]; unfold pack; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [show (n+1)*22+8 = n*22+8+22 by omega,more hg hc arity d _ l lt,walk]
    have next (w b : Nat) : exec is d get cb (n*22+8) (advance l w b) = walk fn v n (j+1) b := by
      apply ih (j+1) b (advance l w b) (by omega)
      · simp [advance,update,vec]
      · simp [advance,update]
      · simp only [advance,update,↓reduceIte,inc]
      · simp [advance,update,size]
    simp only [next,vec,idx,acc]
theorem start (is : List Import) (d : Bool) (get cb f n : Nat) (l : Locals) :
    frames (module is) (f+5) [] (loop d get cb) [pack n] l =
      exec is d get cb f (update (update l 5 (pack n)) 4 (pack 0)) := rfl
theorem runs (hl : is[len]? = some lengthFn) (hg : is[get]? = some itemFn)
    (hc : is[cb]? = some fn) (arity : fn.2.2 = 3) (d : Bool) (n : Nat) (bound : n < 2^32) (l : Locals) :
    ∃ k, frames (module is) (n*22+19) [] (ops d len get cb) [] l =
      .request lengthFn [l 1] k ∧ k (pack n) = walk fn (l 1) n 0 (l 0) := by
  let t := update (update l 2 (l 1)) 3 (l 0)
  let rest := loop d get cb
  have init : frames (module is) (n*22+19) [] (ops d len get cb) [] l =
      frames (module is) (n*22+14) [] ((16,len)::rest) [l 1] t :=
    SingletonSeeds.setup _ (n*22+14) 1 0 2 3 ((16,len)::rest) l
  refine ⟨_,init.trans (call hl (n*22+13) [] rest [l 1] [] t rfl),?_⟩
  exact (start is d get cb (n*22+8) n t).trans
    (loop_run hg hc arity d (l 1) n 0 n _ _ (Nat.zero_add _) bound rfl rfl rfl rfl)
theorem ends (fn : Import) (v n j a : Nat) : RankFrames.Ends (walk fn v n j a) := by
  induction n generalizing j a with
  | zero => exact .result
  | succ n ih =>
    refine .request fun _ _ => ?_
    split
    · exact .request fun _ _ => ih _ _
    · exact .trap
open RemovalRuntime (Host Local layer privateCall host)
open ScopedBatch (changes)
open WasmExpr (U)
variable {m : Type → Type} [Monad m] [LawfulMonad m]
theorem fold_eq (change : Int → m Unit) (step : String → Int → Int → m String)
    (token : String) (cb : ∀ y j, step token y j = (do change y; pure token))
    (ys : List Int) (j : Nat) :
    (ys.zipIdx j).foldlM (fun a p => step a p.1 p.2) token =
      (do changes change ys; pure token) := by
  induction ys generalizing j with
  | nil => simp [changes]
  | cons y ys ih =>
    rw [List.zipIdx_cons,List.foldlM_cons,cb,changes]
    simp only [bind_assoc,pure_bind,ih]
theorem walk_eq (h : Host m) (localFn : Local m) (mark : fn.1 = [])
    (v a : Nat) (change : Int → m Unit) (ys : List U) (j : Nat)
    (read : ∀ k y, ys[k]? = some y → h.call itemFn [v,pack (j+k)] .ready = pure (pack y.val,.ready))
    (step : ∀ y ∈ ys, ∀ k, localFn fn [a,pack y.val,k] = (do change y.val; pure a)) :
    play (layer h localFn) (walk fn v ys.length j a) .ready =
      (do changes change (ys.map fun n => (n.val : Int)); pure 2) := by
  induction ys generalizing j with
  | nil => simp [walk,changes,play]
  | cons y ys ih =>
    have next := ih (j+1) (fun k z hz => by
      rw [show j+1+k = j+(k+1) by omega]
      exact read (k+1) z hz) (fun z hz => step z (by simp [hz]))
    have first := read 0 y rfl
    have tag : pack y.val % 2^32 = 4 := by unfold pack; omega
    rw [Nat.add_zero] at first
    rw [List.length_cons,walk,play,host _ _ itemFn (by decide),first]
    simp only [pure_bind,tag,↓reduceIte,privateCall _ _ fn mark,step y (by simp),
      bind_assoc,next,List.map_cons,changes]
theorem agreement (hl : is[len]? = some lengthFn) (hg : is[get]? = some itemFn)
    (hc : is[cb]? = some fn) (arity : fn.2.2 = 3) (mark : fn.1 = [])
    (d : Bool) (h : Host m) (localFn : Local m) (v a : Nat) (change : Int → m Unit)
    (ys : List U) (bound : ys.length < 2^32)
    (length : h.call lengthFn [v] .ready = pure (pack ys.length,.ready))
    (read : ∀ k y, ys[k]? = some y → h.call itemFn [v,pack k] .ready = pure (pack y.val,.ready))
    (step : ∀ y ∈ ys, ∀ k, localFn fn [a,pack y.val,k] = (do change y.val; pure a)) :
    play (layer h localFn) (frames (module is) (ys.length*22+19) [] (ops d len get cb)
      [] (CheckedRole.localArgs [a,v])) .ready =
      (do changes change (ys.map fun n => (n.val : Int)); pure 2) := by
  obtain ⟨k,init,rest⟩ := runs hl hg hc arity d _ bound (CheckedRole.localArgs [a,v])
  change _ = Trace.request lengthFn [v] k at init
  change k _ = walk fn v _ 0 a at rest
  rw [init,play,host _ _ lengthFn (by decide),length,pure_bind]
  change play (layer h localFn) (k (pack ys.length)) .ready = _
  rw [rest]
  exact walk_eq h localFn mark v a change ys 0 (by simpa using read) step
end CountryFold
