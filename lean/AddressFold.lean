import SingletonSeeds

namespace AddressFold
open WasmDecode WasmExecution
open SingletonSeeds (module labels addrGuard body loop call loadTwo)
open EmptySeeds (lengthFn itemFn)
open WasmExpr (pack)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

-- The callback receives the accumulator, the checked address and the
-- packed index. Only the completed fold discards its accumulator.
def iter (get cb : Nat) := body 3 4 5 6 7 get cb (addrGuard 7)
def tail : Ops := [(32,4),(26,0),(66,2)]
def stack (get cb : Nat) := labels (iter get cb) tail
def exec (is : List Import) (get cb f : Nat) (l : Locals) :=
  frames (module is) f (stack get cb) (iter get cb) [] l
def back : Ops := [(33,4),(32,5),(66,2^32),(124,0),(33,5),(12,0)]
def calls (cb : Nat) : Ops := (32,7)::(32,5)::(16,cb)::back
def advance (l : Locals) (w a : Nat) :=
  update (update (update l 7 w) 4 a) 5 ((l 5 + 2^32)%2^64)
def walk (fn : Import) (v : Nat) : Nat → Nat → Nat → Trace
  | 0,_,_ => .result 2
  | n+1,j,a => .request itemFn [v,pack j] fun w =>
    if w &&& 255 = 77 then .request fn [a,w,pack j] (walk fn v n (j+1)) else .trap
def setup (len get cb : Nat) : Ops :=
  [(32,1),(33,3),(32,0),(33,4),(32,3),(16,len)] ++ loop 4 5 6 (iter get cb) [(66,2)]

variable {is : List Import} {get cb len : Nat} {fn : Import}
theorem branch (is : List Import) (get cb f : Nat) (l : Locals) :
    exec is get cb (f+4) l =
    if (if l 5 ≥ l 6 then 1 else 0 : Nat) = 0 then
      frames (module is) f (stack get cb)
        ((32,4)::(32,3)::(32,5)::(16,get)::(addrGuard 7 ++ calls cb)) [] l
    else frames (module is) f [] tail [] l := rfl
theorem test (m : Module) (f w a : Nat) (ls : List Label) (rest : Ops) (l : Locals) :
    frames m (f+7) ls (addrGuard 7 ++ rest) [w,a] l =
    if w &&& 255 = 77 then frames m (f+1) ls rest [a] (update l 7 w) else .trap := by
  refine Eq.trans (b := if (if w &&& 255 = 77 then 0 else 1 : Nat) = 0 then
    frames m (f+1) ls rest [a] (update l 7 w) else .trap) ?_ ?_
  · rfl
  by_cases tag : w &&& 255 = 77 <;> simp [tag]
theorem resume (m : Module) (ops rest : Ops) (f a : Nat) (l : Locals) :
    frames m (f+6) (labels ops rest) back [a] l =
      frames m f (labels ops rest) ops [] (update (update l 4 a) 5 ((l 5 + 2^32)%2^64)) := rfl
theorem loads (m : Module) (f : Nat) (ls : List Label) (rest : Ops) (l : Locals) :
    frames m (f+3) ls ((32,4)::(32,3)::(32,5)::rest) [] l =
      frames m f ls rest [l 5,l 3,l 4] l := rfl
theorem more (hg : is[get]? = some itemFn) (hc : is[cb]? = some fn)
    (arity : fn.2.2 = 3) (f : Nat) (l : Locals) (lt : ¬l 5 ≥ l 6) :
    exec is get cb (f+23) l = .request itemFn [l 3,l 5] fun w =>
      if w &&& 255 = 77 then .request fn [l 4,w,l 5] fun a =>
        exec is get cb f (advance l w a) else .trap := by
  rw [branch _ _ _ (f+19),ite_eq_right lt,ite_eq_left rfl]
  let ls := stack get cb
  rw [loads _ (f+16)]
  refine Eq.trans (call hg (f+15) ls (addrGuard 7 ++ calls cb) [l 5,l 3] [l 4] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext w
  rw [test _ (f+8)]
  split
  · rw [calls,loadTwo _ (f+7)]
    refine Eq.trans (call hc (f+6) ls back [l 5,w,l 4] [] (update l 7 w) arity) ?_
    apply congrArg (Trace.request _ _)
    funext a
    exact resume _ (iter get cb) tail f a (update l 7 w)
  · rfl
theorem stop (is : List Import) (get cb : Nat) (l : Locals) (ge : l 5 ≥ l 6) :
    exec is get cb 8 l = .result 2 := by
  rw [branch _ _ _ 4,ite_eq_left ge,ite_eq_right (by decide : (1:Nat) ≠ 0)]
  rfl
theorem loop_run (runLoop : Nat → Locals → Trace) (model : Nat → Nat → Nat → Trace)
    (nil : ∀ j a, model 0 j a = .result 2)
    (cons : ∀ n j a, model (n+1) j a = .request itemFn [v,pack j] fun w =>
      if w &&& 255 = 77 then .request fn [a,w,pack j] (model n (j+1)) else .trap)
    (finish : ∀ l, l 5 ≥ l 6 → runLoop 8 l = .result 2)
    (again : ∀ f l, ¬l 5 ≥ l 6 → runLoop (f+23) l = .request itemFn [l 3,l 5] fun w =>
      if w &&& 255 = 77 then .request fn [l 4,w,l 5] fun a =>
        runLoop f (advance l w a) else .trap)
    (n j limit a : Nat) (l : Locals)
    (count : j+n = limit) (bound : limit < 2^32)
    (vec : l 3 = v) (acc : l 4 = a) (idx : l 5 = pack j) (size : l 6 = pack limit) :
    runLoop (n*23+8) l = model n j a := by
  induction n generalizing j a l with
  | zero =>
    have ge : l 5 ≥ l 6 := by rw [idx,size]; unfold pack; omega
    rw [finish l ge,nil]
  | succ n ih =>
    have lt : ¬l 5 ≥ l 6 := by rw [idx,size]; unfold pack; omega
    have inc : (l 5 + 2^32)%2^64 = pack (j+1) := by
      rw [idx]; unfold pack; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [show (n+1)*23+8 = n*23+8+23 by omega,again _ l lt,cons]
    have next (w b : Nat) : runLoop (n*23+8) (advance l w b) = model n (j+1) b := by
      apply ih (j+1) b (advance l w b) (by omega)
      · simp [advance,update,vec]
      · simp [advance,update]
      · simp only [advance,update,↓reduceIte,inc]
      · simp [advance,update,size]
    simp only [next,vec,idx,acc]
theorem start (is : List Import) (get cb f n : Nat) (l : Locals) :
    frames (module is) (f+5) [] (loop 4 5 6 (iter get cb) [(66,2)]) [pack n] l =
      exec is get cb f (update (update l 6 (pack n)) 5 (pack 0)) := rfl
theorem runs (hl : is[len]? = some lengthFn) (hg : is[get]? = some itemFn)
    (hc : is[cb]? = some fn) (arity : fn.2.2 = 3) (n : Nat) (bound : n < 2^32) (l : Locals) :
    ∃ k, frames (module is) (n*23+19) [] (setup len get cb) [] l =
      .request lengthFn [l 1] k ∧ k (pack n) = walk fn (l 1) n 0 (l 0) := by
  let t := update (update l 3 (l 1)) 4 (l 0)
  let rest := loop 4 5 6 (iter get cb) [(66,2)]
  have init : frames (module is) (n*23+19) [] (setup len get cb) [] l =
      frames (module is) (n*23+14) [] ((16,len)::rest) [l 1] t :=
    SingletonSeeds.setup _ (n*23+14) 1 0 3 4 ((16,len)::rest) l
  refine ⟨_,init.trans (call hl (n*23+13) [] rest [l 1] [] t rfl),?_⟩
  exact (start is get cb (n*23+8) n t).trans
    (loop_run (v := l 1) (fn := fn) (exec is get cb) (walk fn (l 1))
      (fun _ _ => rfl) (fun _ _ _ => rfl) (stop is get cb) (more hg hc arity)
      n 0 n _ _ (Nat.zero_add _) bound rfl rfl rfl rfl)
theorem ends (fn : Import) (v n j a : Nat) : RankFrames.Ends (walk fn v n j a) := by
  induction n generalizing j a with
  | zero => exact .result
  | succ n ih =>
    refine .request fun _ _ => ?_
    split
    · exact .request fun _ _ => ih _ _
    · exact .trap
end AddressFold
