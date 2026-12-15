import RegistryFold
namespace RegistryFold
open WasmDecode WasmExecution
open SingletonSeeds (module labels call body loadTwo)
open EmptySeeds (lengthFn itemFn)
open WasmExpr (pack)
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
def guardOps : Ops := [(34,12),(66,255),(131,0),(66,76),(82,0),(4,64),(0,0),(11,0)]
def iter (p : Slots) := body 8 9 10 11 12 p.get p.cb guardOps
def back : Ops := [(33,9),(32,10),(66,2^32),(124,0),(33,10),(12,0)]
def calls (p : Slots) : Ops := (32,12)::(32,10)::(16,p.cb)::back
def stack (p : Slots) := labels (iter p) (tail p)
def exec (is : List Import) (p : Slots) (f : Nat) (l : Locals) :=
  frames (module is) f (stack p) (iter p) [] l
def advance (l : Locals) (w a : Nat) :=
  update (update (update l 12 w) 9 a) 10 ((l 10 + 2^32)%2^64)
def walk (r : Bool) (v : Nat) : Nat → Nat → Nat → Trace
  | 0,_,a => verdict r a
  | n+1,j,a => .request itemFn [v,pack j] fun w =>
    if w &&& 255 = 76 then .request step [a,w,pack j] (walk r v n (j+1)) else .trap
variable {is : List Import} {p : Slots}
theorem branch (is : List Import) (p : Slots) (f : Nat) (l : Locals) :
    exec is p (f+4) l =
    if (if l 10 ≥ l 11 then 1 else 0 : Nat) = 0 then
      frames (module is) f (stack p)
        ((32,9)::(32,8)::(32,10)::(16,p.get)::(guardOps ++ calls p)) [] l
    else frames (module is) f [] (tail p) [] l := rfl
theorem test (m : Module) (f w a : Nat) (ls : List Label) (rest : Ops) (l : Locals) :
    frames m (f+7) ls (guardOps ++ rest) [w,a] l =
    if w &&& 255 = 76 then frames m (f+1) ls rest [a] (update l 12 w) else .trap := by
  refine Eq.trans (b := if (if w &&& 255 = 76 then 0 else 1 : Nat) = 0 then
    frames m (f+1) ls rest [a] (update l 12 w) else .trap) ?_ ?_
  · rfl
  by_cases tag : w &&& 255 = 76 <;> simp [tag]
theorem resume (m : Module) (ops rest : Ops) (f a : Nat) (l : Locals) :
    frames m (f+6) (labels ops rest) back [a] l =
      frames m f (labels ops rest) ops [] (update (update l 9 a) 10 ((l 10 + 2^32)%2^64)) := rfl
theorem loads (m : Module) (f : Nat) (ls : List Label) (rest : Ops) (l : Locals) :
    frames m (f+3) ls ((32,9)::(32,8)::(32,10)::rest) [] l =
      frames m f ls rest [l 10,l 8,l 9] l := rfl
theorem more (h : Links is p) (f : Nat) (l : Locals) (lt : ¬l 10 ≥ l 11) :
    exec is p (f+23) l = .request itemFn [l 8,l 10] fun w =>
      if w &&& 255 = 76 then .request step [l 9,w,l 10] fun a =>
        exec is p f (advance l w a) else .trap := by
  rw [branch _ _ (f+19),ite_eq_right lt,ite_eq_left rfl,loads _ (f+16)]
  refine Eq.trans (call h.get (f+15) (stack p) (guardOps ++ calls p) [l 10,l 8] [l 9] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext w
  rw [test _ (f+8)]
  split
  · rw [calls,loadTwo _ (f+7)]
    refine Eq.trans (call h.cb (f+6) (stack p) back [l 10,w,l 9] [] (update l 12 w) rfl) ?_
    apply congrArg (Trace.request _ _)
    funext a
    exact resume _ (iter p) (tail p) f a (update l 12 w)
  · rfl
theorem done (h : Links is p) (r : Bool) (l : Locals) (mode : l 2 = r.toNat)
    (ge : l 10 ≥ l 11) : exec is p 44 l = verdict r (l 9) := by
  rw [branch _ _ 40,ite_eq_left ge,ite_eq_right (by decide : (1:Nat) ≠ 0)]
  exact finish h l r mode
theorem loop_run (r : Bool) (runLoop : Nat → Locals → Trace)
    (stop : ∀ l, l 2 = r.toNat → l 10 ≥ l 11 → runLoop 44 l = verdict r (l 9))
    (again : ∀ f l, ¬l 10 ≥ l 11 → runLoop (f+23) l = .request itemFn [l 8,l 10] fun w =>
      if w &&& 255 = 76 then .request step [l 9,w,l 10] fun a =>
        runLoop f (advance l w a) else .trap)
    (v : Nat) (model : Nat → Nat → Nat → Trace)
    (nil : ∀ j a, model 0 j a = verdict r a)
    (cons : ∀ n j a, model (n+1) j a = .request itemFn [v,pack j] fun w =>
      if w &&& 255 = 76 then .request step [a,w,pack j] (model n (j+1)) else .trap)
    (n j limit a : Nat) (l : Locals)
    (count : j+n = limit) (bound : limit < 2^32)
    (vec : l 8 = v) (acc : l 9 = a) (idx : l 10 = pack j) (size : l 11 = pack limit)
    (mode : l 2 = r.toNat) :
    runLoop (n*23+44) l = model n j a := by
  induction n generalizing j a l with
  | zero =>
    have ge : l 10 ≥ l 11 := by rw [idx,size]; unfold pack; omega
    rw [stop l mode ge,acc,nil]
  | succ n ih =>
    have lt : ¬l 10 ≥ l 11 := by rw [idx,size]; unfold pack; omega
    have inc : (l 10 + 2^32)%2^64 = pack (j+1) := by
      rw [idx]; unfold pack; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [show (n+1)*23+44 = n*23+44+23 by omega,again _ l lt,cons]
    have next (w b : Nat) : runLoop (n*23+44) (advance l w b) = model n (j+1) b := by
      apply ih (j+1) b (advance l w b) (by omega)
      · simp [advance,update,vec]
      · simp [advance,update]
      · simp only [advance,update,↓reduceIte,inc]
      · simp [advance,update,size]
      · simp [advance,update,mode]
    simp only [next,vec,idx,acc]
def loop (p : Slots) : Ops :=
  [(33,11),(66,pack 0),(33,10),(2,64),(3,64)] ++ iter p ++ [(11,0),(11,0)] ++ tail p
theorem start (is : List Import) (p : Slots) (f n : Nat) (l : Locals) :
    frames (module is) (f+5) [] (loop p) [pack n] l =
      exec is p f (update (update l 11 (pack n)) 10 (pack 0)) := rfl
end RegistryFold
