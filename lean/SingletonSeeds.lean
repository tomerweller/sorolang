import RoleSeeds
namespace SingletonSeeds
open WasmDecode WasmExecution
open WasmExpr (pack shortSymbol)
open EmptySeeds (lengthFn itemFn)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def accountStep : Import := ([],[31],3)
def roleStep : Import := ([],[32],3)
def module (is : List Import) : Module := ⟨is,[],[],[]⟩
def addrGuard (tmp : Nat) : Ops :=
  [(34,tmp),(66,255),(131,0),(66,77),(82,0),(4,64),(0,0),(11,0)]
def symbolGuard : Ops := (34,7)::IndexedFrames.guardOps 8
def body (vec acc idx limit tmp get step : Nat) (guard : Ops) : Ops :=
  [(32,idx),(32,limit),(90,0),(13,1),(32,acc),(32,vec),(32,idx),(16,get)] ++ guard ++
    [(32,tmp),(32,idx),(16,step),(33,acc),(32,idx),(66,2^32),(124,0),(33,idx),(12,0)]
def loop (acc idx limit : Nat) (ops tail : Ops) :=
  [(33,limit),(66,pack 0),(33,idx),(2,64),(3,64)] ++ ops ++
    [(11,0),(11,0),(32,acc),(26,0)] ++ tail
def last (len get step : Nat) : Ops :=
  [(32,3),(33,10),(66,shortSymbol "executor"),(33,11),(32,10),(16,len)] ++
    loop 11 12 13 (body 10 11 12 13 14 get step (addrGuard 14)) [(66,2)]
def accounts (len get step skip : Nat) : Ops :=
  [(32,1),(33,5),(32,2),(33,6),(32,5),(16,len)] ++
    loop 6 7 8 (body 5 6 7 8 9 get step (addrGuard 9)) (last len get skip)
def roles (len get step : Nat) : Ops :=
  [(32,0),(33,3),(32,1),(33,4),(32,3),(16,len)] ++
    loop 4 5 6 (body 3 4 5 6 7 get step symbolGuard) [(32,0)]

variable {is : List Import} {len get step : Nat}
theorem call {j : Nat} {op : Import} (h : is[j]? = some op) (f : Nat) (labels : List Label)
    (tail : Ops) (args rest : List Nat) (l : Locals) (arity : op.2.2 = args.length) :
    frames (module is) (f+1) labels ((16,j)::tail) (args ++ rest) l =
      .request op args.reverse fun w => frames (module is) f labels tail (w::rest) l := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp h
  change control (module is) (frames (module is) f) labels ((16,j)::tail) (args ++ rest) l = _
  simp [WasmExecution.control,module,lt,transition,eq,arity]

def labels (ops tail : Ops) : List Label :=
  [⟨true,ops,[]⟩,⟨false,(3,64)::(ops ++ [(11,0)]),tail⟩]
def iter (get step : Nat) := body 5 6 7 8 9 get step (addrGuard 9)
def inner (get step : Nat) := body 3 4 5 6 7 get step symbolGuard

theorem setup (m : Module) (f a b v r : Nat) (tail : Ops) (l : Locals) :
    frames m (f+5) [] ((32,a)::(33,v)::(32,b)::(33,r)::(32,v)::tail) [] l =
      frames m f [] tail [update (update l v (l a)) r (update l v (l a) b) v]
        (update (update l v (l a)) r (update l v (l a) b)) := rfl
theorem setupLast (m : Module) (f : Nat) (tail : Ops) (l : Locals) :
    frames m (f+5) [] ((32,3)::(33,10)::(66,shortSymbol "executor")::(33,11)::(32,10)::tail) [] l =
      frames m f [] tail [l 3] (update (update l 10 (l 3)) 11 (shortSymbol "executor")) := rfl

theorem empty (h : is[len]? = some lengthFn) (get skip : Nat) (l : Locals) :
    ∃ k, frames (module is) 21 [] (last len get skip) [] l =
      .request lengthFn [l 3] k ∧ k (pack 0) = .result 2 := by
  let t := update (update l 10 (l 3)) 11 (shortSymbol "executor")
  let tail := loop 11 12 13 (body 10 11 12 13 14 get skip (addrGuard 14)) [(66,2)]
  have start : frames (module is) 21 [] (last len get skip) [] l =
      frames (module is) 16 [] ((16,len)::tail) [l 3] t :=
    setupLast _ 16 ((16,len)::tail) l
  refine ⟨_,start.trans (call h 15 [] tail [l 3] [] t rfl),?_⟩
  rfl

theorem firstAccount (m : Module) (f get step : Nat) (tail : Ops) (t : Locals) :
    frames m (f+12) [] (loop 6 7 8 (iter get step) tail) [pack 1] t =
    frames m f (labels (iter get step) ((32,6)::(26,0)::tail)) ((iter get step).drop 7)
      [pack 0,t 5,t 6] (update (update t 8 (pack 1)) 7 (pack 0)) := rfl
theorem firstRole (m : Module) (f get step : Nat) (t : Locals) :
    frames m (f+12) [] (loop 4 5 6 (inner get step) [(32,0)]) [pack 1] t =
    frames m f (labels (inner get step) [(32,4),(26,0),(32,0)]) ((inner get step).drop 7)
      [pack 0,t 3,t 4] (update (update t 6 (pack 1)) 5 (pack 0)) := rfl

def One (tr : Trace) (vec acc : Nat) (op : Import) (Guard : Nat → Prop)
    (after : Nat → Trace → Prop) : Prop :=
  ∃ k, tr = .request lengthFn [vec] k ∧
    ∃ next, k (pack 1) = .request itemFn [vec,pack 0] next ∧
      ∀ a, Guard a → ∃ done, next a = .request op [acc,a,pack 0] done ∧ ∀ v, after v (done v)

theorem loadTwo (m : Module) (f a b : Nat) (stack : List Label) (tail : Ops)
    (s : List Nat) (l : Locals) :
    frames m (f+2) stack ((32,a)::(32,b)::tail) s l = frames m f stack tail (l b::l a::s) l := rfl

theorem resume (m : Module) (f acc idx w : Nat) (ops tail : Ops) (l : Locals)
    (zero : update l acc w idx = pack 0) :
    frames m (f+6) (labels ops tail)
      [(33,acc),(32,idx),(66,2^32),(124,0),(33,idx),(12,0)] [w] l =
      frames m f (labels ops tail) ops []
        (update (update l acc w) idx (pack 1)) := by
  have inc : (update l acc w idx + 2^32)%2^64 = pack 1 := by rw [zero]; decide
  rw [← inc]
  rfl

theorem leave (m : Module) (f idx limit acc : Nat) (rest tail : Ops) (l : Locals)
    (ge : l idx ≥ l limit) :
    let ops := [(32,idx),(32,limit),(90,0),(13,1)] ++ rest
    frames m (f+6) (labels ops ((32,acc)::(26,0)::tail)) ops [] l =
      frames m f [] tail [] l := by
  intro ops
  refine Eq.trans (b := if (if l idx ≥ l limit then 1 else 0 : Nat) = 0 then
    frames m (f+2) (labels ops ((32,acc)::(26,0)::tail)) rest [] l
    else frames m (f+2) [] ((32,acc)::(26,0)::tail) [] l) ?_ ?_
  · rfl
  rw [ite_eq_left ge]
  rfl

theorem account_loop (hl : is[len]? = some lengthFn) (hg : is[get]? = some itemFn)
    (hs : is[step]? = some accountStep) (skip : Nat) (l : Locals) :
    One (frames (module is) 61 [] (accounts len get step skip) [] l) (l 1) (l 2) accountStep
      (fun a => a &&& 255 = 77) (fun _ tr => ∃ k, tr = .request lengthFn [l 3] k ∧ k (pack 0) = .result 2) := by
  let ops := iter get step
  let tail := last len get skip
  let stack := labels ops ((32,6)::(26,0)::tail)
  let t := update (update l 5 (l 1)) 6 (l 2)
  let u := update (update t 8 (pack 1)) 7 (pack 0)
  let rest : Ops := [(32,9),(32,7),(16,step),(33,6),(32,7),(66,2^32),(124,0),(33,7),(12,0)]
  have start : frames (module is) 61 [] (accounts len get step skip) [] l =
      frames (module is) 56 [] ((16,len)::loop 6 7 8 ops tail) [l 1] t :=
    setup _ 56 1 2 5 6 ((16,len)::loop 6 7 8 ops tail) l
  have first : frames (module is) 55 [] (loop 6 7 8 ops tail) [pack 1] t =
      frames (module is) 43 stack ((16,get)::(addrGuard 9 ++ rest)) [pack 0,l 1,l 2] u :=
    firstAccount _ 43 get step tail t
  rw [start]
  refine ⟨_,call hl 55 [] _ [l 1] [] t rfl,
    _,first.trans (call hg 42 stack (addrGuard 9 ++ rest) [pack 0,l 1] [l 2] u rfl),?_⟩
  intro a tag
  let v := update u 9 a
  have guard : frames (module is) 42 stack (addrGuard 9 ++ rest) [a,l 2] u =
      frames (module is) 36 stack rest [l 2] v := by
    refine Eq.trans (b := if (if a &&& 255 = 77 then 0 else 1 : Nat) = 0 then
      frames (module is) 36 stack rest [l 2] v else .trap) ?_ ?_
    · rfl
    rw [tag]; rfl
  rw [guard]
  have next : frames (module is) 36 stack rest [l 2] v =
      frames (module is) 34 stack ((16,step)::rest.drop 3) [pack 0,a,l 2] v :=
    loadTwo _ 34 9 7 stack ((16,step)::rest.drop 3) [l 2] v
  rw [next]
  refine ⟨_,call hs 33 stack (rest.drop 3) [pack 0,a,l 2] [] v rfl,?_⟩
  intro w
  let z := update (update v 6 w) 7 (pack 1)
  have stop : frames (module is) 33 stack (rest.drop 3) [w] v =
      frames (module is) 21 [] tail [] z :=
    (resume (module is) 27 6 7 w ops ((32,6)::(26,0)::tail) v rfl).trans
      (leave (module is) 21 7 8 6 (ops.drop 4) tail z (Nat.le_refl (pack 1)))
  rw [stop]
  exact empty hl get skip z

theorem role_loop (hl : is[len]? = some lengthFn) (hg : is[get]? = some itemFn)
    (hs : is[step]? = some roleStep) (l : Locals) :
    One (frames (module is) 48 [] (roles len get step) [] l) (l 0) (l 1) roleStep
      IndexedFrames.symbol (fun _ tr => tr = .result (l 0)) := by
  let ops := inner get step
  let stack := labels ops [(32,4),(26,0),(32,0)]
  let t := update (update l 3 (l 0)) 4 (l 1)
  let u := update (update t 6 (pack 1)) 5 (pack 0)
  let rest : Ops := [(32,7),(32,5),(16,step),(33,4),(32,5),(66,2^32),(124,0),(33,5),(12,0)]
  let tail := loop 4 5 6 ops [(32,0)]
  have start : frames (module is) 48 [] (roles len get step) [] l =
      frames (module is) 43 [] ((16,len)::tail) [l 0] t :=
    setup _ 43 0 1 3 4 ((16,len)::tail) l
  have first : frames (module is) 42 [] tail [pack 1] t =
      frames (module is) 30 stack ((16,get)::(symbolGuard ++ rest)) [pack 0,l 0,l 1] u :=
    firstRole _ 30 get step t
  rw [start]
  refine ⟨_,call hl 42 [] tail [l 0] [] t rfl,
    _,first.trans (call hg 29 stack (symbolGuard ++ rest) [pack 0,l 0] [l 1] u rfl),?_⟩
  intro a tag
  let v := update (update u 7 a) 8 (a &&& 255)
  have guard : frames (module is) 29 stack (symbolGuard ++ rest) [a,l 1] u =
      frames (module is) 18 stack rest [l 1] v := by
    refine Eq.trans (b := if ((if a &&& 255 = 14 then 0 else 1 : Nat) &&&
        (if a &&& 255 = 74 then 0 else 1 : Nat)) = 0 then
      frames (module is) 18 stack rest [l 1] v else .trap) ?_ ?_
    · rfl
    rcases tag with eq|eq <;> rw [eq] <;> rfl
  rw [guard]
  have next : frames (module is) 18 stack rest [l 1] v =
      frames (module is) 16 stack ((16,step)::rest.drop 3) [pack 0,a,l 1] v :=
    loadTwo _ 16 7 5 stack ((16,step)::rest.drop 3) [l 1] v
  rw [next]
  refine ⟨_,call hs 15 stack (rest.drop 3) [pack 0,a,l 1] [] v rfl,?_⟩
  intro w
  let z := update (update v 4 w) 5 (pack 1)
  have stop : frames (module is) 15 stack (rest.drop 3) [w] v =
      frames (module is) 3 [] [(32,0)] [] z :=
    (resume (module is) 9 4 5 w ops [(32,4),(26,0),(32,0)] v rfl).trans
      (leave (module is) 3 5 6 4 (ops.drop 4) [(32,0)] z (Nat.le_refl (pack 1)))
  rw [stop]
  rfl
end SingletonSeeds
