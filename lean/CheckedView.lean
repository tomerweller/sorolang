import ExportSlice
import WasmIncrement

namespace CheckedView
open WasmExecution WasmDecode WasmStorage
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

inductive Expr where
  | optionalAddress (field : String)
  deriving DecidableEq

structure Entry where
  name : String
  view : Bool
  field : String
  storage : Nat
  key : String
  expr : Expr
  deriving DecidableEq

structure Source (m : Type → Type) (α : Type) where
  enter : String → m Unit
  read : Nat → String → m (Option α)
  invalid : m (Option α)

variable {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}

def eval (s : Source m α) (entry : Entry) : m (Option α) := do
  s.enter entry.name
  match entry.expr with
  | .optionalAddress field =>
    if field = entry.field then s.read entry.storage entry.key else s.invalid

def vector : Import := ([118],[95],0)
def push : Import := ([118],[54],2)

structure Links where
  newVec : Nat
  append : Nat
  has : Nat
  get : Nat

def Linked (is : List Import) (p : Links) :=
  is[p.newVec]? = some vector ∧ is[p.append]? = some push ∧
  is[p.has]? = some hasKey ∧ is[p.get]? = some fetch

def ops (p : Links) (key cls : Nat) : Ops :=
  [(16,p.newVec),(66,key),(16,p.append),(34,0),(66,cls),(16,p.has),(167,0),(4,126),
   (32,0),(66,cls),(16,p.get),(34,0),(66,255),(131,0),(66,77),(82,0),(4,64),
   (0,0),(11,0),(32,0),(5,0),(66,2),(11,0)]

def requests (key cls : Nat) : Trace :=
  .request vector [] fun v => .request push [v,key] fun k =>
    .request hasKey [k,cls] fun b =>
      if b % 2^32 = 0 then .result 2 else .request fetch [k,cls] fun a =>
        if a &&& 255 = 77 then .result a else .trap

theorem call {is : List Import} {i : Nat} (link : is[i]? = some (fn : Import)) (fuel : Nat)
    (tail : Ops) (args : List Nat) (l : Locals) (arity : fn.2.2 = args.length) :
    run is (fuel+1) ((16,i)::tail) args l =
      .request fn args.reverse fun w => run is fuel tail [w] l := by
  rw [run_succ,transition,link]
  simp [arity]

theorem const_run (is : List Import) (f x : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    run is (f+1) ((66,x)::tail) s l = run is f tail (x::s) l := rfl

theorem tee_run (is : List Import) (f x : Nat) (tail : Ops) (l : Locals) :
    run is (f+1) ((34,0)::tail) [x] l = run is f tail [x] (update l 0 x) := rfl

theorem branch (is : List Import) (f cls idx r : Nat) (l : Locals) :
    run is (f+4) [(167,0),(4,126),(32,0),(66,cls),(16,idx),(34,0),(66,255),(131,0),
      (66,77),(82,0),(4,64),(0,0),(11,0),(32,0),(5,0),(66,2),(11,0)] [r] l =
    if r % 2^32 = 0 then Trace.result 2 else
      run is f [(16,idx),(34,0),(66,255),(131,0),(66,77),(82,0),(4,64),
        (0,0),(11,0),(32,0)] [cls,l 0] l := rfl

theorem runs (links : Linked is p) (key cls : Nat) :
    run is 24 (ops p key cls) [] (fun _ => 0) = requests key cls := by
  obtain ⟨v,a,b,g⟩ := links
  unfold ops requests
  rw [call v 23 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext vec
  rw [const_run is 22,call a 21 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext k
  rw [tee_run is 20,const_run is 19,call b 18 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext r
  rw [branch is 14,call g 13 _ _ _ rfl]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext w
  refine Eq.trans (b := if (if w &&& 255 = 77 then 0 else 1 : Nat) = 0 then
    Trace.result w else .trap) ?_ ?_
  · rfl
  by_cases tag : w &&& 255 = 77 <;> simp [tag]

theorem finishes (key cls : Nat) : Terminates (fun _ _ _ => True) (requests key cls) := by
  unfold requests
  iterate 3 (apply Terminates.request; intro r _)
  split
  · exact .result
  · apply Terminates.request
    intro r _
    split
    · exact .result
    · exact .trap

-- Check import indices against the module itself. Function order and the
-- order of unrelated imports may differ across instantiations.
def matchesLeaf (p : Links) (key cls : Nat) (leaf : ExportSlice.Leaf) : Bool :=
  let is := leaf.imports
  is[p.newVec]? == some vector && is[p.append]? == some push &&
  is[p.has]? == some hasKey && is[p.get]? == some fetch &&
  leaf.arity == 0 && leaf.code == (1,ops p key cls ++ [(11,0)])

def resolve (leaf : ExportSlice.Leaf) : Links :=
  let is := leaf.imports
  ⟨is.idxOf vector,is.idxOf push,is.idxOf hasKey,is.idxOf fetch⟩

theorem decoded (bs name metadata : Bytes) (p : Links) (key cls : Nat)
    (ok : (ExportSlice.read name metadata bs).any (matchesLeaf p key cls) = true) :
    ExportSlice.execute bs name metadata [] = requests key cls := by
  cases h : ExportSlice.read name metadata bs with
  | none => simp [h] at ok
  | some leaf =>
    simp only [h,Option.any_some,matchesLeaf,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨v,a⟩,b⟩,g⟩,arity⟩,code⟩ := ok
    simp only [ExportSlice.execute,h,arity,code]
    exact runs (is := leaf.imports) (p := p) ⟨v,a,b,g⟩ key cls

-- The logical read happens at the presence test. A hit caches the address
-- for the fetch; an absent cell never issues a fetch.
structure Laws (s : Source m α) (h : Runtime m (Option α)) (addr : α → Nat)
    (cls : Nat) (symbol : String) where
  empty : Nat
  key : Nat
  tag : ∀ a, addr a &&& 255 = 77
  newVec : h.call vector [] none = pure (empty,none)
  append : h.call push [empty,WasmExpr.shortSymbol symbol] none = pure (key,none)
  has : h.call hasKey [key,cls] none = (do
    let hit ← s.read cls ("#" ++ symbol)
    pure (hit.isSome.toNat,hit))
  get : ∀ a, h.call fetch [key,cls] (some a) = pure (addr a,none)

def reviewed (name field symbol : String) (cls : Nat) : Entry :=
  ⟨name,true,field,cls,"#" ++ symbol,.optionalAddress field⟩

theorem composed (entry : Entry) (name field symbol : String) (cls : Nat)
    (table : entry = reviewed name field symbol cls)
    (bs metadata : Bytes) (p : Links)
    (ok : (ExportSlice.read name.toUTF8.toList metadata bs).any
      (matchesLeaf p (WasmExpr.shortSymbol symbol) cls) = true)
    (s : Source m α) (h : Runtime m (Option α)) (addr : α → Nat)
    (laws : Laws s h addr cls symbol) :
    (do s.enter name; play h (ExportSlice.execute bs name.toUTF8.toList metadata []) none) =
      (do let hit ← eval s entry; pure ((hit.map addr).getD 2)) := by
  rw [decoded _ _ _ _ _ _ ok,table]
  simp only [eval,reviewed,↓reduceIte,requests,play,laws.newVec,laws.append,laws.has,
    pure_bind,bind_assoc]
  congr 1
  funext u
  congr 1
  funext hit
  cases hit with
  | none => rfl
  | some a => simp [play,laws.get,laws.tag]
end CheckedView
