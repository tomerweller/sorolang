import RemovalCallers
namespace EmptyHook
open WasmDecode WasmExecution
structure Entry where
  name : String
  params : List String
  fields : List (String × String)
  deriving DecidableEq
def reviewed (name : String) : Entry :=
  ⟨name,["AccountSnapshot","i128","Address"],
    [("address","Address"),("balance","i128"),("frozen","i128")]⟩
def record : Ops := [(32,0),(66,255),(131,0),(66,76),(82,0),(4,64),(0,0),(11,0)]
def number : Ops := [(32,1),(66,255),(131,0),(34,3),(66,11),(82,0),(32,3),
   (66,69),(82,0),(113,0),(4,64),(0,0),(11,0)]
def ops := record ++ (number ++ (RemovalCallers.addr 2 ++ [(66,2)]))
def accepts (leaf : ExportSlice.Leaf) :=
  leaf.arity == 3 && leaf.code == (1,ops ++ [(11,0)])
def tagged (n : Nat) := n &&& 255 = 11 ∨ n &&& 255 = 69
theorem record_run (is : List Import) (l : Locals) (t : Ops) (tag : l 0 &&& 255 = 76) :
    run is 31 (record ++ t) [] l = run is 25 t [] l := by
  refine Eq.trans (b := if (if l 0 &&& 255 = 76 then 0 else 1 : Nat) = 0 then
    run is 25 t [] l else .trap) ?_ ?_
  · rfl
  rw [tag]; rfl
theorem number_run (is : List Import) (l : Locals) (t : Ops) (tag : tagged (l 1)) (f : Nat) :
    run is (f+12) (number ++ t) [] l = run is (f+1) t [] (update l 3 (l 1 &&& 255)) := by
  let u := update l 3 (l 1 &&& 255)
  refine Eq.trans (b := if ((if l 1 &&& 255 = 11 then 0 else 1 : Nat) &&&
    (if u 3 = 69 then 0 else 1 : Nat)) = 0 then run is (f+1) t [] u else .trap) ?_ ?_
  · rfl
  rw [show u 3 = l 1 &&& 255 by simp [u,update]]
  unfold u
  rcases tag with h|h <;> rw [h] <;> rfl
theorem decoded {bs name md : Bytes} (ok : (ExportSlice.read name md bs).any accepts = true)
    (x n a : Nat) (map : x &&& 255 = 76) (num : tagged n) (addr : a &&& 255 = 77) :
    ExportSlice.execute bs name md [x,n,a] = .result 2 := by
  cases h : ExportSlice.read name md bs with
  | none => simp [h] at ok
  | some leaf =>
    simp only [h,Option.any_some,accepts,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨arity,code⟩ := ok
    let l : Locals := fun i => [x,n,a][i]?.getD 0
    simp only [ExportSlice.execute,h,arity,code]
    change run leaf.imports 31 ops [] l = _
    rw [ops,record_run _ l _ map,number_run _ l _ num 13,
      RemovalCallers.addr_run _ 7 2 (update l 3 (l 1 &&& 255)) _ addr]
    rfl
end EmptyHook
