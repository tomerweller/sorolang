import TransferDispatch
namespace EmptyTransfer
open WasmExecution WasmDecode
open TransferKind (tag number tag_run number_run)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
structure Entry where
  main : CheckedRemoval.Function
  fields : List (String × String)
  cases : List (String × List String)
  deriving DecidableEq
def reviewed : Entry :=
  ⟨("on_transfer",[("_from","AccountSnapshot"),("_to","AccountSnapshot"),("_amount","i128"),
    ("_kind","TransferKind"),("_token","Address")],[]),
   (EmptyHook.reviewed "").fields,(TransferKind.reviewed 0).cases⟩
def ops := tag 0 76 ++ (tag 1 76 ++ (number ++ (tag 3 75 ++ (tag 4 77 ++ [(66,2)]))))
def accepts (leaf : ExportSlice.Leaf) :=
  leaf.arity == 5 && leaf.code == (1,ops ++ [(11,0)])
theorem decoded {bs name md : Bytes} (ok : (ExportSlice.read name md bs).any accepts = true)
    (a b n v t : Nat) (ha : a &&& 255 = 76) (hb : b &&& 255 = 76) (hn : EmptyHook.tagged n)
    (hv : v &&& 255 = 75) (ht : t &&& 255 = 77) :
    ExportSlice.execute bs name md [a,b,n,v,t] = .result 2 := by
  cases h : ExportSlice.read name md bs with
  | none => simp [h] at ok
  | some leaf =>
    simp only [h,Option.any_some,accepts,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨arity,code⟩ := ok
    let l : Locals := fun i => [a,b,n,v,t][i]?.getD 0
    let u := update l 5 (l 2 &&& 255)
    simp only [ExportSlice.execute,h,arity,code]
    change run leaf.imports 47 ops [] l = _
    rw [ops,tag_run _ 40 0 76 _ l ha,tag_run _ 34 1 76 _ l hb,number_run _ 23 _ l hn,
      tag_run _ 17 3 75 _ u hv,tag_run _ 11 4 77 _ u ht]
    rfl
end EmptyTransfer
