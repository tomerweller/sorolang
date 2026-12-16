import ReceiveRuntime
import TransferDispatch
namespace CountryHook
open WasmDecode WasmExecution
open TransferKind (fieldFn tag tag_run)
open WasmExpr (shortSymbol)
open CheckedView (const_run call)
open RankFrames (load)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
def receiveFn : Import := ([],[78],3)
def transferFn : Import := ([],[79],4)
structure Image where
  slots : List Import
  field : Nat
  target : Nat
  body : Body
def decode (transfer : Bool) (idx : Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let is := d.imports
  let name := if transfer then "on_transfer" else "on_created"
  let main ← d.lookup (← d.exports.lookup name.toUTF8.toList)
  let target := is.length+idx
  let aux ← d.lookup target
  let fn := if transfer then transferFn else receiveFn
  guard (main.arity == (if transfer then 5 else 3) && aux.arity == fn.2.2 &&
    is.all (fun f => !f.1.isEmpty))
  return ⟨is ++ List.replicate idx ([],[255],0) ++ [fn],is.idxOf fieldFn,target,main.code⟩
def project (i : Image) (arg j : Nat) : Ops :=
  [(32,arg),(66,shortSymbol "address"),(16,i.field)] ++ TransferBranches.guardOps j 77
def suffix (i : Image) (r : Bool) : Ops := [(66,r.toNat),(16,i.target),(26,0),(66,2)]
def created (i : Image) (r : Bool) := tag 0 76 ++ (EmptyHook.number ++
  (tag 2 77 ++ (32,2)::(project i 0 4 ++ suffix i r)))
def accepts (r : Bool) (i : Image) := i.slots[i.field]? == some fieldFn &&
  i.slots[i.target]? == some receiveFn && i.body == (2,created i r ++ [(11,0)])
def execute (i : Image) (x n a : Nat) :=
  run i.slots 39 i.body.2.dropLast [] (CheckedRole.localArgs [x,n,a])
def requests (r : Bool) (x a : Nat) := Trace.request fieldFn [x,shortSymbol "address"] fun b =>
  if b &&& 255 = 77 then .request receiveFn [a,b,r.toNat] fun _ => .result 2 else .trap
variable {i : Image} {r : Bool}
theorem project_run (h : i.slots[i.field]? = some fieldFn) (f arg j : Nat)
    (rest : Ops) (s : List Nat) (l : Locals) :
    run i.slots (f+10) (project i arg j ++ rest) s l =
      .request fieldFn [l arg,shortSymbol "address"] fun w =>
        if w &&& 255 = 77 then run i.slots f rest (w::s) (update l j w) else .trap := by
  simp only [project,List.cons_append,List.nil_append]
  rw [load _ (f+9),const_run _ (f+8)]
  refine (SetterFrames.keep h (f+7) _ [shortSymbol "address",l arg] s l rfl).trans ?_
  apply congrArg (Trace.request _ _)
  funext w
  let u := update l j w
  refine Eq.trans (b := if (if w &&& 255 = 77 then 0 else 1 : Nat) = 0 then
    run i.slots f rest (u j::s) u else .trap) ?_ ?_
  · rfl
  rw [show u j = w by simp [u,update]]
  by_cases ok : w &&& 255 = 77 <;> simp [ok,u]
theorem sound (ok : accepts r i = true) {x n a : Nat}
    (map : x &&& 255 = 76) (num : EmptyHook.tagged n) (addr : a &&& 255 = 77) :
    execute i x n a = requests r x a := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨field,target⟩,body⟩ := ok
  let l := CheckedRole.localArgs [x,n,a]
  let u := update l 3 (l 1 &&& 255)
  simp only [execute,body,List.dropLast_concat]
  rw [created,tag_run _ 32 0 76 _ l map,EmptyHook.number_run _ l _ num 21,
    tag_run _ 15 2 77 _ u addr,load _ 15,project_run field 5,requests]
  apply congrArg (Trace.request _ _)
  funext b
  split
  · rw [suffix,const_run _ 4,call target 3 _ _ _ rfl]
    rfl
  · rfl
end CountryHook
