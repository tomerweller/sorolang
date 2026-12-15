import BalanceRuntime
import TransferDispatch
namespace BalanceEntry
open WasmDecode WasmExecution
open WasmExpr (pack)
open TransferKind (tag tag_run)
open TransferBranches (address guardOps)
open CheckedView (const_run call vector push)
open RankFrames (load Ends)
open AssetCall (invokeFn)
open CountFrames (fromBytes)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def registry : Import := ([],[84],2)
def effect (create : Bool) : Import := if create then ([],[85],4) else ([],[86],3)
structure Image where
  body : Body
  slots : List Import
  r : Nat
  e : Nat
  ptr : Nat
def decode (create : Bool) (r e : Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let name := if create then "on_created" else "on_destroyed"
  let f ← d.lookup (← d.exports.lookup name.toUTF8.toList)
  let reg := d.imports.length+r
  let op := d.imports.length+e
  let aux ← d.lookup reg
  let update ← d.lookup op
  let ptr := RemovalImage.offset f.code 32
  let s ← RemovalImage.decode bs md
  let some triple := s.triple | none
  guard (d.imports == BalanceMath.imports && f.arity == 3 && aux.arity == 2 &&
    update.arity == (effect create).2.2 && RenounceImage.literal d.data ptr 15 "stored_identity" &&
    ptr+15 ≤ s.pair.ptr && ptr+15 ≤ triple.ptr)
  return ⟨f.code,(BalanceMath.slots.set reg registry).set op (effect create),reg,op,ptr⟩
def finish (create : Bool) (i : Image) : Ops :=
  [(33,6),(32,2),(32,6),(32,1)] ++ (if create then [(66,0)] else []) ++ [(16,i.e),(26,0),(66,2)]
def receive (create : Bool) (i : Image) := (16,10)::(16,20)::(guardOps 5 77 ++ finish create i)
def send (create : Bool) (i : Image) := (66,pack i.ptr)::(66,pack 15)::(16,3)::(16,9)::
  (LookupFrames.project 14 0 address 4 77 ++ receive create i)
def ops (create : Bool) (i : Image) := tag 0 76 ++ (EmptyHook.number ++
  (tag 2 77 ++ (32,2)::(32,1)::(16,i.r)::send create i))
def accepts (create : Bool) (i : Image) :=
  i.slots[i.r]? == some registry && i.slots[i.e]? == some (effect create) &&
  i.slots[3]? == some fromBytes && i.slots[9]? == some CheckedView.vector && i.slots[10]? == some push &&
  i.slots[14]? == some RenounceFrames.lookup && i.slots[20]? == some invokeFn &&
  i.body == (4,ops create i ++ [(11,0)])
def trace (i : Image) (r w a : Nat) := run i.slots 58 i.body.2.dropLast [] (CheckedRole.localArgs [r,w,a])
def args (create : Bool) (a y w : Nat) := if create then [a,y,w,0] else [a,y,w]
def requests (create : Bool) (ptr r w a : Nat) :=
  Trace.request registry [a,w] fun x => .request fromBytes [pack ptr,pack 15] fun name =>
    .request vector [] fun v => .request RenounceFrames.lookup [r,address] fun b =>
      if b &&& 255 = 77 then .request push [v,b] fun vs => .request invokeFn [x,name,vs] fun y =>
        if y &&& 255 = 77 then .request (effect create) (args create a y w) fun _ => .result 2
        else .trap
      else .trap
variable {create : Bool} {i : Image}
theorem finish_run (link : i.slots[i.e]? = some (effect create)) (l : Locals) (y : Nat) :
    run i.slots 9 (finish create i) [y] l =
      .request (effect create) (args create (l 2) y (l 1)) fun _ => .result 2 := by
  cases create
  · refine (call link 4 [(26,0),(66,2)] [l 1,y,l 2] (update l 6 y) rfl).trans ?_
    rfl
  · refine (call link 3 [(26,0),(66,2)] [0,l 1,y,l 2] (update l 6 y) rfl).trans ?_
    rfl
theorem sound (ok : accepts create i = true) (r w a : Nat) (hr : r &&& 255 = 76)
    (hw : EmptyHook.tagged w) (ha : a &&& 255 = 77) :
    trace i r w a = requests create i.ptr r w a := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨reg,op⟩,sym⟩,vec⟩,append⟩,field⟩,invoke⟩,body⟩ := ok
  let l := CheckedRole.localArgs [r,w,a]
  let u := update l 3 (l 1 &&& 255)
  simp only [trace,body,List.dropLast_concat]
  rw [ops,tag_run _ 51 0 76 _ l hr,EmptyHook.number_run _ l _ hw 40,
    tag_run _ 34 2 77 _ u ha,load _ 34,load _ 33,call reg 32 _ _ _ rfl,requests]
  apply congrArg (Trace.request _ _)
  funext x
  rw [send,const_run _ 31,const_run _ 30]
  refine (SetterFrames.keep sym 29 _ [pack 15,pack i.ptr] [x] u rfl).trans ?_
  apply congrArg (Trace.request _ _)
  funext name
  refine (SetterFrames.keep vec 28 _ [] [name,x] u rfl).trans ?_
  apply congrArg (Trace.request _ _)
  funext v
  rw [LookupFrames.project_run field _ _ _ _ 18]
  apply congrArg (Trace.request _ _)
  funext b
  split
  · rw [receive]
    refine (SetterFrames.keep append 17 _ [b,v] [name,x] _ rfl).trans ?_
    apply congrArg (Trace.request _ _)
    funext vs
    rw [call invoke 16 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext y
    rw [TransferBranches.guard_run _ 9]
    split
    · exact finish_run op _ _
    · rfl
  · rfl
theorem ends (ok : accepts create i = true) (r w a : Nat) (hr : r &&& 255 = 76)
    (hw : EmptyHook.tagged w) (ha : a &&& 255 = 77) : Ends (trace i r w a) := by
  rw [sound ok r w a hr hw ha]
  refine .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ => ?_
  split
  · refine .request fun _ _ => .request fun _ _ => ?_
    split
    · exact .request fun _ _ => .result
    · exact .trap
  · exact .trap
end BalanceEntry
