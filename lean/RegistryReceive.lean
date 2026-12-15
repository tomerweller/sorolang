import RegistryImage
import AssetCall
namespace RegistryReceive
open WasmExecution WasmDecode WasmStorage
open IndexedFrames (pair ttl)
open CountFrames (fromBytes)
open CheckedView (vector push call const_run)
open SetterFrames (drop_run keep)
open RankFrames (load Ends)
open WasmExpr (pack shortSymbol)
open AssetCall (invokeFn)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

structure Image where
  shared : RemovalImage.Image
  prefixOps : Ops
  bridge : Ops
  ptr : Nat
  ext : Nat
  invoke : Nat
def decode (idx : Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let s ← RemovalImage.decode bs md
  let f ← d.lookup (d.imports.length+idx)
  let ptr := RemovalImage.offset f.code 35
  guard (f.arity == 3 && f.code.1 == 13 &&
    RenounceImage.literal d.data ptr 24 "get_country_data_entries" &&
    ptr+24 ≤ s.pair.ptr && s.triple.all fun t => decide (ptr+24 ≤ t.ptr))
  return ⟨s,f.code.2.take 51,(f.code.2.drop 51).take 2,ptr,d.imports.idxOf ttl,d.imports.idxOf invokeFn⟩
def key := shortSymbol "Registry"
def read : RequiredRead.Read := ⟨3,4,5,1,77,396⟩
def make (i : Image) : Ops := [(66,key),(32,0),(16,i.shared.p.pair)]
def send (i : Image) : Ops :=
  [(32,5),(66,pack i.ptr),(66,pack 24),(16,i.shared.p.sym),(16,i.shared.p.newVec),
   (32,1),(16,i.shared.p.append),(16,i.invoke)] ++ TransferBranches.guardOps 6 75
def renew (i : Image) : Ops := make i ++
  [(66,1),(66,pack 501120),(66,pack 518400),(16,i.ext),(26,0)] ++ send i
def ops (i : Image) := make i ++ RequiredRead.ops i.shared.p.base read (renew i)
def accepts (i : Image) :=
  let s := i.shared
  RemovalImage.linked s.slots s.p s.q && s.slots[i.ext]? == some ttl &&
    s.slots[i.invoke]? == some invokeFn &&
    WasmKeyMemory.check s.pair.imports 2 s.pair.body == some s.pair.ptr &&
    i.prefixOps == ops i && i.bridge == [(34,7),(33,8)]
def sent (ptr addr to : Nat) := Trace.request fromBytes [pack ptr,pack 24] fun name =>
  .request vector [] fun v => .request push [v,to] fun args =>
    .request invokeFn [addr,name,args] fun w => if w &&& 255 = 75 then .result w else .trap
def requests (ptr token to : Nat) := Trace.request pair [key,token] fun k =>
  RequiredRead.requests read k fun addr => .request pair [key,token] fun u =>
    .request ttl [u,1,pack 501120,pack 518400] fun _ => sent ptr addr to
def execute (i : Image) (token to : Nat) (r : Bool) :=
  run i.shared.slots 43 i.prefixOps [] (CheckedRole.localArgs [token,to,r.toNat])
variable {i : Image}
theorem send_run (h : RenounceFrames.Linked i.shared.slots i.shared.p.base)
    (fn : i.shared.slots[i.invoke]? = some invokeFn) (l : Locals) :
    run i.shared.slots 16 (send i) [] l = sent i.ptr (l 5) (l 1) := by
  simp only [send,List.cons_append,List.nil_append]
  rw [load _ 15,const_run _ 14,const_run _ 13,sent]
  refine (keep h.sym 12 _ [pack 24,pack i.ptr] [l 5] l rfl).trans ?_
  apply congrArg (Trace.request _ _)
  funext name
  refine (keep h.base.1 11 _ [] [name,l 5] l rfl).trans ?_
  apply congrArg (Trace.request _ _)
  funext v
  rw [load _ 10]
  refine (keep h.base.2.1 9 _ [l 1,v] [name,l 5] l rfl).trans ?_
  apply congrArg (Trace.request _ _)
  funext args
  rw [call fn 8 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  exact TransferBranches.guard_run _ 1 6 75 w [] _
theorem sound (ok : accepts i = true) (a b : Nat) (r : Bool) :
    execute i a b r = requests i.ptr a b := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨links,ext⟩,fn⟩,_⟩,body⟩,_⟩ := ok
  have h := (RemovalImage.links links).1
  simp only [execute,body,ops,make,List.cons_append,List.nil_append]
  rw [const_run _ 42,load _ 41,call h.pair 40 _ _ _ rfl,requests]
  apply congrArg (Trace.request _ _)
  funext k
  rw [RequiredRead.runLinked h.base.base.2.2.1 h.base.base.2.2.2 h.base.abort _ _ _ _ 24]
  unfold RequiredRead.requests
  apply congrArg (Trace.request _ _)
  funext flag
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext addr
  split
  · simp only [renew,make,List.cons_append,List.nil_append]
    rw [const_run _ 23,load _ 22,call h.pair 21 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext u
    rw [const_run _ 20,const_run _ 19,const_run _ 18,call ext 17 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext _
    rw [drop_run _ 16,send_run h.base fn]
    rfl
  · rfl
theorem finishes (ok : accepts i = true) (a b : Nat) (r : Bool) : Ends (execute i a b r) := by
  rw [sound ok]
  refine .request fun _ _ => .request fun _ _ => ?_
  split
  · exact .request fun _ _ => .trap
  refine .request fun _ _ => ?_
  split
  · refine .request fun _ _ => .request fun _ _ => .request fun _ _ =>
      .request fun _ _ => .request fun _ _ => .request fun _ _ => ?_
    split
    · exact .result
    · exact .trap
  · exact .trap
end RegistryReceive
