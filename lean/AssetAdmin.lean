import AssetRuntime
import ControllerWrite
namespace AssetAdmin
open WasmDecode WasmExecution WasmStorage
open CheckedView (call const_run vector push)
open RemovalCallers (addr addr_run)
open AssetCall (asset asset_run invokeFn returned returned_run required)
open ControllerWrite (admin unwrap split_gate unwrap_run)
open RemovalImage (frame)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def reviewed (j : Nat) : AssetCall.Entry :=
  let v := ("value","admin","Option<Address>",0)
  let args := [("new_admin","Address")]
  {AssetCall.reviewed .mint j with
    main := ("set_admin",args ++ [("_operator","Address")],
      [("stmt","let","admin",1),("call","@get_admin","Option<Address>",0),
       ("stmt","check","AdminNotSet",1),("builtin","@is_some","bool",1),v,
       ("stmt","auth","",1),("builtin","@unwrap","Address",1),v,
       ("stmt","do","",1),("external","Asset.set_admin","void",2),
       ("require","SACNotSet","Address",1),("read","asset","Option<Address>",0),
       ("value","new_admin","Address",0)])
    params := args}
structure Image where
  shared : RemovalImage.Image
  main : Body
  getter : Nat
  invoke : Nat
def decode (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let s ← RemovalImage.decode bs md
  let main ← d.lookup (← d.exports.lookup "set_admin".toUTF8.toList)
  let j ← d.exports.lookup "get_admin".toUTF8.toList
  guard (main.arity == 2 && (← d.lookup j).arity == 0)
  return ⟨{s with slots := s.slots.set j admin},main.code,j,d.imports.idxOf invokeFn⟩
def label := WasmExpr.shortSymbol "set_admin"
def args (i : Image) : Ops :=
  [(66,label),(16,i.shared.p.newVec),(32,0),(16,i.shared.p.append),(16,i.invoke)] ++ returned 6
def tail (i : Image) := asset i.shared.p.base 4 (args i)
def ops (i : Image) := addr 0 ++ (addr 1 ++ (16,i.getter)::
  ([(34,2),(66,2),(82,0),(69,0),(4,64),(66,MemberFrames.errorWord 2001),
    (16,i.shared.p.abort),(0,0),(11,0)] ++ unwrap 2 i.shared.q.auth (tail i)))
def accepts (i : Image) :=
  let s := i.shared
  RemovalImage.linked s.slots s.p s.q && s.slots[i.getter]? == some admin &&
  s.slots[i.invoke]? == some invokeFn && i.main == (5,ops i ++ [(11,0)])
def send (a t : Nat) := Trace.request vector [] fun v =>
  .request push [v,a] fun xs => .request invokeFn [t,label,xs] fun r =>
    if r = 2 then .result 2 else .trap
def requests (a : Nat) := Trace.request admin [] fun w =>
  if w = 2 then TransferBranches.abort 2001 else
    .request CheckedAdmin.auth [w] fun _ => required 4 (send a)
variable {i : Image}
theorem args_run (h : RenounceFrames.Linked i.shared.slots i.shared.p.base)
    (link : i.shared.slots[i.invoke]? = some invokeFn) (t : Nat) (l : Locals) :
    run i.shared.slots 13 (args i) [t] l = send (l 0) t := by
  simp only [args,List.cons_append,List.nil_append,send]
  rw [const_run _ 12]
  refine Eq.trans (SetterFrames.keep h.base.1 11 _ [] [label,t] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext v
  rw [RankFrames.load _ 10]
  refine Eq.trans (SetterFrames.keep h.base.2.1 9 _ [l 0,v] [label,t] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext xs
  rw [call link 8 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  exact returned_run _ 0 6 w _
theorem sound (ok : accepts i = true) (a x : Nat) (ha : a &&& 255 = 77) (hx : x &&& 255 = 77) :
    frame i.shared i.main 57 [a,x] = requests a := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨links,get⟩,invoke⟩,main⟩ := ok
  obtain ⟨p,q⟩ := RemovalImage.links links
  let l := CheckedRole.localArgs [a,x]
  rw [RemovalImage.frame_run _ _ _ _ _ _ main,ops,addr_run _ 50 0 l _ ha,
    addr_run _ 44 1 l _ hx,call get 44 _ _ _ rfl,requests]
  apply congrArg (Trace.request _ _)
  funext w
  rw [split_gate _ 2 _ _ 38]
  split
  · rw [call p.base.abort 37 _ _ _ rfl]
    rfl
  rename_i ne
  rw [unwrap_run _ 2 _ 33 _ _ _ ne,call q.auth 32 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext _
  rw [SetterFrames.drop_run _ 31,tail]
  apply asset_run p.base 4 13
  intro k w
  exact args_run p.base invoke w _

open RemovalRuntime (Host Local layer host)
variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure Laws (s : AssetCall.Source m) (h : Host m) (o : AssetCall.Objects) (a : Nat) : Prop
    extends AssetCall.Target s h o where
  args : ∀ t, h.call push [o.empty,a] (.addr t) = pure (o.args,.addr t)
  invoke : ∀ t, h.call invokeFn [o.address t,label,o.args] (.addr t) =
    (do s.invoke t; pure (2,.ready))
theorem required_eq {s : AssetCall.Source m} {h : Host m} {o : AssetCall.Objects} {a : Nat}
    (c : Laws s h o a) (f : Local m)
    (stop : ∀ k t : Unit → m Nat, (s.missing >>= k) = (s.missing >>= t)) :
    play (layer h f) (required 4 (send a)) .ready = (do AssetCall.eval s; pure 2) := by
  apply AssetCall.target_eq c.toTarget f _ _ _ stop
  intro t
  simp only [send,play,host h f vector (by decide),host h f push (by decide),
    host h f invokeFn (by decide),c.empty,c.args,c.invoke,pure_bind,bind_assoc,↓reduceIte]
theorem ends (a : Nat) : RankFrames.Ends (requests a) := by
  refine .request fun _ _ => ?_
  split
  · exact .request fun _ _ => .trap
  refine .request fun _ _ => .request fun _ _ => .request fun _ _ => RequiredRead.ends _ _ _ ?_
  intro t
  refine .request fun _ _ => .request fun _ _ => .request fun _ _ => ?_
  split
  · exact .result
  · exact .trap
end AssetAdmin
