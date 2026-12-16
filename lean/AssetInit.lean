import SeedRuntime
import AssetCall
namespace AssetInit
open WasmExecution WasmDecode ManagerSeeds
open CheckedView (vector push call const_run)
open RemovalRuntime (Host Local layer host)
open RemovalCallers (addr addr_run)
open AssetCall (key)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
structure Entry where
  manager : ManagerSeeds.Entry
  cls : Nat
  key : String
  deriving DecidableEq
def reviewed (idx j k : Nat) : Entry :=
  let e := ManagerSeeds.reviewed idx j k
  let main : CheckedRemoval.Function :=
    ("__constructor",[("default_admin","Address"),("manager","Address"),("sac","Address")],
     [("stmt","do","",1),("call","@$roles___constructor","void",4),("value","default_admin","Address",0),
      ("builtin","@vec","Vec<Address>",1),("value","manager","Address",0),
      ("builtin","@vec","Vec<Symbol>",1),("value","'manager'","Symbol",0),
      ("builtin","@empty_vec","Vec<Address>",0),("stmt","write","asset",1),("value","sac","Address",0)])
  ⟨{e with init := {e.init with main := main}},2,"#Sac"⟩
def decode (idx j k : Nat) (bs md : Bytes) := ManagerSeeds.decode idx j k bs md none 3
def store (p : RemovalEffects.Links) : Ops :=
  [(16,p.newVec),(66,key),(16,p.append),(32,2),(66,2),(16,p.put),(26,0),(66,2)]
def ops (i : Image) :=
  let p := i.shared.shared.p
  addr 0 ++ (addr 1 ++ (addr 2 ++ coreOps p i.index (store p)))
def accepts (i : Image) := helpers i && i.main == (0,ops i ++ [(11,0)])
def write (x : Nat) := Trace.request vector [] fun v => .request push [v,key] fun k =>
  .request SetterFrames.write [k,x,2] fun _ => .result 2
def main (i : Image) (o : Words) (x : Nat) := straight i i.main [o.admin,o.manager,x] 39
variable {i : Image} {o : Words} {x : Nat}
theorem sound (ok : accepts i = true) (a : o.admin &&& 255 = 77)
    (b : o.manager &&& 255 = 77) (c : x &&& 255 = 77) :
    Inner i ∧ main i o x = caller o.admin o.manager (write x) := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  have h := helpers_sound ok.1
  refine ⟨h,?_⟩
  let l := CheckedRole.localArgs [o.admin,o.manager,x]
  simp [main,straight,ok.2]
  rw [ops,addr_run _ 32 0 l _ a,addr_run _ 26 1 l _ b,addr_run _ 20 2 l _ c,
    core_run h.links h.index]
  apply congrArg (fun t => caller o.admin o.manager t)
  rw [store,write,call h.links.base.base.1 10 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext v
  rw [const_run _ 9,call h.links.base.base.2.1 8 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext k
  rw [RankFrames.load _ 7,const_run _ 6,call h.links.put 5 _ _ _ rfl]
  rfl
variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure Save (h : Host m) (o : Words) (x k : Nat) (save : m Unit) : Prop where
  build : h.call push [o.empty,key] .ready = pure (k,.ready)
  put : h.call SetterFrames.write [k,x,2] .ready = (do save; pure (2,.ready))
def execute (i : Image) (h r : Host m) (grant : Local m) (o : Words) (x : Nat) :=
  play (layer h (doInit i h r grant)) (main i o x) .ready
theorem agreement {s : Source m} {h r : Host m} {addr : String → Nat} {grant : Local m}
    {k : Nat} {save : m Unit} (ok : accepts i = true) (c : Laws s h r o addr)
    (g : Grants s grant o addr) (stop : Stops s) (tag : x &&& 255 = 77) (w : Save h o x k save) :
    execute i h r grant o x = (do eval s; save; pure 2) := by
  obtain ⟨inner,entry⟩ := sound ok c.admin c.manager tag
  let f := doInit i h r grant
  have eq : (layer h f).call RoleSeeds.marker [o.admin,o.accounts,o.roles,o.empty] .ready =
      (do eval s; pure (2,.ready)) := by
    have e := init_eq inner c g stop
    simp [layer,f,show RoleSeeds.marker.1 = [] from rfl,e]
  change play (layer h f) (main i o x) .ready = _
  simp only [entry,caller,write,play,host h f vector (by decide),host h f push (by decide),
    host h f SetterFrames.write (by decide),c.base.blank,c.accountVec,c.roleVec,pure_bind,
    eq,bind_assoc,w.build,w.put]
theorem ends (ok : accepts i = true) (a : o.admin &&& 255 = 77)
    (b : o.manager &&& 255 = 77) (c : x &&& 255 = 77) :
    RankFrames.Ends (main i o x) ∧ InnerFinished i o := by
  obtain ⟨inner,entry⟩ := sound ok a b c
  rw [entry]
  refine ⟨?_,inner_ends inner o⟩
  exact .request fun _ _ => .request fun _ _ => .request fun _ _ =>
    .request fun _ _ => .request fun _ _ => .request fun _ _ =>
    .request fun _ _ => .request fun _ _ => .request fun _ _ => .result
end AssetInit
