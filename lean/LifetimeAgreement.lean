import WasmBatch
import WasmHost
import CheckedSource
import examples.ttl.ttl

namespace LifetimeAgreement
open Soro Soro_Lifetimes WasmBatch WasmExecution
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

inductive Method where
  | setup | persistent | instanceTTL | temporary

def name : Method → String
  | .setup => "setup"
  | .persistent => "extend_persistent"
  | .instanceTTL => "extend_instance"
  | .temporary => "extend_temporary"

def entry : Method → SoroM Unit
  | .setup => entry_setup
  | .persistent => entry_extend_persistent
  | .instanceTTL => entry_extend_instance
  | .temporary => entry_extend_temporary

def reviewed : CheckedSource.Program :=
  ⟨[⟨"durable",1,"#MyKey",true⟩,⟨"shared",2,"#MyKey",true⟩,⟨"transient",0,"#MyKey",true⟩],
    [⟨"setup",false,[],false,[.write "durable" (.signedLit 0),.write "shared" (.signedLit 1),
      .write "transient" (.signedLit 2)]⟩,
     ⟨"extend_persistent",false,[],false,[.renewCell "durable" (.lit 1000) (.lit 5000)]⟩,
     ⟨"extend_instance",false,[],false,[.renew (.lit 2000) (.lit 10000)]⟩,
     ⟨"extend_temporary",false,[],false,[.renewCell "transient" (.lit 3000) (.lit 7000)]⟩],[]⟩

def store (d : Nat) (key : String) (x : Int) : SoroM Unit := do
  storageWrite ⟨d,key,[]⟩ (some (.number "i32" x))
  match d with
  | 1 => modify fun s => {s with s_durable := some x}
  | 2 => modify fun s => {s with s_shared := some x}
  | 0 => modify fun s => {s with s_transient := some x}
  | _ => throw .decode

def host : CheckedSource.Host SoroM where
  enter n args := modify fun s => {s with
    entry := n, scope := args.map (.number "u32" ·), pending := [],
    active := if s.ancestors.isEmpty then [] else s.active}
  guardArg _ := throw .decode
  read _ := throw .decode
  write c x := if c.signed then store c.durability c.key x else throw .decode
  renew := renewInstance
  renewCell c := renew ⟨c.durability,c.key,[]⟩
  emit _ _ := throw .decode
  reject _ := throw .decode
  checked := checked 32 false
  trap := throw .trap
  invalid := throw .decode

theorem agrees (hp : p = reviewed) (i : Method) :
    CheckedSource.invoke host p (name i) [] = (do entry i; pure none) := by
  subst p
  cases i <;> simp [CheckedSource.invoke,reviewed,CheckedSource.body,CheckedSource.eval,CheckedSource.expression,
    CheckedSource.findCell,host,name,entry,entry_setup,entry_extend_persistent,
    entry_extend_instance,entry_extend_temporary,f_setup,f_extend_persistent,
    f_extend_instance,f_extend_temporary,store,bind_assoc] <;> rfl

def key := WasmExpr.shortSymbol "MyKey"
def effects : Method → List Effect
  | .setup => [.write key 5 1,.write key 4294967301 2,.write key 8589934597 0]
  | .persistent => [.extend key 1 1000 5000]
  | .instanceTTL => [.lifetime 2000 10000]
  | .temporary => [.extend key 0 3000 7000]

def methods : List Method := [.setup,.persistent,.instanceTTL,.temporary]
def bytes (i : Method) := (name i).toUTF8.toList
def spec := WasmHost.contractMeta (methods.map fun i => ⟨bytes i,[],true,[],.done,.unit⟩) [] []
def image : WasmDecode.Module :=
  ⟨imports,[0,0,0,0],methods.zipIdx.map (fun (i,j) => (bytes i,5+j)),
    methods.map fun i => body (effects i)⟩

theorem resolves (i : Method) : ∃ j, Resolves image (bytes i) j (effects i) := by
  cases i
  · exact ⟨0,rfl,by decide +kernel,rfl,rfl⟩
  · exact ⟨1,rfl,by decide +kernel,rfl,rfl⟩
  · exact ⟨2,rfl,by decide +kernel,rfl,rfl⟩
  · exact ⟨3,rfl,by decide +kernel,rfl,rfl⟩

def act : Effect → SoroM Unit
  | .write k w d => do
    if k != key || w % 2^32 != 5 then throw .decode
    let n : Nat := w / 2^32
    store d "#MyKey" (if n < 2^31 then (n : Int) else (n : Int) - 2^32)
  | .extend k d t r => if k = key then renew ⟨d,"#MyKey",[]⟩ t r else throw .decode
  | .lifetime t r => renewInstance t r

def action (h : Runtime SoroM Unit) (m : WasmDecode.Module) (i : Method) : SoroM Nat := do
  host.enter (name i) []
  play h (invoke m (bytes i) []) ()

def encoded (p : CheckedSource.Program) (i : Method) : SoroM Nat := do
  let .none ← CheckedSource.invoke host p (name i) [] | throw .decode
  pure 2

theorem logical (i : Method) :
    (do host.enter (name i) []; (effects i).forM act; pure 2 : SoroM Nat) =
      (do entry i; pure 2) := by
  cases i <;> simp [effects,act,store,host,entry,name,entry_setup,
    entry_extend_persistent,entry_extend_instance,entry_extend_temporary,
    f_setup,f_extend_persistent,f_extend_instance,f_extend_temporary,bind_assoc] <;> rfl

theorem composed (hp : p = reviewed) (i : Method)
    (c : ∀ x ∈ effects i, Laws h empty vec act x) : action h image i = encoded p i := by
  obtain ⟨j,r⟩ := resolves i
  rw [action,agreement r c,encoded,agrees hp]
  simp only [bind_assoc,pure_bind]
  exact logical i
end LifetimeAgreement
