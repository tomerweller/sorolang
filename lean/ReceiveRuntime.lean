import RegistryReceive
namespace RegistryReceive
open WasmExecution WasmDecode WasmStorage
open RemovalRuntime (Host Calls base keyCall layer privateCall host)
open CheckedRole (localArgs)
open IndexedFrames (pair ttl)
open WasmExpr (pack)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def resume (i : Image) (fold : RegistryFold.Image) (n a b w : Nat) (r : Bool) :=
  frames (SingletonSeeds.module fold.imports) (n*23+64) [] (i.bridge ++ fold.suffix.dropLast)
    [w] (localArgs [a,b,r.toNat])
def locals (a b w : Nat) (r : Bool) :=
  update (update (localArgs [a,b,r.toNat]) 7 w) 8 w
variable {i : Image}
theorem bridge (m : Module) (f w : Nat) (l : Locals) (rest : Ops) :
    frames m (f+2) [] ((34,7)::(33,8)::rest) [w] l =
      frames m f [] rest [] (update (update l 7 w) 8 w) := rfl
theorem bridge_eq (ok : accepts i = true) (fold : RegistryFold.Image) (n a b w : Nat) (r : Bool) :
    resume i fold n a b w r = RegistryFold.execute fold n (locals a b w r) := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  rw [resume,ok.2]
  exact bridge _ (n*23+62) w _ _
theorem valid (ok : accepts i = true) : CheckedRole.Valid i.shared.pair := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.1.1.2

variable {M : Type → Type} [Monad M] [LawfulMonad M] {D : Type}
structure Source (M : Type → Type) (D : Type) where
  stored : M (Option String)
  missing : M String
  extend : M Unit
  invoke : String → M D
structure Objects (D : Type) where
  k : Nat
  symbol : Nat
  empty : Nat
  args : Nat
  addr : String → Nat
  vec : D → Nat
def probe (s : Source M D) : M (Nat × RemovalRuntime.Cache) := do
  match ← s.stored with
  | none => pure (0,.ready)
  | some x => pure (1,.addr x)
def readSource (s : Source M D) : M D := do
  let x ← (match ← s.stored with | none => s.missing | some x => pure x)
  s.extend
  s.invoke x
structure Laws (s : Source M D) (h : Host M) (g : Calls M) (o : Objects D)
    (ptr a b : Nat) : Prop where
  bound : a < 2^64
  build : g.vector [key,a] = pure o.k
  has : h.call hasKey [o.k,1] .ready = probe s
  get : ∀ x, h.call fetch [o.k,1] (.addr x) = pure (o.addr x,.ready)
  tag : ∀ x, o.addr x &&& 255 = 77
  fail : h.call MemberFrames.fail [MemberFrames.errorWord 396] .ready =
    (do let _ ← s.missing; pure (2,.ready))
  extend : h.call ttl [o.k,1,pack 501120,pack 518400] .ready = (do s.extend; pure (2,.ready))
  symbol : h.call CountFrames.fromBytes [pack ptr,pack 24] .ready = pure (o.symbol,.ready)
  empty : h.call CheckedView.vector [] .ready = pure (o.empty,.ready)
  push : h.call CheckedView.push [o.empty,b] .ready = pure (o.args,.ready)
  invoke : ∀ x, h.call AssetCall.invokeFn [o.addr x,o.symbol,o.args] .ready =
    (do return (o.vec (← s.invoke x),.ready))
  vector : ∀ xs, o.vec xs &&& 255 = 75
variable {s : Source M D} {h : Host M} {g : Calls M} {o : Objects D} {a b : Nat}
theorem agreement (ok : accepts i = true) (c : Laws s h g o i.ptr a b)
    (stop : ∀ f t : String → M Nat, (s.missing >>= f) = (s.missing >>= t)) (r : Bool) :
    play (layer h (base i.shared h g)) (execute i a b r) .ready =
      (do return o.vec (← readSource s)) := by
  let f := base i.shared h g
  have build : f pair [key,a] = pure o.k := by
    have bounds : ∀ j, j < 2 → localArgs [key,a] j < 2^64 := by
      intro j hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · change key < 2^64
        decide
      · exact c.bound
    obtain ⟨_,exec,words,_⟩ := WasmKeyMemory.checked (valid ok) _ (fun _ => 0) bounds
    change keyCall h g i.shared.pair [key,a] = _
    simp only [keyCall,exec,List.length_cons,List.length_nil,true_and,↓reduceIte,words]
    exact c.build
  change play (layer h f) _ _ = _
  rw [sound ok,requests,privateCall _ _ pair rfl,build,pure_bind,RequiredRead.requests,
    play,host _ _ hasKey (by decide)]
  simp only [read,c.has,probe,readSource,bind_assoc]
  apply congrArg (Bind.bind _)
  funext v
  cases v with
  | none =>
    simp only [pure_bind,↓reduceIte,TransferBranches.abort,play,host h f MemberFrames.fail (by decide),
      c.fail,bind_assoc]
    exact stop _ _
  | some x =>
    simp only [pure_bind,show (1:Nat)%2^32 ≠ 0 by decide,↓reduceIte,play,host h f fetch (by decide),
      c.get,c.tag]
    have pairEq : (layer h f).call pair [key,a] .ready = pure (o.k,.ready) := by
      simp [layer,show pair.1 = [] from rfl,build]
    rw [pairEq,pure_bind]
    simp only [play,host h f ttl (by decide),c.extend,bind_assoc,pure_bind,sent,
      host h f CountFrames.fromBytes (by decide),c.symbol,host h f CheckedView.vector (by decide),
      c.empty,host h f CheckedView.push (by decide),c.push,host h f AssetCall.invokeFn (by decide),
      c.invoke,c.vector,↓reduceIte]
end RegistryReceive
