import Proofs.Execution

namespace Soro.Proof

-- Only these fields control code selection. Other effects, including
-- credential consumption and TTL updates, need not be frozen.
structure Deployment where
  installed : Address → Option Bytes
  assets : Address → Option Asset

def deployment (w : World) : Deployment := ⟨w.installed,w.assets⟩

def Deployment.bound (d : Deployment) (net : Network) (target : Address) (model : Contract) :=
  d.assets target = none ∧
  (match d.installed target with
   | some hash => net.code hash
   | none => net.contracts target) = some model

theorem upgrade_bound (w : World) (net : Network) (a : Address) (hash : Bytes)
    (model : Contract) :
    (deployment (Network.install w a hash)).bound net a model ↔
      w.assets a = none ∧ net.code hash = some model := by
  simp [Deployment.bound,deployment,Network.install]

def finish (child : Frame) (w : World) :=
  {w with active := w.active.filter fun g => g.2.1.length < child.ancestors.length + 1}

def direct (model : Contract) (s : HostState) (a : Address) (method : String)
    (args : List Val) (decode : Val → Option α) : Reply α :=
  let child := Auth.enter s.toFrame a method args
  match model s.route {child with creating := false} with
  | .ok x w => (Reply.ok x (finish child w)).convert decode
  | .unreadable w => .unreadable (finish child w)
  | other => other.convert decode

-- Lift *successful* ordinary calls through the real router. Re-entry,
-- reserved methods and exhausted fuel can prevent success.
theorem route_ok {s : HostState} {net : Network} {depth : Nat} {target : Address}
    {model : Contract} {method : String} {args : List Val} {decode : Val → Option α}
    {x : α} {w : World}
    (bound : (deployment s.toWorld).bound net target model)
    (router : s.route = net.route (depth+1))
    (ok : (s.invoke target method args).convert decode = .ok x w) :
    direct model {s with route := net.route depth} target method args decode = .ok x w := by
  obtain ⟨asset,code⟩ := bound
  change s.assets target = none at asset
  unfold HostState.invoke at ok
  simp only [asset,Option.isSome_none,Bool.and_false,Bool.false_eq_true,↓reduceIte,router] at ok
  let child := Auth.enter s.toFrame target method args
  have ha : child.assets target = none := asset
  have hc : (match child.installed target with
    | some hash => net.code hash
    | none => net.contracts target) = some model := code
  rw [Network.route] at ok
  unfold child at ha hc
  simp only [ha,Id.run,bind,pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  unfold direct
  dsimp only
  cases hi : (Auth.enter s.toFrame target method args).installed target <;>
    simp only [hi] at hc <;>
    simp only [hi,hc] at ok <;>
    cases hr : model (net.route depth) {child with creating := false} <;>
    unfold child at hr <;> rw [hr] at ok <;> exact ok
end Soro.Proof
