import Proofs.Storage
import Proofs.Binding

namespace Soro.Fungible
open Proof

-- The SEP-41 fragment used by Swap. The caller supplies an observation of
-- each asset's balances; no storage key or interface name implies these laws.
abbrev Book := Cells → Address → Address → Int
abbrev Transfer := HostState → Address → Address → Address → Int → Reply Unit

def delta (token src dst : Address) (n : Int) (asset account : Address) : Int :=
  if asset = token then
    (if account = dst then n else 0) - (if account = src then n else 0)
  else 0

-- Deposit, pay and refund have the same net effect as a direct payment,
-- even if some of the addresses coincide.
theorem escrow_net (token seller escrow buyer asset account : Address) (start offer due : Int) :
    start + delta token seller escrow offer asset account +
      delta token escrow buyer due asset account +
      delta token escrow seller (offer - due) asset account =
    start + delta token seller buyer due asset account := by
  unfold delta
  grind

def args (src dst : Address) (n : Int) : List Val :=
  [.text "Address" src,.text "Address" dst,.number "i128" n]

-- Swap's interface passes ordinary addresses, not muxed StrKeys.
def Plain (a : Address) := Wire.asMuxed (.text "Address" a) = some (a,none)

def transferLaw (book : Book) (token src dst : Address) (n : Int)
    (d : Deployment) (route : Router) : Method Unit where
  pre s := Plain dst ∧ deployment s.toWorld = d ∧ s.route = route
  post s _ w := 0 ≤ n ∧ n ≤ book s.cells token src ∧
    ∃ before after, w.history = s.history ++ before ++
      [.auth token "transfer" src false (args src dst n)] ++ after
  frame s w := deployment w = d ∧
    ∀ asset account, book w.cells asset account =
      book s.cells asset account + delta token src dst n asset account

def Spec (book : Book) (call : Transfer) (token : Address) (d : Deployment) (route : Router) :=
  ∀ src dst n, (transferLaw book token src dst n d route).models
    (fun s => call s token src dst n)

def unitReceipt (v : Val) := if v == Val.unit then some () else none

def via (model : Contract) : Transfer := fun s token src dst n =>
  direct model s token "transfer" (args src dst n) unitReceipt

def routed : Transfer := fun s token src dst n =>
  (s.invoke token "transfer" (args src dst n)).convert unitReceipt

theorem routed_spec {net : Network} {d : Deployment} {token : Address} {model : Contract}
    {book : Book} (depth : Nat) (bound : d.bound net token model)
    (verified : Spec book (via model) token d (net.route depth)) :
    Spec book routed token d (net.route (depth+1)) := by
  intro src dst n s pre
  obtain ⟨plain,hd,hr⟩ := pre
  dsimp only
  cases ok : routed s token src dst n with
  | ok x w =>
    have run := route_ok (hd.symm ▸ bound) hr
      (method := "transfer") (args := args src dst n) (decode := unitReceipt) ok
    have h := verified src dst n {s with route := net.route depth} ⟨plain,hd,rfl⟩
    unfold via at h
    dsimp only at h
    rw [run] at h
    exact h
  | _ => trivial

def pair (x : Address) (a b : Transfer) : Transfer :=
  fun s token => if token = x then a s token else b s token

theorem pair_spec {book : Book} {a b : Transfer} {x y : Address} {d : Deployment} {r : Router}
    (diff : x ≠ y) (ha : Spec book a x d r) (hb : Spec book b y d r) :
    Spec book (pair x a b) x d r ∧ Spec book (pair x a b) y d r := by
  simpa [Spec,pair,Ne.symm diff] using And.intro ha hb

end Soro.Fungible
