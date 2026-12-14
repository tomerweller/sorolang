import Proofs.Execution

namespace Soro.Fungible

-- The SEP-41 fragment used by Swap. The caller supplies an observation of
-- each asset's balances; no storage key or interface name implies these laws.
abbrev Cells := Address → Location → Option Val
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

structure Spec (book : Book) (call : Transfer) (token : Address) : Prop where
  success : ∀ (s : HostState) src dst n (w : World), Plain dst →
    call s token src dst n = .ok () w →
    0 ≤ n ∧ n ≤ book s.cells token src ∧
    (∀ asset account, book w.cells asset account =
      book s.cells asset account + delta token src dst n asset account) ∧
    ∃ before after, w.history = s.history ++ before ++
      [.auth token "transfer" src false (args src dst n)] ++ after

-- Bind transfer to a fixed implementation. As in Network.route, enter a
-- fresh child frame and discard the child's active grants on return.
def via (model : Contract) : Transfer := fun s token src dst n =>
  let child := Auth.enter s.toFrame token "transfer" (args src dst n)
  let reply := model s.route {child with creating := false}
  match reply.convert (fun v => if v == Val.unit then some () else none) with
  | .ok x w => .ok x {w with active := w.active.filter fun g =>
      g.2.1.length < child.ancestors.length + 1}
  | r => r

def pair (x : Address) (a b : Transfer) : Transfer :=
  fun s token => if token = x then a s token else b s token

theorem pair_spec {book : Book} {a b : Transfer} {x y : Address}
    (diff : x ≠ y) (ha : Spec book a x) (hb : Spec book b y) :
    Spec book (pair x a b) x ∧ Spec book (pair x a b) y := by
  constructor <;> constructor <;> intro s src dst n w plain run
  · exact ha.success s src dst n w plain (by simpa [pair] using run)
  · exact hb.success s src dst n w plain (by simpa [pair,Ne.symm diff] using run)

end Soro.Fungible
