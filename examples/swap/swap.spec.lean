import examples.swap.swap
import Interfaces.Fungible
import examples.openzeppelin.fungible_pausable.«fungible_pausable.spec»

open Soro Soro_Swap Soro.Proof Soro.Fungible
namespace Swap

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

-- Public parameters in the order accepted by swap.soro.
structure Trade where
  a : Address
  b : Address
  x : Address
  y : Address
  offerA : Int
  minB : Int
  offerB : Int
  minA : Int

def Trade.action (q : Trade) :=
  entry_swap q.a q.b q.x q.y q.offerA q.minB q.offerB q.minA

def scope (sell buy : Address) (offer minimum : Int) : List Val :=
  [.text "Address" sell,.text "Address" buy,.number "i128" offer,.number "i128" minimum]

-- Exact net effects, including the refund of each unused offer. Quantifying
-- over every asset and account also covers unrelated balances and escrow.
def Fair (book : Book) (q : Trade) (s t : State) : Prop :=
  0 ≤ q.minA ∧ q.minA ≤ q.offerA ∧ 0 ≤ q.minB ∧ q.minB ≤ q.offerB ∧
  t.auth = s.auth ++ [(q.a,scope q.x q.y q.offerA q.minB),(q.b,scope q.y q.x q.offerB q.minA)] ∧
  ∀ asset account, book t.cells asset account = book s.cells asset account +
    delta q.x q.a q.b q.minA asset account + delta q.y q.b q.a q.minB asset account

private theorem run_eq (m : SoroM α) (s : State) : m.run s = outcome m s := by
  unfold SoroM.run outcome
  cases (ExceptT.run m).run s with | mk r t => cases r <;> rfl

theorem atomic (q : Trade) (s : State) (reason : Failure)
    (failed : q.action.run s = .error reason) : (step q.action s).2 = s :=
  failed_step_preserves _ _ _ failed

macro "swap_steps" : tactic => `(tactic|
  with_reducible repeat' first
  | apply bind_rule
  | apply pure_rule
  | apply get_rule
  | apply modify_rule
  | apply throw_rule
  | (apply if_rule <;> intro))

private theorem payment {s : State} {book : Book} {token src dst : Address} {n : Int}
    {observed : List Val} {next : Unit → SoroM α} {p : α → State → Prop}
    (spec : Spec book s.hooks.call_Token_transfer token) (plain : Plain dst)
    (h : ∀ w : World, ∀ pending, 0 ≤ n → n ≤ book s.cells token src →
      (∀ asset account, book w.cells asset account =
        book s.cells asset account + delta token src dst n asset account) →
      Ensures {s with
        toWorld := w, pending := pending
        trace := s.trace ++ [.host "call:Token.transfer" observed]} (next ()) p) :
    Ensures s (dispatch "call:Token.transfer" observed
      (fun u => u.hooks.call_Token_transfer u.toHostState token src dst n) >>=
      fun r => ordinary r >>= next) p := by
  let obs := Observation.host "call:Token.transfer" observed
  let frame := {s.toHostState with trace := s.trace ++ [obs], history := s.history ++ [obs]}
  cases reply : s.hooks.call_Token_transfer frame token src dst n with
  | ok u w =>
    cases u
    obtain ⟨pos,funded,effect,_⟩ := spec.success frame src dst n w plain reply
    unfold dispatch recordObs
    apply bind_rule
    apply bind_rule
    apply modify_rule
    apply bind_rule
    apply get_rule
    dsimp only
    unfold frame obs at reply
    rw [reply]
    simp only [ordinary]
    swap_steps
    all_goals exact h w _ pos funded effect
  | _ =>
    unfold dispatch recordObs
    apply bind_rule
    apply bind_rule
    apply modify_rule
    apply bind_rule
    apply get_rule
    dsimp only
    unfold frame obs at reply
    rw [reply]
    simp only [ordinary]
    swap_steps

private theorem checked_rule {s : State} {n : Int} {p : Int → State → Prop}
    (h : p n s) : Ensures s (checked 128 true n) p := by
  unfold checked
  swap_steps
  exact h

private theorem settle {s : State} {book : Book} {token seller buyer : Address}
    {offer due : Int} {p : Unit → State → Prop}
    (spec : Spec book s.hooks.call_Token_transfer token)
    (ps : Plain seller) (pb : Plain buyer) (pe : Plain s.self)
    (h : ∀ w : World, ∀ tr pending, 0 ≤ due → due ≤ offer →
      (∀ asset account, book w.cells asset account =
        book s.cells asset account + delta token seller buyer due asset account) →
      p () {s with toWorld := w, trace := tr, pending := pending}) :
    Ensures s (f_settle token seller buyer offer due) p := by
  unfold f_settle
  apply bind_rule
  apply get_rule
  dsimp only
  refine payment spec pe ?_
  intro w _ _ _ hw
  apply bind_rule
  apply get_rule
  dsimp only
  refine payment (book := book) (by exact spec) pb ?_
  intro v _ pos _ hv
  apply bind_rule
  apply get_rule
  apply bind_rule
  apply checked_rule
  dsimp only
  refine payment (book := book) (by exact spec) ps ?_
  intro u pending refund _ hu
  apply pure_rule
  refine h u _ pending pos (by omega) ?_
  intro asset account
  dsimp only at hu hv hw
  rw [hu,hv,hw]
  exact escrow_net _ _ _ _ _ _ _ _ _

private theorem consent {s : State} {who : Address} {params : List Val}
    {p : Unit → State → Prop}
    (h : ∀ (w : World) tr, w.cells = s.cells →
      p () {s with toWorld := w, trace := tr, auth := s.auth ++ [(who,params)]}) :
    Ensures s (authorize who true params) p := by
  unfold authorize
  apply bind_rule
  apply get_rule
  dsimp only
  split
  · rename_i w hw
    apply modify_rule
    exact h w _ (auth_effect hw).1
  · apply throw_rule

theorem fair_exchange (q : Trade) (s : State) (book : Book)
    (pa : Plain q.a) (pb : Plain q.b) (pe : Plain s.self)
    (x : Spec book s.hooks.call_Token_transfer q.x)
    (y : Spec book s.hooks.call_Token_transfer q.y) :
    Ensures s q.action fun _ t => Fair book q s t := by
  unfold Trade.action entry_swap f_swap
  swap_steps
  apply consent
  intro u _ cu
  swap_steps
  apply consent
  intro v _ cv
  swap_steps
  refine settle (book := book) (by exact x) pa pb pe ?_
  intro w _ _ posA boundA hw
  swap_steps
  refine settle (book := book) (by exact y) pb pa pe ?_
  intro z _ _ posB boundB hz
  apply pure_rule
  refine ⟨posA,boundA,posB,boundB,?_,?_⟩
  · simp [scope]
  intro asset account
  dsimp only at cu cv hw hz ⊢
  rw [hz,hw,cv,cu]

-- Both token addresses execute the generated pausable contract, with
-- separate storage namespaces in the same shared world.
def linked (s : State) : State :=
  {s with hooks := {call_Token_transfer := via Soro_PausableToken.contractModel}}

theorem openzeppelin (q : Trade) (s t : State)
    (pa : Plain q.a) (pb : Plain q.b) (pe : Plain s.self)
    (ok : q.action.run (linked s) = .ok ((),t)) :
    Fair OzFungible.Linked.book q s t := by
  rw [run_eq] at ok
  exact fair_exchange q (linked s) _ pa pb pe
    (OzFungible.Linked.conforms q.x) (OzFungible.Linked.conforms q.y) () t ok

#print axioms openzeppelin
#print axioms atomic

namespace Witness
open OzFungible.Linked

def trade : Trade := ⟨"alice","bob","X","Y",10,5,8,7⟩

def market : State := linked {
  self := "swap", allowed := ["alice","bob"]
  lifetimes := fun _ _ => some 100
  cells := fun t k =>
    if t == "X" && k == key "alice" then some (.number "i128" 10)
    else if t == "Y" && k == key "bob" then some (.number "i128" 8)
    else none }

def balances (s : State) :=
  (book s.cells "X" "alice", book s.cells "X" "bob",
   book s.cells "Y" "alice", book s.cells "Y" "bob")

def receipt (s : State) := ((step trade.action s).1.isOk, balances (step trade.action s).2)

#guard receipt market == (true,3,7,5,3)

-- A paused second leg fails after three successful X transfers.
def paused : State := {market with
  cells := fun t k =>
    if t == "Y" && k == ⟨2,"#Paused",[]⟩ then some (.boolean true)
    else market.cells t k}

#guard receipt paused == (false,10,0,0,8)

-- Y acknowledges all three calls without paying Alice. X is still real.
def dishonest : State :=
  {market with hooks := {
    call_Token_transfer := pair "X" market.hooks.call_Token_transfer
      (fun s _ _ _ _ => .ok () s.toWorld)}}

#guard receipt dishonest == (true,3,7,0,8)
end Witness
end Swap
