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
  t.self = s.self ∧ t.route = s.route ∧ t.hooks = s.hooks ∧
  deployment t.toWorld = deployment s.toWorld ∧
  0 ≤ q.minA ∧ q.minA ≤ q.offerA ∧ 0 ≤ q.minB ∧ q.minB ≤ q.offerB ∧
  t.auth = s.auth ++ [(q.a,scope q.x q.y q.offerA q.minB),(q.b,scope q.y q.x q.offerB q.minA)] ∧
  ∀ asset account, book t.cells asset account = book s.cells asset account +
    delta q.x q.a q.b q.minA asset account + delta q.y q.b q.a q.minB asset account

theorem atomic (q : Trade) (s : State) (reason : Failure)
    (failed : q.action.run s = .error reason) : (step q.action s).2 = s :=
  failed_step_preserves _ _ _ failed

private theorem checked_rule {s : State} {n : Int} {p : Int → State → Prop}
    (h : p n s) : Ensures s (checked 128 true n) p := by
  unfold checked
  soro_steps
  exact h

private theorem settle {s : State} {book : Book} {token seller buyer : Address}
    {offer due : Int} {p : Unit → State → Prop}
    {d : Deployment} (hd : deployment s.toWorld = d)
    (spec : Spec book s.hooks.call_Token_transfer token d s.route)
    (ps : Plain seller) (pb : Plain buyer) (pe : Plain s.self)
    (h : ∀ w : World, ∀ tr pending, deployment w = d → 0 ≤ due → due ≤ offer →
      (∀ asset account, book w.cells asset account =
        book s.cells asset account + delta token seller buyer due asset account) →
      p () {s with toWorld := w, trace := tr, pending := pending}) :
    Ensures s (f_settle token seller buyer offer due) p := by
  unfold f_settle
  apply bind_rule
  apply get_rule
  soro_call ordinary_rule using (spec seller s.self offer _ ⟨pe,hd,rfl⟩)
  rintro _ w _ _ ⟨dw,hw⟩
  apply bind_rule
  apply get_rule
  soro_call ordinary_rule using (spec s.self buyer due _ ⟨pb,dw,rfl⟩)
  rintro _ v _ ⟨pos,_⟩ ⟨dv,hv⟩
  apply bind_rule
  apply get_rule
  apply bind_rule
  apply checked_rule
  soro_call ordinary_rule using (spec s.self seller (offer-due) _ ⟨ps,dv,rfl⟩)
  rintro _ u pending ⟨refund,_⟩ ⟨du,hu⟩
  apply pure_rule
  refine h u _ pending du pos (by omega) ?_
  intro asset account
  dsimp only [observed] at hu hv hw
  rw [hu,hv,hw]
  exact escrow_net _ _ _ _ _ _ _ _ _

private theorem consent {s : State} {who : Address} {params : List Val}
    {p : Unit → State → Prop}
    (h : ∀ (w : World) tr, w.cells = s.cells → deployment w = deployment s.toWorld →
      p () {s with toWorld := w, trace := tr, auth := s.auth ++ [(who,params)]}) :
    Ensures s (authorize who true params) p := by
  apply authorize_rule
  intro w hw
  obtain ⟨c,_,i,a⟩ := auth_effect hw
  exact h w _ c (by unfold deployment; rw [i,a])

theorem fair_exchange (q : Trade) (s : State) (book : Book)
    (pa : Plain q.a) (pb : Plain q.b) (pe : Plain s.self)
    (x : Spec book s.hooks.call_Token_transfer q.x (deployment s.toWorld) s.route)
    (y : Spec book s.hooks.call_Token_transfer q.y (deployment s.toWorld) s.route) :
    Ensures s q.action fun _ t => Fair book q s t := by
  unfold Trade.action entry_swap f_swap
  soro_steps
  apply consent
  intro u _ cu du
  soro_steps
  apply consent
  intro v _ cv dv
  soro_steps
  refine settle (book := book) (dv.trans du) (by exact x) pa pb pe ?_
  intro w _ _ dw posA boundA hw
  soro_steps
  refine settle (book := book) dw (by exact y) pb pa pe ?_
  intro z _ _ dz posB boundB hz
  apply pure_rule
  refine ⟨rfl,rfl,rfl,dz,posA,boundA,posB,boundB,?_,?_⟩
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
    Fair OzFungible.Linked.book q (linked s) t := by
  exact fair_exchange q (linked s) _ pa pb pe
    (OzFungible.Linked.conforms q.x _ _) (OzFungible.Linked.conforms q.y _ _) () t ok

#print axioms openzeppelin
#print axioms atomic

-- The default generated token hooks invoke the real router. A code upload
-- only counts when the installed hash selects the verified implementation.
def deployed (net : Network) (depth : Nat) (s : State) : State :=
  {s with hooks := {}, route := net.route (depth+1)}

theorem network_exchange (q : Trade) (s t : State) (net : Network) (depth : Nat)
    (pa : Plain q.a) (pb : Plain q.b) (pe : Plain s.self)
    (x : (deployment s.toWorld).bound net q.x Soro_PausableToken.contractModel)
    (y : (deployment s.toWorld).bound net q.y Soro_PausableToken.contractModel)
    (ok : q.action.run (deployed net depth s) = .ok ((),t)) :
    Fair OzFungible.Linked.book q (deployed net depth s) t :=
  fair_exchange q (deployed net depth s) _ pa pb pe
    (routed_spec depth x (OzFungible.Linked.conforms q.x _ _))
    (routed_spec depth y (OzFungible.Linked.conforms q.y _ _)) () t ok

#print axioms network_exchange

-- A second trade can reuse the first trade's bindings without assuming
-- that either trade succeeds or that the ledger is unchanged.
def Ready (book : Book) (q : Trade) (s : State) :=
  Plain s.self ∧
  Spec book s.hooks.call_Token_transfer q.x (deployment s.toWorld) s.route ∧
  Spec book s.hooks.call_Token_transfer q.y (deployment s.toWorld) s.route

theorem preserves_ready (book : Book) (q : Trade) (pa : Plain q.a) (pb : Plain q.b) :
    Preserves (Ready book q) q.action := by
  rintro s ⟨pe,x,y⟩ u t ok
  obtain ⟨addr,route,hooks,dep,_⟩ := fair_exchange q s book pa pb pe x y u t ok
  unfold Ready
  rw [addr,route,hooks,dep]
  exact ⟨pe,x,y⟩

theorem repeat_ready (book : Book) (q : Trade) (pa : Plain q.a) (pb : Plain q.b)
    (s : State) (initial : Ready book q s) :
    Ready book q (step (q.action >>= fun _ => q.action) s).2 := by
  have once := preserves_ready book q pa pb
  have done := (once.bind (fun _ => once)).commit initial
  unfold step SoroM.run
  cases h : outcome (q.action >>= fun _ => q.action) s <;> rw [h] at done <;> exact done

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

def net : Network :=
  ((Network.register {} "X" Soro_PausableToken.contractModel).register
    "Y" Soro_PausableToken.contractModel).upload [1] Soro_PausableToken.contractModel

def upgraded (hash : Bytes) : State :=
  {market with toWorld := Network.install market.toWorld "Y" hash}

#guard receipt (deployed net 0 market) == (true,3,7,5,3)
#guard receipt (deployed net 0 (upgraded [1])) == (true,3,7,5,3)
#guard (step trade.action (deployed net 0 (upgraded [2]))).1 ==
  .error (.unmodeled "call:Token.transfer")

-- The registered contract no longer justifies the payment after this upgrade.
def compromised := net.upload [2] (fun _ s => .ok .unit s.toWorld)
#guard receipt (deployed compromised 0 (upgraded [2])) == (true,3,7,0,8)
end Witness
end Swap
