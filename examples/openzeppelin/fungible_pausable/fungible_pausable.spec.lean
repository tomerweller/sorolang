import examples.openzeppelin.fungible_pausable.fungible_pausable
import Interfaces.Fungible

open Soro Soro_PausableToken Soro.Proof
namespace OzFungible

-- `Ensures` specifies what holds on success. `preserves_supply` also covers failure.

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

-- Standalone ledger: missing balances and supply count as zero.
structure Ledger where
  balance : Address → Int
  supply : Int
  grants : R_AllowanceKey → Option R_AllowanceData
  admin : Option Address
  paused : Bool
  metadata : Option R_Metadata

def ledger (s : State) : Ledger :=
  ⟨fun a => (s.s_ₘtoken_balances a).getD 0, s.s_ₘtoken_supply.getD 0,
   s.s_ₘtoken_grants, s.s_admin, s.s_stopped.getD false, s.s_ₘtoken_metadata⟩

def Ledger.change (l : Ledger) (a : Address) (delta : Int) : Ledger :=
  {l with balance := fun x => if x = a then l.balance a + delta else l.balance x}

def Ledger.move (l : Ledger) (src dst : Address) (n : Int) :=
  (l.change src (-n)).change dst n

def Ledger.issue (l : Ledger) (dst : Address) (n : Int) : Ledger :=
  {l.change dst n with supply := l.supply + n}

def Ledger.burn (l : Ledger) (src : Address) (n : Int) : Ledger :=
  {l.change src (-n) with supply := l.supply - n}

def Ledger.approve (l : Ledger) (k : R_AllowanceKey) (n expiry : Int) : Ledger :=
  {l with grants := fun x => if x = k then some ⟨n,expiry⟩ else l.grants x}

macro "steps" : tactic => `(tactic|
  with_reducible repeat' first
  | apply bind_rule
  | apply pure_rule
  | apply get_rule
  | apply modify_rule
  | apply throw_rule
  | apply if_rule <;> intro)

private theorem add_rule {s : State} {a b : Int} {p : Int → State → Prop}
    (h : p (a+b) s) : Ensures s (f_ₘtoken_add a b) p := by
  unfold f_ₘtoken_add checked chooseM
  steps
  all_goals exact h

private theorem renew_rule {s : State} {loc : Location} {a b : Int} {p : Unit → State → Prop}
    (h : ∀ tr w ttl, p () {s with trace := tr, toWorld := w, liveUntil := ttl}) :
    Ensures s (renew loc a b) p := by
  unfold renew recordObs
  steps
  split <;> steps
  all_goals exact h _ _ _

private theorem write_rule {s : State} {loc : Location} {v : Option Val} {p : Unit → State → Prop}
    (h : ∀ tr w ttl ac, p () {s with trace := tr, toWorld := w, liveUntil := ttl, access := ac}) :
    Ensures s (storageWrite loc v) p := by
  unfold storageWrite recordObs
  steps
  exact h _ _ _ _

private theorem auth_rule {s : State} {who : Address} {isScoped : Bool} {args : List Val}
    {p : Unit → State → Prop}
    (h : ∀ tr w, p () {s with trace := tr, toWorld := w, auth := s.auth ++ [(who,args)]}) :
    Ensures s (authorize who isScoped args) p := by
  unfold authorize
  apply bind_rule
  apply get_rule
  dsimp only
  split
  · apply modify_rule
    exact h _ _
  · apply throw_rule

private theorem read_rule {s : State} {loc : Location} {read : State → Option α}
    {presence : Bool} {decode : Option (Val → Option α)} {p : Option α → State → Prop}
    (standalone : s.linked = false)
    (h : ∀ tr w, p (if loc.durability == 0 && expired s loc then none else read s)
      {s with trace := tr, toWorld := w}) :
    Ensures s (storageRead loc read presence decode) p := by
  unfold storageRead recordObs
  apply bind_rule
  apply get_rule
  dsimp only
  rw [standalone]
  steps
  all_goals specialize h (s.trace ++ [.read loc]) {s.toWorld with history := s.history ++ [.read loc]}
  all_goals rw [Bool.and_comm] at h; split at h <;> first | exact h | contradiction

private theorem default_rule {s : State} {a : Option α} {b : α} {p : α → State → Prop}
    (h : p (a.getD b) s) : Ensures s (readM a (pure b)) p := by
  cases a <;> apply pure_rule <;> exact h

private theorem require_rule {s : State} {a : Option α} {e : Failure} {p : α → State → Prop}
    (h : ∀ x, a = some x → p x s) : Ensures s (readM a (throw e)) p := by
  cases a with
  | none => apply throw_rule
  | some x => apply pure_rule; exact h x rfl

macro "token_steps" : tactic => `(tactic|
  with_reducible repeat' first
  | apply bind_rule
  | apply pure_rule
  | apply get_rule
  | apply modify_rule
  | apply throw_rule
  | (apply if_rule <;> intro)
  | (apply read_rule; assumption; intro tr w)
  | (apply renew_rule; intro tr w ttl)
  | (apply write_rule; intro tr w ttl ac)
  | (apply auth_rule; intro tr w)
  | apply default_rule
  | (apply require_rule; intro x hx)
  | apply add_rule)

-- Balance reads leave the ledger unchanged, even when they renew storage.
theorem balance_spec (s : State) (a : Address) (hs : s.linked = false) :
    Ensures s (entry_balance a) fun x t => x = (ledger s).balance a ∧ ledger t = ledger s := by
  unfold entry_balance f_balance chooseM
  token_steps
  all_goals simp [ledger]

private theorem balance_rule {s : State} {a : Address} {p : Int → State → Prop}
    (hs : s.linked = false)
    (h : ∀ tr w ttl, p ((s.s_ₘtoken_balances a).getD 0)
      {s with trace := tr, toWorld := w, liveUntil := ttl}) :
    Ensures s (f_balance a) p := by
  unfold f_balance chooseM
  token_steps
  all_goals exact h _ _ _

private theorem supply_rule {s : State} {p : Int → State → Prop}
    (hs : s.linked = false)
    (h : ∀ tr w ttl, p (s.s_ₘtoken_supply.getD 0)
      {s with trace := tr, toWorld := w, liveUntil := ttl}) :
    Ensures s f_total_supply p := by
  unfold f_total_supply chooseM
  token_steps
  all_goals exact h _ _ _

private theorem paused_rule {s : State} {p : Bool → State → Prop}
    (hs : s.linked = false)
    (h : ∀ tr w, p (s.s_stopped.getD false) {s with trace := tr, toWorld := w}) :
    Ensures s f_paused p := by
  unfold f_paused
  token_steps
  exact h _ _

-- An allowance reads as zero after its deadline or storage expiry.
def allowanceData (s : State) (k : R_AllowanceKey) : R_AllowanceData :=
  let data := (s.s_ₘtoken_grants k).getD ⟨0,0⟩
  if expired s ⟨0,"Allowance",[k.toVal]⟩ || data.f_live_until_ledger < s.sequence
  then ⟨0,0⟩ else data

private theorem allowance_rule {s : State} {k : R_AllowanceKey} {p : R_AllowanceData → State → Prop}
    (hs : s.linked = false)
    (h : ∀ tr w, p (allowanceData s k) {s with trace := tr, toWorld := w}) :
    Ensures s (f_ₘtoken_read k) p := by
  unfold f_ₘtoken_read chooseM
  token_steps
  all_goals
    rename_i tr w cond
    specialize h tr w
    cases e : expired s ⟨0,"Allowance",[k.toVal]⟩ <;>
      simp [allowanceData,e] at cond h ⊢ <;> try simp [cond] at h
  all_goals first | exact h | (split at h <;> first | exact h | omega)

private theorem grant_rule {s : State} {k : R_AllowanceKey} {n expiry : Int} {p : Unit → State → Prop}
    (h : 0 ≤ n → expiry ≤ s.maxLive → (n = 0 ∨ s.sequence ≤ expiry) →
      ∀ tr w ttl ac, p () {s with
        trace := tr, toWorld := w, liveUntil := ttl, access := ac
        s_ₘtoken_grants := fun x => if x == k then some ⟨n,expiry⟩ else s.s_ₘtoken_grants x}) :
    Ensures s (f_ₘtoken_grant k n expiry) p := by
  unfold f_ₘtoken_grant f_ₘtoken_renew chooseM checked
  token_steps
  all_goals simp_all
  all_goals first | exact h _ _ _ _ | (exfalso; omega)

macro "execute_token" : tactic => `(tactic| (
  token_steps
  all_goals repeat' (
    first
    | (with_reducible apply balance_rule; assumption; intro tr w ttl)
    | (with_reducible apply supply_rule; assumption; intro tr w ttl)
    | (with_reducible apply paused_rule; assumption; intro tr w)
    | (with_reducible apply allowance_rule; assumption; intro tr w)
    | (with_reducible apply grant_rule; intro hn he hv tr w ttl ac)
    token_steps)))

private theorem getD_ite (c : Prop) [Decidable c] (a b : Option Int) :
    (if c then a else b).getD 0 = if c then a.getD 0 else b.getD 0 := by split <;> rfl

-- `Observed` requires exactly one new authorization and one matching event.
def Observed (s t : State) (principal : Address) (args topics : List Val) (data : Val) : Prop :=
  t.auth = s.auth ++ [(principal,args)] ∧ t.events = s.events ++ [(topics,data)]

private abbrev addr := Val.text "Address"
private abbrev amount := Val.number "i128"
private abbrev topic := Val.text "Symbol"

-- Transfers require an unpaused token, sender authorization and sufficient funds.
-- Only the two balances change; self-transfers leave the ledger unchanged.
theorem transfer_spec (s : State) (src : Address) (dst : Muxed) (n : Int) (hs : s.linked = false) :
    Ensures s (entry_transfer src dst n) fun _ t =>
      (ledger s).paused = false ∧ 0 ≤ n ∧ n ≤ (ledger s).balance src ∧
      ledger t = (ledger s).move src dst.1 n ∧
      Observed s t src [addr src,Wire.muxed dst,amount n] [topic "transfer",addr src,addr dst.1]
        (if dst.2 = none then amount n else R_Payment.toVal ⟨n,dst.2.map Int.ofNat⟩) := by
  unfold entry_transfer f_transfer f_ₘtoken_debit f_ₘtoken_credit f_ₘtoken_plain
    f_ₘtoken_muxed modifyLog recordObs checked chooseM
  execute_token
  all_goals simp_all [Observed, ledger, Ledger.move, Ledger.change, Int.sub_eq_add_neg, getD_ite]

-- Mint and burn change one balance and total supply by the same amount.
theorem mint_spec (s : State) (dst : Address) (n : Int) (hs : s.linked = false) :
    Ensures s (entry_mint dst n) fun _ t =>
      (ledger s).paused = false ∧ 0 ≤ n ∧
      ledger t = (ledger s).issue dst n ∧
      ∃ admin, s.s_admin = some admin ∧
        Observed s t admin [addr dst,amount n] [topic "mint",addr dst] (R_Amount.toVal ⟨n⟩) := by
  unfold entry_mint f_mint f_ₘtoken_issue f_ₘtoken_increase_supply f_ₘtoken_issue_untracked
    f_ₘtoken_credit modifyLog recordObs
  execute_token
  simp_all [Observed, ledger, Ledger.issue, Ledger.change, getD_ite]

theorem burn_spec (s : State) (src : Address) (n : Int) (hs : s.linked = false) :
    Ensures s (entry_burn src n) fun _ t =>
      (ledger s).paused = false ∧ 0 ≤ n ∧ n ≤ (ledger s).balance src ∧
      n ≤ (ledger s).supply ∧ ledger t = (ledger s).burn src n ∧
      Observed s t src [addr src,amount n] [topic "burn",addr src] (R_Amount.toVal ⟨n⟩) := by
  unfold entry_burn f_burn f_ₘtoken_burn_untracked f_ₘtoken_debit f_ₘtoken_decrease
    modifyLog recordObs checked
  execute_token
  simp_all [Observed, ledger, Ledger.burn, Ledger.change, Int.sub_eq_add_neg, getD_ite]

theorem approve_spec (s : State) (owner spender : Address) (n expiry : Int) :
    Ensures s (entry_approve owner spender n expiry) fun _ t =>
      0 ≤ n ∧ expiry ≤ s.maxLive ∧ (n = 0 ∨ s.sequence ≤ expiry) ∧
      ledger t = (ledger s).approve ⟨owner,spender⟩ n expiry ∧
      Observed s t owner [addr owner,addr spender,amount n,.number "u32" expiry]
        [topic "approve",addr owner,addr spender] (R_AllowanceData.toVal ⟨n,expiry⟩) := by
  unfold entry_approve f_approve modifyLog recordObs
  execute_token
  simp_all [Observed, ledger, Ledger.approve]

theorem allowance_spec (s : State) (owner spender : Address) (hs : s.linked = false) :
    Ensures s (entry_allowance owner spender) fun x t =>
      x = (allowanceData s ⟨owner,spender⟩).f_amount ∧ ledger t = ledger s := by
  unfold entry_allowance f_allowance
  execute_token
  exact ⟨rfl,rfl⟩

-- Delegated transfers and burns consume only the spender's grant and preserve its deadline.
def spend (s : State) (k : R_AllowanceKey) (n : Int) : Ledger :=
  let g := allowanceData s k
  if n > 0 then (ledger s).approve k (g.f_amount - n) g.f_live_until_ledger else ledger s

theorem transfer_from_spec (s : State) (spender src dst : Address) (n : Int) (hs : s.linked = false) :
    Ensures s (entry_transfer_from spender src dst n) fun _ t =>
      (ledger s).paused = false ∧ 0 ≤ n ∧ n ≤ (ledger s).balance src ∧
      n ≤ (allowanceData s ⟨src,spender⟩).f_amount ∧
      ledger t = (spend s ⟨src,spender⟩ n).move src dst n ∧
      Observed s t spender [addr spender,addr src,addr dst,amount n]
        [topic "transfer",addr src,addr dst] (amount n) := by
  unfold entry_transfer_from f_transfer_from f_ₘtoken_spend f_ₘtoken_spend_authorized
    f_ₘtoken_credit f_ₘtoken_debit f_ₘtoken_plain modifyLog recordObs checked chooseM
  execute_token
  all_goals simp_all [Observed, spend, ledger, Ledger.move, Ledger.change, Ledger.approve,
    Int.sub_eq_add_neg, getD_ite, allowanceData, expired]
  all_goals simp [show ¬0 < n by omega]

theorem burn_from_spec (s : State) (spender src : Address) (n : Int) (hs : s.linked = false) :
    Ensures s (entry_burn_from spender src n) fun _ t =>
      (ledger s).paused = false ∧ 0 ≤ n ∧ n ≤ (ledger s).balance src ∧
      n ≤ (ledger s).supply ∧ n ≤ (allowanceData s ⟨src,spender⟩).f_amount ∧
      ledger t = (spend s ⟨src,spender⟩ n).burn src n ∧
      Observed s t spender [addr spender,addr src,amount n]
        [topic "burn",addr src] (R_Amount.toVal ⟨n⟩) := by
  unfold entry_burn_from f_burn_from f_ₘtoken_burn_from_untracked f_ₘtoken_spend
    f_ₘtoken_spend_authorized f_ₘtoken_debit f_ₘtoken_decrease modifyLog recordObs
    checked chooseM
  execute_token
  all_goals simp_all [Observed, spend, ledger, Ledger.burn, Ledger.change, Ledger.approve,
    Int.sub_eq_add_neg, getD_ite, allowanceData, expired]
  all_goals simp [show ¬0 < n by omega]

-- Only the admin can toggle the pause flag. Other ledger fields stay unchanged.
theorem pause_spec (s : State) (caller : Address) (hs : s.linked = false) :
    Ensures s (entry_pause caller) fun _ t =>
      s.s_admin = some caller ∧ (ledger s).paused = false ∧
      ledger t = {ledger s with paused := true} ∧
      Observed s t caller [addr caller] [topic "paused"] (Val.dict []) := by
  unfold entry_pause f_pause f_authorize modifyLog recordObs
  execute_token
  simp_all [Observed,ledger]

theorem unpause_spec (s : State) (caller : Address) (hs : s.linked = false) :
    Ensures s (entry_unpause caller) fun _ t =>
      s.s_admin = some caller ∧ (ledger s).paused = true ∧
      ledger t = {ledger s with paused := false} ∧
      Observed s t caller [addr caller] [topic "unpaused"] (Val.dict []) := by
  unfold entry_unpause f_unpause f_authorize modifyLog recordObs
  execute_token
  simp_all [Observed,ledger]

-- Deployment sets the metadata and makes the owner both admin and initial holder.
theorem constructor_spec (s : State) (name symbol : Bytes) (owner : Address) (n : Int)
    (hs : s.linked = false) :
    Ensures s (entry___constructor name symbol owner n) fun _ t =>
      0 ≤ n ∧ ledger t = { (ledger s).issue owner n with
        admin := some owner, metadata := some ⟨18,name,symbol⟩ } := by
  unfold entry___constructor f___constructor f_ₘtoken___constructor f_ₘtoken_set_metadata
    f_ₘtoken_issue f_ₘtoken_increase_supply f_ₘtoken_issue_untracked f_ₘtoken_credit
    modifyLog recordObs
  execute_token
  simp_all [ledger, Ledger.issue, Ledger.change, getD_ite]

theorem supply_spec (s : State) (hs : s.linked = false) :
    Ensures s entry_total_supply fun x t => x = (ledger s).supply ∧ ledger t = ledger s := by
  unfold entry_total_supply
  execute_token
  exact ⟨rfl,rfl⟩

theorem paused_spec (s : State) (hs : s.linked = false) :
    Ensures s entry_paused fun x t => x = (ledger s).paused ∧ ledger t = ledger s := by
  unfold entry_paused
  execute_token
  exact ⟨rfl,rfl⟩

theorem metadata_spec (s : State) (hs : s.linked = false) :
    (Ensures s entry_decimals fun x t => ledger t = ledger s ∧
      ∃ m, s.s_ₘtoken_metadata = some m ∧ x = m.f_decimals) ∧
    (Ensures s entry_name fun x t => ledger t = ledger s ∧
      ∃ m, s.s_ₘtoken_metadata = some m ∧ x = m.f_name) ∧
    (Ensures s entry_symbol fun x t => ledger t = ledger s ∧
      ∃ m, s.s_ₘtoken_metadata = some m ∧ x = m.f_symbol) := by
  unfold entry_decimals f_decimals entry_name f_name entry_symbol f_symbol
  refine ⟨?_,?_,?_⟩
  all_goals execute_token
  all_goals simp_all [ledger]

-- Supply invariant: balances are nonnegative and sum to supply, counting each holder once.
def Backed (b : Address → Int) (supply : Int) : Prop :=
  (∀ a, 0 ≤ b a) ∧ ∃ holders : List Address, holders.Nodup ∧
    (∀ a, a ∉ holders → b a = 0) ∧ (holders.map b).sum = supply

def Sound (s : State) := Backed (ledger s).balance (ledger s).supply

theorem empty_sound : Sound {} := by
  exact ⟨fun _ => Int.le_refl 0, [], by simp [ledger]⟩

theorem Sound.bounds {s : State} (h : Sound s) (a : Address) :
    0 ≤ (ledger s).balance a ∧ (ledger s).balance a ≤ (ledger s).supply := by
  obtain ⟨pos,xs,_,cover,total⟩ := h
  refine ⟨pos a,?_⟩
  rw [← total]
  have bound : ∀ ys : List Address, 0 ≤ (ys.map (ledger s).balance).sum ∧
      (a ∈ ys → (ledger s).balance a ≤ (ys.map (ledger s).balance).sum) := by
    intro ys
    induction ys with
    | nil => simp
    | cons x ys ih =>
      rw [List.map_cons,List.sum_cons]
      refine ⟨Int.add_nonneg (pos x) ih.1,?_⟩
      intro mem
      have := pos x
      rcases List.mem_cons.mp mem with eq | tail
      · rw [eq]; exact Int.le_add_of_nonneg_right ih.1
      · have := ih.2 tail
        omega
  by_cases mem : a ∈ xs
  · exact (bound xs).2 mem
  · rw [cover a mem]; exact (bound xs).1

private theorem sum_change (b : Address → Int) (a : Address) (d : Int)
    (xs : List Address) (unique : xs.Nodup) (mem : a ∈ xs) :
    (xs.map (fun x => if x = a then b a + d else b x)).sum = (xs.map b).sum + d := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp unique
    by_cases eq : x = a
    · subst x
      have same : xs.map (fun y => if y = a then b a + d else b y) = xs.map b := by
        apply List.map_congr_left
        intro y hy
        simp [show y ≠ a from fun h => absent (h ▸ hy)]
      simp [same, Int.add_right_comm]
    · have ha := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      simp [eq, ih rest ha, Int.add_assoc]

theorem Backed.adjust {b : Address → Int} {supply : Int} (h : Backed b supply)
    (a : Address) (d : Int) (funded : 0 ≤ b a + d) :
    Backed (fun x => if x = a then b a + d else b x) (supply + d) := by
  obtain ⟨pos,xs,unique,cover,total⟩ := h
  have extended : ∃ ys : List Address, ys.Nodup ∧ a ∈ ys ∧
      (∀ x, x ∉ ys → b x = 0) ∧ (ys.map b).sum = supply := by
    by_cases mem : a ∈ xs
    · exact ⟨xs,unique,mem,cover,total⟩
    · refine ⟨a :: xs, List.nodup_cons.mpr ⟨mem,unique⟩, by simp, ?_, ?_⟩
      · exact fun x hx => cover x (fun hmem => hx (List.mem_cons_of_mem _ hmem))
      · simp [cover a mem,total]
  obtain ⟨ys,nd,ha,zero,sum⟩ := extended
  refine ⟨fun x => ?_,ys,nd,fun x hx => ?_,?_⟩
  · dsimp only
    split <;> first | exact funded | exact pos x
  · simp [show x ≠ a from fun e => hx (e.symm ▸ ha),zero x hx]
  · rw [sum_change b a d ys nd ha,sum]

private theorem backed_move (l : Ledger) (src dst : Address) (n : Int)
    (h : Backed l.balance l.supply) (hn : 0 ≤ n) (funds : n ≤ l.balance src) :
    Backed (l.move src dst n).balance l.supply := by
  have debit := h.adjust src (-n) (by omega)
  have credit := debit.adjust dst n (Int.add_nonneg (debit.1 dst) hn)
  rw [show l.supply + -n + n = l.supply by omega] at credit
  exact credit

theorem self_transfer (l : Ledger) (src : Address) (n : Int) : l.move src src n = l := by
  cases l
  simp [Ledger.move, Ledger.change]
  funext a
  by_cases eq : a = src <;> simp [eq,Int.add_assoc] <;> omega

private theorem backed_spend (s : State) (k : R_AllowanceKey) (n : Int) (h : Sound s) :
    Backed (spend s k n).balance (spend s k n).supply := by
  unfold spend
  dsimp only
  split <;> exact h

inductive Mutation where
  | transfer (src : Address) (dst : Muxed) (n : Int)
  | transferFrom (spender src dst : Address) (n : Int)
  | burn (src : Address) (n : Int)
  | burnFrom (spender src : Address) (n : Int)
  | mint (dst : Address) (n : Int)
  | approve (owner spender : Address) (n expiry : Int)
  | pause (caller : Address)
  | unpause (caller : Address)

def Mutation.action : Mutation → SoroM Unit
  | .transfer a b n => entry_transfer a b n
  | .transferFrom p a b n => entry_transfer_from p a b n
  | .burn a n => entry_burn a n
  | .burnFrom p a n => entry_burn_from p a n
  | .mint a n => entry_mint a n
  | .approve a p n e => entry_approve a p n e
  | .pause a => entry_pause a
  | .unpause a => entry_unpause a

theorem deployment_sound (name symbol : Bytes) (owner : Address) (n : Int) :
    Ensures {} (entry___constructor name symbol owner n) fun _ t => Sound t := by
  intro x t run
  obtain ⟨hn,post⟩ := constructor_spec {} name symbol owner n rfl x t run
  unfold Sound
  rw [post]
  exact Backed.adjust empty_sound owner n (Int.add_nonneg (empty_sound.1 owner) hn)

-- Every mutation preserves the invariant. Failed calls restore the original state.
theorem preserves_supply (s : State) (op : Mutation) (hs : s.linked = false) (sound : Sound s) :
    Sound (step op.action s).2 := by
  unfold step
  cases run : op.action.run s with
  | error => exact sound
  | ok z =>
    obtain ⟨x,t⟩ := z
    change Sound t
    unfold Sound
    cases op with
    | transfer a b n =>
      obtain ⟨_,hn,funds,post,_⟩ := transfer_spec s a b n hs x t run
      rw [post]
      exact backed_move _ a b.1 n sound hn funds
    | transferFrom p a b n =>
      obtain ⟨_,hn,funds,_,post,_⟩ := transfer_from_spec s p a b n hs x t run
      rw [post]
      apply backed_move _ a b n (backed_spend s ⟨a,p⟩ n sound) hn
      unfold spend
      dsimp only
      split <;> exact funds
    | burn a n =>
      obtain ⟨_,_,funds,_,post,_⟩ := burn_spec s a n hs x t run
      rw [post]
      exact Backed.adjust sound a (-n) (by omega)
    | burnFrom p a n =>
      obtain ⟨_,_,funds,_,_,post,_⟩ := burn_from_spec s p a n hs x t run
      rw [post]
      apply (backed_spend s ⟨a,p⟩ n sound).adjust a (-n)
      unfold spend
      dsimp only
      split <;> change 0 ≤ (ledger s).balance a + -n <;> omega
    | mint a n =>
      obtain ⟨_,hn,post,_⟩ := mint_spec s a n hs x t run
      rw [post]
      exact Backed.adjust sound a n (Int.add_nonneg (sound.1 a) hn)
    | approve a p n e =>
      obtain ⟨_,_,_,post,_⟩ := approve_spec s a p n e x t run
      rw [post]
      exact sound
    | pause a =>
      obtain ⟨_,_,post,_⟩ := pause_spec s a hs x t run
      rw [post]
      exact sound
    | unpause a =>
      obtain ⟨_,_,post,_⟩ := unpause_spec s a hs x t run
      rw [post]
      exact sound

-- Concrete examples: all mutations can succeed, and a failed debit restores the allowance.
private def examples : Bool := Id.run do
  let s : State := {allowed := ["admin","bob"], minPersistent := 100}
  let .ok (_,a) := (entry___constructor [65] [66] "admin" 100).run s | return false
  let .ok (_,b) := (entry_mint "alice" 20).run a | return false
  let .ok (_,c) := (entry_transfer "admin" ("alice",none) 10).run b | return false
  let .ok (_,d) := (entry_pause "admin").run c | return false
  if (step (entry_transfer "admin" ("bob",none) 0) d).1 != .error (.contract .err_EnforcedPause)
    then return false
  let .ok (_,e) := (entry_approve "admin" "bob" 95 5).run d | return false
  let .ok (_,f) := (entry_unpause "admin").run e | return false
  let (failure,g) := step (entry_transfer_from "bob" "admin" "alice" 91) f
  if failure != .error (.contract .err_InsufficientBalance) then return false
  let .ok (95,_) := (entry_allowance "admin" "bob").run g | return false
  let .ok (_,h) := (entry_transfer_from "bob" "admin" "admin" 3).run g | return false
  let .ok (_,i) := (entry_burn_from "bob" "admin" 7).run h | return false
  let .ok (_,j) := (entry_burn "admin" 1).run i | return false
  let .ok (85,_) := (entry_allowance "admin" "bob").run {j with sequence := 5} | return false
  let .ok (0,_) := (entry_allowance "admin" "bob").run {j with sequence := 6} | return false
  return (ledger j).supply == 112 && (ledger j).balance "admin" == 82 &&
    (ledger j).balance "alice" == 30

#guard examples
#print axioms deployment_sound
#print axioms preserves_supply

namespace Linked
open Soro.Fungible

-- Linked balances are specific to both the token contract and the holder.

def key (a : Address) : Location := ⟨1,"Balance",[.text "Address" a]⟩

def decodeBalance : Val → Option Int
  | .number "i128" n => if inRange 128 true n then some n else none
  | _ => none

def balances : View Address Int := ⟨key,by simp [key],decodeBalance,0⟩

def book : Book := balances.read

private theorem read_linked {s : State} {loc : Location} {read : State → Option α}
    {presence : Bool} {decode : Val → Option α} {p : Option α → State → Prop}
    (hs : s.linked = true) (persistent : (loc.durability == 0) = false)
    (h : ∀ tr, p ((s.cells s.self loc).bind decode)
      {s with trace := tr, history := s.history ++ [.read loc]}) :
    Ensures s (storageRead loc read presence (some decode)) p := by
  unfold storageRead recordObs
  apply bind_rule
  apply get_rule
  dsimp only
  simp only [hs,persistent,Bool.and_false,Bool.false_eq_true,↓reduceIte]
  steps
  all_goals try contradiction
  all_goals
    specialize h (s.trace ++ [.read loc])
    split
    · rename_i raw eq
      simp [eq] at h
      split
      · rename_i x hx
        rw [hx] at h
        apply pure_rule
        exact h
      · apply throw_rule
    · rename_i eq
      cases e : s.cells s.self loc <;> simp_all
      apply pure_rule
      exact h

private theorem renew_linked {s : State} {loc : Location} {a b : Int} {p : Unit → State → Prop}
    (h : ∀ tr ttl, p () {s with
        trace := tr, liveUntil := ttl, history := s.history ++ [.extend loc a b]}) :
    Ensures s (renew loc a b) p := by
  unfold renew recordObs
  steps
  split <;> steps
  all_goals exact h _ _

private theorem write_linked {s : State} {loc : Location} {v : Option Val} {p : Unit → State → Prop}
    (h : ∀ tr ttl ac, p () {s with
      trace := tr, liveUntil := ttl, access := ac, history := s.history ++ [.write loc v]
      cells := fun a k => if a == s.self && k == loc then v else s.cells a k}) :
    Ensures s (storageWrite loc v) p := by
  unfold storageWrite recordObs
  steps
  exact h _ _ _

private theorem auth_linked {s : State} {who : Address} {sc : Bool} {args : List Val}
    {p : Unit → State → Prop}
    (h : ∀ tr w, w.cells = s.cells → w.history = s.history ++ [.auth s.self s.entry who sc args] →
      w.installed = s.installed → w.assets = s.assets →
      p () {s with trace := tr, toWorld := w, auth := s.auth ++ [(who,args)]}) :
    Ensures s (authorize who sc args) p := by
  apply authorize_rule
  intro w hw
  obtain ⟨c,l,i,a⟩ := auth_effect hw
  exact h _ w c l i a

macro "linked_steps" : tactic => `(tactic|
  with_reducible repeat' first
  | apply bind_rule
  | apply pure_rule
  | apply get_rule
  | apply modify_rule
  | apply throw_rule
  | (apply if_rule <;> intro)
  | (apply read_linked; assumption; with_unfolding_all rfl; intro tr)
  | (apply renew_linked; intro tr ttl)
  | (apply write_linked; intro tr ttl ac)
  | (apply auth_linked; intro tr w cells history installed assets)
  | apply default_rule
  | apply add_rule)

private theorem balance_linked {s : State} {a : Address} {p : Int → State → Prop}
    (hs : s.linked = true)
    (h : ∀ tr ttl obs, p (book s.cells s.self a)
      {s with trace := tr, liveUntil := ttl, history := s.history ++ obs}) :
    Ensures s (f_balance a) p := by
  unfold f_balance chooseM
  linked_steps
  all_goals
    dsimp only
    try simp only [List.append_assoc]
    exact h _ _ _

private def put (c : Cells) (t a : Address) (n : Int) : Cells :=
  write c t (key a) (some (.number "i128" n))

private theorem book_put (c : Cells) (t a : Address) (n : Int) (ok : inRange 128 true n = true)
    (asset account : Address) :
    book (put c t a n) asset account =
      if asset = t ∧ account = a then n else book c asset account := by
  exact balances.read_write c t a (.number "i128" n) n
    (by simp [balances,decodeBalance,ok]) asset account

private theorem movement (c : Cells) (t src dst : Address) (n : Int)
    (debit : inRange 128 true (book c t src - n) = true)
    (credit : inRange 128 true (book (put c t src (book c t src - n)) t dst + n) = true) :
    let d := put c t src (book c t src - n)
    ∀ asset account, book (put d t dst (book d t dst + n)) asset account =
      book c asset account + delta t src dst n asset account := by
  intro d asset account
  rw [book_put _ _ _ _ credit, book_put _ _ _ _ debit, book_put _ _ _ _ debit]
  unfold delta
  grind

-- Linked transfers preserve unrelated balances, installed code hashes and asset overrides.
theorem transfer (s : State) (src dst : Address) (n : Int) (hs : s.linked = true) :
    Ensures s (entry_transfer src (dst,none) n) fun _ t =>
      t.installed = s.installed ∧ t.assets = s.assets ∧
      0 ≤ n ∧ n ≤ book s.cells s.self src ∧
      (∀ asset account, book t.cells asset account =
        book s.cells asset account + delta s.self src dst n asset account) ∧
      ∃ before after, t.history = s.history ++ before ++
        [.auth s.self "transfer" src false (args src dst n)] ++ after := by
  unfold entry_transfer f_transfer f_paused f_ₘtoken_debit f_ₘtoken_credit f_ₘtoken_add
    f_ₘtoken_plain f_ₘtoken_muxed modifyLog recordObs checked chooseM
  linked_steps
  all_goals repeat' (
    with_reducible apply balance_linked
    · assumption
    intro tr ttl obs
    linked_steps)
  all_goals
    simp_all only [Bool.not_eq_true, decide_eq_true_eq, Bool.not_eq_false',
      Bool.false_eq_true, Wire.muxed, Option.map_none, Option.isSome_none, Bool.not_false]
  all_goals
    refine ⟨by trivial,by trivial,by trivial,by trivial,movement s.cells s.self src dst n (by assumption)
      (by assumption),?_⟩
    refine ⟨[.read ⟨2,"#Paused",[]⟩],?_⟩
    simp only [args,List.append_assoc,List.cons_append,List.nil_append]
    exact ⟨_,rfl⟩

-- If linked and standalone balances agree initially, they agree after the same transfer.
theorem transfer_represents (s : State) (src dst : Address) (n : Int) (hs : s.linked = true)
    (same : balances.represents s.cells s.self (ledger s).balance) :
    Ensures s (entry_transfer src (dst,none) n) fun _ t =>
      balances.represents t.cells s.self ((ledger s).move src dst n).balance := by
  intro x t ok a
  obtain ⟨_,_,_,_,effect,_⟩ := transfer s src dst n hs x t ok
  unfold book at effect
  rw [effect,same]
  simp only [Ledger.move,Ledger.change,delta]
  grind

private theorem linked_call (s : State) (src dst : Address) (n : Int)
    (scope : s.scope = args src dst n) (plain : Plain dst) :
    linked_transfer s = if inRange 128 true n then
      runLinked s (entry_transfer src (dst,none) n) (fun _ => Val.unit) else .invocation := by
  unfold Plain at plain
  cases ok : inRange 128 true n <;> simp [linked_transfer,scope,args,plain,ok,Id.run] <;> rfl

private theorem linked_ok {s : State} {src dst : Address} {n : Int} {w : World}
    (scope : s.scope = args src dst n) (plain : Plain dst)
    (ok : linked_transfer s = .ok .unit w) :
    ∃ t, (entry_transfer src (dst,none) n).run s = .ok ((),t) ∧
      w.cells = t.cells ∧ w.history = t.history ∧ deployment w = deployment t.toWorld := by
  rw [linked_call s src dst n scope plain] at ok
  split at ok
  · unfold runLinked at ok
    split at ok <;> try contradiction
    rename_i x t run
    cases ok
    exact ⟨t,run,rfl,rfl,rfl⟩
  · contradiction

-- The generated token satisfies Swap's transfer requirements for ordinary addresses.
theorem conforms (token : Address) (d : Deployment) (r : Router) :
    Spec book (via contractModel) token d r := by
  intro src dst n s precond
  have plain : Plain dst := precond.1
  let child := Auth.enter s.toFrame token "transfer" (args src dst n)
  let pre : State := {toFrame := {child with creating := false}, route := s.route}
  have eq : contractModel s.route {child with creating := false} = linked_transfer pre := rfl
  unfold via direct
  dsimp only
  rw [eq]
  cases reply : linked_transfer pre with
  | ok value post =>
    by_cases hv : value = .unit
    · subst value
      obtain ⟨t,h,cells,hist,dep⟩ := linked_ok (src := src) (n := n) rfl plain reply
      obtain ⟨i,a,pos,funded,effect,auth⟩ := transfer pre src dst n rfl () t h
      rw [← cells] at effect
      rw [← hist] at auth
      have stable : deployment t.toWorld = deployment pre.toWorld := by
        unfold deployment
        rw [i,a]
      exact ⟨⟨pos,funded,auth⟩,dep.trans (stable.trans precond.2.1),effect⟩
    · simp [Reply.convert,unitReceipt,hv,Method.holds,transferLaw]
  | _ => trivial

#print axioms conforms
end Linked
end OzFungible

-- Connect the source claims to the stronger ledger theorems above.
namespace Soro_PausableToken.Native
open OzFungible

theorem prove_profile_mint : profile_mint := by
  intro s dst n hs x t run
  obtain ⟨_,pos,_,_,_,_,event⟩ := mint_spec s dst n hs x t run
  exact ⟨pos,event⟩

theorem prove_profile_transfer : profile_transfer := by
  intro s src dst n hs x t run
  obtain ⟨_,pos,_,_,_,event⟩ := transfer_spec s src dst n hs x t run
  exact ⟨pos,event⟩

theorem prove_profile_approve : profile_approve := by
  intro s owner spender n expiry _ x t run
  obtain ⟨pos,_,_,_,auth,event⟩ := approve_spec s owner spender n expiry x t run
  exact ⟨by simp [auth],pos,event⟩

theorem prove_profile_burn : profile_burn := by
  intro s src n hs x t run
  obtain ⟨_,pos,_,_,post,auth,event⟩ := burn_spec s src n hs x t run
  exact ⟨by simp [auth],pos,congrArg Ledger.supply post,event⟩

theorem prove_profile_transfer_from : profile_transfer_from := by
  intro s who src dst n hs x t run
  obtain ⟨_,pos,_,limit,post,auth,event⟩ := transfer_from_spec s who src dst n hs x t run
  refine ⟨by simp [auth],pos,?_,event,limit,?_⟩
  · change (ledger t).supply = (ledger s).supply
    rw [post]; unfold spend; split <;> rfl
  · have h := congrArg (fun l => l.grants ⟨src,who⟩) post
    by_cases pos : 0 < n <;>
      simpa [ledger,Ledger.move,Ledger.change,spend,Ledger.approve,allowanceData,pos] using h

theorem prove_profile_burn_from : profile_burn_from := by
  intro s who src n hs x t run
  obtain ⟨_,pos,_,_,limit,post,auth,event⟩ := burn_from_spec s who src n hs x t run
  refine ⟨by simp [auth],pos,?_,event,limit,?_⟩
  · change (ledger t).supply = (ledger s).supply - n
    rw [post]; unfold spend; split <;> rfl
  · have h := congrArg (fun l => l.grants ⟨src,who⟩) post
    by_cases pos : 0 < n <;>
      simpa [ledger,Ledger.burn,Ledger.change,spend,Ledger.approve,allowanceData,pos] using h

theorem prove_post_mint : post_mint := by
  intro s to n hs x t run
  obtain ⟨live,_,post,owner,admin,auth,_⟩ := mint_spec s to n hs x t run
  have bal := congrArg (fun l => l.balance to) post
  have supply := congrArg Ledger.supply post
  simp [ledger,Ledger.issue,Ledger.change] at live bal supply
  simp [live,auth,admin,bal,supply]

theorem prove_post_transfer : post_transfer := by
  intro s src dst n hs x t run
  obtain ⟨live,_,_,post,auth,_⟩ := transfer_spec s src dst n hs x t run
  have supply := congrArg Ledger.supply post
  simp [ledger,Ledger.move,Ledger.change] at live supply
  simp [auth,live,supply]

private theorem nonnegative (s : State) : invariant s ↔ 0 ≤ (ledger s).supply := by
  simp [invariant,ledger]

theorem prove_initial : initial := by
  intro name symbol owner n x t run
  obtain ⟨pos,le⟩ := (deployment_sound name symbol owner n x t run).bounds owner
  exact (nonnegative t).2 (Int.le_trans pos le)

theorem prove_keep_mint : keep_mint := by
  intro s to n hs h x t run
  obtain ⟨_,hn,post,_⟩ := mint_spec s to n hs x t run
  rw [nonnegative,post]
  exact Int.add_nonneg ((nonnegative s).1 h) hn

theorem prove_keep_burn : keep_burn := by
  intro s src n hs _ x t run
  obtain ⟨_,_,_,limit,post,_⟩ := burn_spec s src n hs x t run
  rw [nonnegative,post]
  exact Int.sub_nonneg_of_le limit

theorem prove_keep_burn_from : keep_burn_from := by
  intro s who src n hs _ x t run
  obtain ⟨_,_,_,limit,_,post,_⟩ := burn_from_spec s who src n hs x t run
  rw [nonnegative,post]
  unfold spend
  split <;> exact Int.sub_nonneg_of_le limit

private theorem unchanged {s t : State} (h : invariant s)
    (same : (ledger t).supply = (ledger s).supply) : invariant t := by
  rw [nonnegative,same]
  exact (nonnegative s).1 h

theorem prove_keep_transfer : keep_transfer := by
  intro s src dst n hs h x t run
  obtain ⟨_,_,_,post,_⟩ := transfer_spec s src dst n hs x t run
  exact unchanged h (by rw [post]; rfl)

theorem prove_keep_transfer_from : keep_transfer_from := by
  intro s who src dst n hs h x t run
  obtain ⟨_,_,_,_,post,_⟩ := transfer_from_spec s who src dst n hs x t run
  apply unchanged h
  rw [post]
  unfold spend
  split <;> rfl

theorem prove_keep_approve : keep_approve := by
  intro s owner spender n expiry _ h x t run
  obtain ⟨_,_,_,post,_⟩ := approve_spec s owner spender n expiry x t run
  exact unchanged h (by rw [post]; rfl)

theorem prove_keep_pause : keep_pause := by
  intro s who hs h x t run
  exact unchanged h (by rw [(pause_spec s who hs x t run).2.2.1])

theorem prove_keep_unpause : keep_unpause := by
  intro s who hs h x t run
  exact unchanged h (by rw [(unpause_spec s who hs x t run).2.2.1])

theorem prove_keep_balance : keep_balance := by
  intro s a hs h x t run
  exact unchanged h (congrArg Ledger.supply (balance_spec s a hs x t run).2)

theorem prove_keep_allowance : keep_allowance := by
  intro s a b hs h x t run
  exact unchanged h (congrArg Ledger.supply (allowance_spec s a b hs x t run).2)

theorem prove_keep_total_supply : keep_total_supply := by
  intro s hs h x t run
  exact unchanged h (congrArg Ledger.supply (supply_spec s hs x t run).2)

theorem prove_keep_paused : keep_paused := by
  intro s hs h x t run
  exact unchanged h (congrArg Ledger.supply (paused_spec s hs x t run).2)

theorem prove_keep_decimals : keep_decimals := by
  intro s hs h x t run
  exact unchanged h (congrArg Ledger.supply ((metadata_spec s hs).1 x t run).1)

theorem prove_keep_name : keep_name := by
  intro s hs h x t run
  exact unchanged h (congrArg Ledger.supply ((metadata_spec s hs).2.1 x t run).1)

theorem prove_keep_symbol : keep_symbol := by
  intro s hs h x t run
  exact unchanged h (congrArg Ledger.supply ((metadata_spec s hs).2.2 x t run).1)
end Soro_PausableToken.Native
