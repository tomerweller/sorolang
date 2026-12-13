import examples.openzeppelin.fungible_pausable

open Soro Soro_PausableToken
namespace OzFungible

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

-- Business state of the standalone contract. Absence denotes zero, not an
-- extra account. TTL metadata and attempted observations are not balances.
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

-- Partial correctness: failure is handled separately by failed_step_preserves.
def Ensures (s : State) (m : SoroM α) (p : α → State → Prop) :=
  ∀ x t, m.run s = .ok (x,t) → p x t

private theorem bind_rule {s : State} {m : SoroM α} {f : α → SoroM β} {p : β → State → Prop}
    (h : Ensures s m (fun x t => Ensures t (f x) p)) : Ensures s (m >>= f) p := by
  intro x t run
  rw [SoroM.run_bind] at run
  cases e : m.run s with
  | error => simp [e] at run
  | ok z =>
    obtain ⟨y,u⟩ := z
    rw [e] at run
    exact h y u e x t run

private theorem modify_rule {s : State} {f : State → State} {p : Unit → State → Prop}
    (h : p () (f s)) : Ensures s (modify f) p := by
  simp [Ensures,SoroM.run_modify,h]

private theorem get_rule {s : State} {p : State → State → Prop}
    (h : p s s) : Ensures s get p := by simp [Ensures,SoroM.run_get,h]

private theorem pure_rule {s : State} {a : α} {p : α → State → Prop}
    (h : p a s) : Ensures s (pure a) p := by simp [Ensures,SoroM.run_pure,h]

private theorem throw_rule {s : State} {e : Failure} {p : α → State → Prop} :
    Ensures s (throw e) p := by simp [Ensures,SoroM.run_throw]

private theorem if_rule {s : State} {c : Prop} [Decidable c] {a b : SoroM α}
    {p : α → State → Prop} (yes : c → Ensures s a p) (no : ¬c → Ensures s b p) :
    Ensures s (if c then a else b) p := by split <;> solve_by_elim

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

-- Host operations can change bookkeeping without changing the token ledger.
-- Quantify over that bookkeeping rather than assuming renewal always succeeds.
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

theorem balance_spec (s : State) (a : Address) (hs : s.linked = false) :
    Ensures s (entry_balance a) fun x t => x = (ledger s).balance a ∧ ledger t = ledger s := by
  unfold entry_balance f_balance f_ₘtoken_renew_balance f_ₘtoken_noop chooseM
  token_steps
  all_goals simp [ledger]

private theorem balance_rule {s : State} {a : Address} {p : Int → State → Prop}
    (hs : s.linked = false)
    (h : ∀ tr w ttl, p ((s.s_ₘtoken_balances a).getD 0)
      {s with trace := tr, toWorld := w, liveUntil := ttl}) :
    Ensures s (f_balance a) p := by
  unfold f_balance f_ₘtoken_renew_balance f_ₘtoken_noop chooseM
  token_steps
  all_goals exact h _ _ _

private theorem supply_rule {s : State} {p : Int → State → Prop}
    (hs : s.linked = false)
    (h : ∀ tr w ttl, p (s.s_ₘtoken_supply.getD 0)
      {s with trace := tr, toWorld := w, liveUntil := ttl}) :
    Ensures s f_total_supply p := by
  unfold f_total_supply f_ₘtoken_renew_supply f_ₘtoken_noop chooseM
  token_steps
  all_goals exact h _ _ _

private theorem paused_rule {s : State} {p : Bool → State → Prop}
    (hs : s.linked = false)
    (h : ∀ tr w, p (s.s_stopped.getD false) {s with trace := tr, toWorld := w}) :
    Ensures s f_paused p := by
  unfold f_paused
  token_steps
  exact h _ _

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
  unfold f_ₘtoken_grant f_ₘtoken_renew f_ₘtoken_noop chooseM checked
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

-- Exactly one successful authorization with the public arguments, and
-- exactly one new event. Compare the suffix without assuming an empty trace.
def Observed (s t : State) (principal : Address) (args topics : List Val) (data : Val) : Prop :=
  t.auth = s.auth ++ [(principal,args)] ∧ t.events = s.events ++ [(topics,data)]

private abbrev addr := Val.text "Address"
private abbrev amount := Val.number "i128"
private abbrev topic := Val.text "Symbol"

theorem transfer_spec (s : State) (src : Address) (dst : Muxed) (n : Int) (hs : s.linked = false) :
    Ensures s (entry_transfer src dst n) fun _ t =>
      (ledger s).paused = false ∧ 0 ≤ n ∧ n ≤ (ledger s).balance src ∧
      ledger t = (ledger s).move src dst.1 n ∧
      Observed s t src [addr src,Wire.muxed dst,amount n] [topic "transfer",addr src,addr dst.1]
        (if dst.2 = none then amount n else R_Payment.toVal ⟨n,dst.2⟩) := by
  unfold entry_transfer f_transfer f_ₘtoken_debit f_ₘtoken_credit f_ₘtoken_plain
    f_ₘtoken_muxed modifyLog recordObs checked chooseM
  execute_token
  all_goals simp_all [Observed, ledger, Ledger.move, Ledger.change, Int.sub_eq_add_neg, getD_ite]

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

-- Positive spends replace just this grant and keep its original expiration.
-- A zero spend leaves the stored grant unchanged, even when absent.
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
    f_ₘtoken_credit f_ₘtoken_debit f_ₘtoken_plain modifyLog recordObs checked chooseM f_ₘtoken_noop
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
    checked chooseM f_ₘtoken_noop
  execute_token
  all_goals simp_all [Observed, spend, ledger, Ledger.burn, Ledger.change, Ledger.approve,
    Int.sub_eq_add_neg, getD_ite, allowanceData, expired]
  all_goals simp [show ¬0 < n by omega]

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

-- A finite witness covers every nonzero balance. It may grow with each call;
-- there is no fixed list of test accounts or bound on the number of holders.
def Backed (b : Address → Int) (supply : Int) : Prop :=
  (∀ a, 0 ≤ b a) ∧ ∃ holders : List Address, holders.Nodup ∧
    (∀ a, a ∉ holders → b a = 0) ∧ (holders.map b).sum = supply

def Sound (s : State) := Backed (ledger s).balance (ledger s).supply

theorem empty_sound : Sound {} := by
  exact ⟨fun _ => Int.le_refl 0, [], by simp [ledger]⟩

-- A useful consequence for clients that reason about only one account.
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

-- All exported mutations after deployment. The constructor is checked once
-- on a fresh ledger. Views are covered by the frame equalities above.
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

-- The universal results above concern successful transitions. Exercise each
-- mutation successfully too, so an implementation that always fails is caught.
private def examples : Bool := Id.run do
  let s : State := {allowed := ["admin","bob"], minPersistent := 100}
  let .ok (_,a) := (entry___constructor [65] [66] "admin" 100).run s | return false
  let .ok (_,b) := (entry_mint "alice" 20).run a | return false
  let .ok (_,c) := (entry_transfer "admin" ("alice",none) 10).run b | return false
  let .ok (_,d) := (entry_pause "admin").run c | return false
  if (step (entry_transfer "admin" ("bob",none) 0) d).1 != .error (.contract .err_EnforcedPause)
    then return false
  -- Approval is deliberately not covered by the pause guard.
  let .ok (_,e) := (entry_approve "admin" "bob" 95 5).run d | return false
  let .ok (_,f) := (entry_unpause "admin").run e | return false
  -- Allowance is debited before the balance check. A failed debit rolls it back.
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
end OzFungible
