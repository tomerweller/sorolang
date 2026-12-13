-- Explicit abstractions. Register per address; never infer from an interface.
namespace Token
def maxAmount : Int := 2^127 - 1
def valid (n : Int) : Bool := 0 ≤ n && n ≤ maxAmount

def setBalance (w : World) (asset account : Address) (value : Int) : World :=
  {w with funds := fun t a => if t == asset && a == account then value else w.funds t a}

theorem other_balance (w : World) (t a b : Address) (n : Int) (h : b ≠ a) :
    (setBalance w t a n).funds t b = w.funds t b := by simp [setBalance,h]

def moveFunds (w : World) (t src dst : Address) (n : Int) : World :=
  let debit := setBalance w t src (w.funds t src-n)
  setBalance debit t dst (debit.funds t dst+n)

theorem conservation (w : World) (t src dst : Address) (n : Int) :
    let post := moveFunds w t src dst n
    post.funds t src + post.funds t dst = w.funds t src + w.funds t dst := by
  by_cases h : src = dst
  · subst dst
    simp [moveFunds,setBalance]
  · simp [moveFunds,setBalance,h,Ne.symm h]
    omega

theorem transfer_frame (w : World) (t src dst other : Address) (n : Int)
    (hs : other ≠ src) (hd : other ≠ dst) :
    (moveFunds w t src dst n).funds t other = w.funds t other := by
  simp [moveFunds,setBalance,hs,hd]

def allowance (s : Frame) (owner spender : Address) : Int :=
  let (n,expiry) := s.grants s.self owner spender
  if expiry ≥ s.sequence then n else 0

def grant (w : World) (t owner spender : Address) (amount expires : Int) : World :=
  {w with grants := fun a b c => if (a,b,c) == (t,owner,spender) then (amount,expires)
    else w.grants a b c}

private def permission (s : Frame) (owner : Address) (spender : Option Address) (n : Int) :
    Option World := do
  let w ← Auth.check s (spender.getD owner) false s.scope
  let some byWhom := spender | return w
  let left := allowance s owner byWhom
  guard (left ≥ n)
  return grant w s.self owner byWhom (left-n) (s.grants s.self owner byWhom).2

private def transfer (s : Frame) (src dst : Address) (n : Int)
    (spender : Option Address := none) : Reply Val := Id.run do
  let t := s.self
  if !valid n || s.frozen t src || s.frozen t dst || s.funds t src < n then return .rejection 1
  let some w := permission s src spender n | return .rejection 2
  let post := moveFunds w t src dst n
  if !valid (post.funds t dst) then return .rejection 3
  return .ok .unit {post with transfers := post.transfers ++ [(t,src,dst,n)]}

def run (a : Asset) (s : Frame) : Reply Val := Id.run do
  let t := s.self
  let w := s.toWorld
  match s.entry,s.scope with
  | "balance", [.text "Address" owner] => return .ok (.number "i128" (w.funds t owner)) w
  | "allowance", [.text "Address" owner,.text "Address" spender] =>
    return .ok (.number "i128" (allowance s owner spender)) w
  | "decimals", [] => return .ok (.number "u32" a.decimals) w
  | "name", [] => return .ok (.bytes "String" a.name) w
  | "symbol", [] => return .ok (.bytes "String" a.symbol) w
  | "approve", [.text "Address" owner,.text "Address" spender,.number "i128" n,.number "u32" exp] =>
    if !valid n || exp > s.maxLive || (n > 0 && exp < s.sequence) then return .rejection 1
    let some post := Auth.check s owner false s.scope | return .rejection 2
    return .ok .unit (grant post t owner spender n exp)
  | "transfer", [.text "Address" src,.text "Address" dst,.number "i128" n] =>
    let some (account,_) := Wire.asMuxed (.text "Address" dst) | return .unmodeled
    return transfer s src account n
  | "transfer_from", [.text "Address" spender,.text "Address" src,.text "Address" dst,.number "i128" n] =>
    return transfer s src dst n (some spender)
  | "burn", [.text "Address" src,.number "i128" n]
  | "burn_from", [.text "Address" _,.text "Address" src,.number "i128" n] =>
    if !valid n || s.frozen t src || w.funds t src < n then return .rejection 1
    let spender := if s.entry == "burn" then none else
      match s.scope.head? with | some (.text _ x) => some x | _ => none
    let some post := permission s src spender n | return .rejection 2
    return .ok .unit (setBalance post t src (w.funds t src-n))
  | "authorized", [.text "Address" account] =>
    if !a.sac then return .unmodeled
    return .ok (.boolean (!(s.frozen t account))) w
  | "admin", [] =>
    if !a.sac then return .unmodeled
    let some owner := a.admin | return .unmodeled
    return .ok (.text "Address" owner) w
  | _, _ =>
    if !a.sac then return .unmodeled
    if !["set_admin","set_authorized","mint","clawback"].contains s.entry then return .unmodeled
    let some owner := a.admin | return .unmodeled
    let some post := Auth.check s owner false s.scope | return .rejection 2
    match s.entry,s.scope with
    | "set_admin", [.text "Address" dst] =>
      let updated : Asset := {a with admin := some dst}
      return .ok .unit {post with assets := fun k => if k == t then some updated else post.assets k}
    | "set_authorized", [.text "Address" who,.boolean ok] =>
      return .ok .unit {post with frozen := fun k u => if (k,u) == (t,who) then !ok else post.frozen k u}
    | "mint", [.text "Address" who,.number "i128" n] =>
      if !valid n || !valid (w.funds t who+n) || w.frozen t who then return .rejection 1
      return .ok .unit (setBalance post t who (w.funds t who+n))
    | "clawback", [.text "Address" who,.number "i128" n] =>
      if !a.clawback || !valid n || w.funds t who < n then return .rejection 1
      return .ok .unit (setBalance post t who (w.funds t who-n))
    | _, _ => return .unmodeled
end Token
