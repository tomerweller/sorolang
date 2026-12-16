import CheckedRemoval
namespace RemovalRuntime
open WasmExecution WasmDecode WasmStorage
open WasmExpr (pack U shortSymbol)
open RemovalImage (Image Runs frame)
open CheckedRemoval (Source)
open RemovalEffects (Data memberKey)
open WasmKeyMemory (Memory)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Objects extends CheckedRank.Objects where
  -- Representatives of the address and symbol handles in this invocation.
  account : String → String
  role : String → String
  blank : Nat
  first : String → Nat
  record : String → U → Nat
  event : String → Nat
  groups : List String → Nat

def memberKeyWord (o : Objects) (r : String) (j : U) := o.vec [o.sym "RoleAccounts",o.record r j]
def sizeKey (o : Objects) (r : String) := o.vec [o.sym "RoleAccountsCount",o.sym r]
def rankKey (o : Objects) (a r : String) := o.vec [RankFrames.key,o.addr a,o.sym r]
def groupKey (o : Objects) := o.vec [o.sym "ExistingRoles"]
def adminKey (o : Objects) := o.vec [CheckedAdmin.key]

inductive Cache where
  | ready | adminRead | addr (a : String) | count (n : U) | bytes (value : List UInt8)
abbrev Host (m : Type → Type) := Runtime m Cache
structure Calls (m : Type → Type) where
  rank : Nat → Nat → m Nat
  manager : Nat → m Nat
  groups : m Nat
  vector : List Nat → m Nat

variable {m : Type → Type} [Monad m] [LawfulMonad m]
-- Each vector helper overwrites the entire slice read by v.g. No other
-- memory is observable here. The image checks separation from literals.
def keyCall (h : Host m) (g : Calls m) (aux : CheckedRole.Helper) (xs : List Nat) : m Nat :=
  match WasmKeyMemory.execute aux.imports (CheckedRole.localArgs xs) aux.body.2 [] (fun _ => 0) with
  | .request fn [p,n] mem =>
    if fn = WasmKeyMemory.fromMemory ∧ p = pack aux.ptr ∧ n = pack xs.length then
      g.vector (WasmKeyMemory.slice mem aux.ptr xs.length)
    else h.invalid
  | .trap => h.trap
  | _ => h.invalid

abbrev Local (m : Type → Type) := Import → List Nat → m Nat
def base (i : Image) (h : Host m) (g : Calls m) : Local m
  | ([],[],2), args => keyCall h g i.pair args
  | ([],[],3), args => match i.triple with
    | some aux => keyCall h g aux args
    | none => h.invalid
  | ([],[1],2), [a,r] => g.rank a r
  | ([],[2],2), [a,b] => play h (TransferFrames.runPair i.sub a b) .ready
  | ([],[5],0), [] => g.groups
  | ([],[8],1), [r] => g.manager r
  | _,_ => h.invalid

def layer (h : Host m) (f : Local m) : Host m := {h with
  call := fun fn args st => if fn.1 = [] then do return (← f fn args,st)
    else h.call fn args st}
def nested (i : Image) (h : Host m) (g : Calls m) : Local m
  | ([],[3],3), [r,j,n] => play (layer h (base i h g))
      (frame i i.moving (RemovalMove.cost i.p+42) [r,j,n]) .ready
  | ([],[4],1), [r] => play (layer h (base i h g)) (frame i i.erasing 26 [r]) .ready
  | fn,args => base i h g fn args
def outer (i : Image) (h : Host m) (g : Calls m) : Local m
  | ([],[6],3), [a,r,c] => play (layer h (nested i h g))
      (frame i i.removal (RemovalFrames.fuel i.p) [a,r,c]) .ready
  | ([],[7],2), [c,r] => play (layer h (base i h g)) (frame i i.gate 59 [c,r]) .ready
  | _,_ => h.invalid

structure Laws (s : Source m) (h : Host m) (g : Calls m) (o : Objects) (d : Data) : Prop where
  addr : ∀ a, o.addr a &&& 255 = 77 ∧ o.addr a < 2^64
  sym : ∀ r, IndexedFrames.symbol (o.sym r) ∧ o.sym r < 2^64
  bound : ∀ r j, o.record r j < 2^64
  vector : ∀ xs, g.vector xs = pure (o.vec xs)
  empty : ∀ st, h.call CheckedView.vector [] st = pure (o.vec [],st)
  push : ∀ xs w st, h.call CheckedView.push [o.vec xs,w] st = pure (o.vec (xs ++ [w]),st)
  members : h.call CountFrames.fromBytes [pack d.members,pack 12] .ready =
    pure (o.sym "RoleAccounts",.ready)
  sizes : h.call CountFrames.fromBytes [pack d.members,pack 17] .ready =
    pure (o.sym "RoleAccountsCount",.ready)
  groups : h.call CountFrames.fromBytes [pack d.groups,pack 13] .ready =
    pure (o.sym "ExistingRoles",.ready)
  topic : h.call CountFrames.fromBytes [pack d.topic,pack 12] .ready =
    pure (o.sym "role_revoked",.ready)
  blank : h.call MemberFrames.newMap [] .ready = pure (o.blank,.ready)
  first : ∀ r, h.call MemberFrames.insert [o.blank,shortSymbol "role",o.sym r] .ready =
    pure (o.first r,.ready)
  second : ∀ r (j : U), h.call MemberFrames.insert [o.first r,shortSymbol "index",pack j.val] .ready =
    pure (o.record r j,.ready)
  caller : ∀ c, h.call MemberFrames.insert [o.blank,shortSymbol "caller",o.addr c] .ready =
    pure (o.event c,.ready)
  event : ∀ r a c, h.call SetterFrames.event
    [o.vec [o.sym "role_revoked",o.sym r,o.addr a],o.event c] .ready =
      (do s.log r a c; pure (2,.ready))
  auth : ∀ a, h.call CheckedAdmin.auth [o.addr a] .ready = (do s.auth a; pure (2,.ready))
  probe : h.call hasKey [adminKey o,2] .ready =
    (do let b ← s.present; pure (b.toNat,if b then .adminRead else .ready))
  admin : h.call hasKey [adminKey o,2] .adminRead =
    (do let v ← s.admin; pure (v.isSome.toNat,(v.map Cache.addr).getD .ready))
  chief : ∀ a, h.call fetch [adminKey o,2] (.addr a) = pure (o.addr a,.ready)
  cmp : ∀ c a, o.account c = c → ∃ w, (w = 0 ↔ c = a) ∧
    h.call TransferBranches.cmp [o.addr c,o.addr a] .ready = pure (w,.ready)
  size : ∀ r, h.call hasKey [sizeKey o r,1] .ready =
    (do let n ← s.size r; pure (n.isSome.toNat,(n.map Cache.count).getD .ready))
  getSize : ∀ r n, h.call fetch [sizeKey o r,1] (.count n) = pure (pack n.val,.ready)
  member : ∀ r j, h.call hasKey [memberKeyWord o r j,1] .ready =
    (do let v ← s.member r j; pure (v.isSome.toNat,(v.map Cache.addr).getD .ready))
  getMember : ∀ r j a, h.call fetch [memberKeyWord o r j,1] (.addr a) = pure (o.addr a,.ready)
  putMember : ∀ r j a, h.call SetterFrames.write [memberKeyWord o r j,o.addr a,1] .ready =
    (do s.setMember r j (some a); pure (2,.ready))
  putRank : ∀ a r (j : U), h.call SetterFrames.write [rankKey o a r,pack j.val,1] .ready =
    (do s.setRank a r (some j); pure (2,.ready))
  delMember : ∀ r j, h.call RenounceFrames.remove [memberKeyWord o r j,1] .ready =
    (do s.setMember r j none; pure (2,.ready))
  delRank : ∀ a r, h.call RenounceFrames.remove [rankKey o a r,1] .ready =
    (do s.setRank a r none; pure (2,.ready))
  putSize : ∀ r (n : U), h.call SetterFrames.write [sizeKey o r,pack n.val,1] .ready =
    (do s.setSize r n; pure (2,.ready))
  find : ∀ (xs : List String) r, o.role r = r → xs.length < 2^32 →
    h.call RemovalEffects.find [o.groups xs,o.sym r] .ready =
    pure (((xs.findIdx? (· == r)).map pack).getD 2,.ready)
  removeAt : ∀ xs n, n < 2^32 → h.call RemovalEffects.removeAt [o.groups xs,pack n] .ready =
    (do let ys ← s.removeAt xs n; pure (o.groups ys,.ready))
  putGroups : ∀ xs, h.call SetterFrames.write [groupKey o,o.groups xs,1] .ready =
    (do s.setGroups xs; pure (2,.ready))
  fail : ∀ n, n ∈ [2000,2007,2008] → h.call MemberFrames.fail [MemberFrames.errorWord n] .ready =
    (do s.fail n; pure (2,.ready))
  trap : h.trap = (do s.trap; pure 2)

-- Discharged by the three decoded sibling proofs, not a host assumption.
structure Siblings (s : Source m) (g : Calls m) (o : Objects) : Prop where
  rank : ∀ a r, g.rank (o.addr a) (o.sym r) = (do return CheckedRank.encode (← s.rank a r))
  manager : ∀ r, g.manager (o.sym r) = (do return ((← s.manager r).map o.sym).getD 2)
  groups : g.groups = (do return o.groups (← s.groups).val)

variable {s : Source m} {h : Host m} {g : Calls m} {o : Objects} {i : Image}
omit [LawfulMonad m] in
theorem key_ok (c : Laws s h g o i.data) (aux : CheckedRole.Helper) (xs : List Nat)
    (ok : WasmKeyMemory.check aux.imports xs.length aux.body = some aux.ptr)
    (bound : ∀ j, j < xs.length → CheckedRole.localArgs xs j < 2^64) :
    keyCall h g aux xs = pure (o.vec xs) := by
  obtain ⟨out,exec,words,_⟩ := WasmKeyMemory.checked ok _ (fun _ => 0) bound
  have eq : (List.range xs.length).map (CheckedRole.localArgs xs) = xs := by
    apply List.ext_getElem
    · simp
    · intro j hj ht
      simp [CheckedRole.localArgs,List.getElem?_eq_getElem ht]
  rw [keyCall,exec]
  simp only [true_and,↓reduceIte,words,eq,c.vector]

omit [LawfulMonad m] in
theorem host (h : Host m) (f : Local m) (fn : Import) (ne : fn.1 ≠ []) :
    (layer h f).call fn = h.call fn := by simp [layer,ne]

def Stops (s : Source m) := ∀ n, n ∈ [2000,2007,2008] →
  ∀ k t : Unit → m Nat, (s.fail n >>= k) = (s.fail n >>= t)
theorem error (c : Laws s h g o i.data) (stop : Stops s) (f : Local m) (n : Nat)
    (hn : n ∈ [2000,2007,2008]) :
    play (layer h f) (TransferBranches.abort n) .ready = (do s.fail n; pure 2) := by
  simp only [TransferBranches.abort,play,host h f MemberFrames.fail (by decide),
    c.fail n hn,bind_assoc,pure_bind]
  exact stop n hn _ _
end RemovalRuntime
