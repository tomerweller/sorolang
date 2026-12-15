import AcceptImage
import CheckedTransfer

namespace CheckedAccept
open WasmExecution WasmStorage AcceptFrames
open WasmExpr (pack)
open CheckedRenounce (word abi)
open CountFrames (fromBytes)
open RenounceFrames (vec lookup ledger remove)
open TransferBranches (address abort)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Entry where
  name : String
  body : CheckedTransfer.Body
  adminClass : Nat
  adminKey : String
  adminType : String
  temporary : Nat
  pendingKey : String
  pendingType : String
  pendingFields : CheckedTransfer.Fields
  eventFields : CheckedTransfer.Fields
  noAdmin : Nat
  noPending : Nat
  expired : Nat
  deriving DecidableEq

def reviewed : Entry :=
  let p := ("value","p","PendingTransfer",0)
  let addr := ("field",".address","Address",1)
  ⟨"accept_admin_transfer",
   [("stmt","let","old",1),("require","AdminNotSet","Address",1),
    ("read","$roles_chief","Option<Address>",0),("stmt","let","p",1),
    ("require","NoPendingTransfer","PendingTransfer",1),
    ("read","$roles_pending","Option<PendingTransfer>",0),
    ("stmt","check","TransferExpired",1),("compare","<=","bool",2),
    ("builtin","ledger_sequence","u32",0),("field",".live_until_ledger","u32",1),p,
    ("stmt","auth","",1),addr,p,("stmt","delete","$roles_pending",0),
    ("stmt","write","$roles_chief",1),addr,p,("stmt","emit","",3),
    ("value","'admin_transfer_completed'","Symbol",0),addr,p,
    ("construct","@Accepted","Accepted",1),("value","old","Address",0)],
   2,"#Admin","Address",0,"#PendingAdmin","PendingTransfer",
   [("address","Address"),("live_until_ledger","u32")],[("previous_admin","Address")],
   2001,2200,2203⟩

abbrev Pending := String × Int
structure Source (m : Type → Type) where
  enter : String → m Unit
  admin : Nat → String → m (Option String)
  pending : Nat → String → m (Option Pending)
  now : m Int
  auth : String → m Unit
  delete : Nat → String → m Unit
  write : Nat → String → String → m Unit
  log : String → String → m Unit
  fail : Nat → m Unit

variable {m : Type → Type} [Monad m] [LawfulMonad m]
def after (s : Source m) (e : Entry) (old a : String) : m Unit := do
  s.auth a
  s.delete e.temporary e.pendingKey
  s.write e.adminClass e.adminKey a
  s.log a old

def eval (s : Source m) (e : Entry) (late : Int → Int → Bool) : m Unit := do
  s.enter e.name
  let some old ← s.admin e.adminClass e.adminKey | s.fail e.noAdmin
  let some p ← s.pending e.temporary e.pendingKey | s.fail e.noPending
  let n ← s.now
  if late n p.2 then s.fail e.expired else after s e old p.1

inductive Cache where
  | empty
  | admin (a : String)
  | pending (p : Pending)
abbrev Host (m : Type → Type) := Runtime m Cache

-- A required typed read is one logical operation. Only a successful hit
-- supplies a cached value to the following fetch, which consumes it.
structure ReadLaw (h : Host m) (r : RequiredRead.Read) (k : Nat) (read : m (Option α))
    (save : α → Cache) (encode : α → Nat) : Prop where
  probe : h.call hasKey [k,r.cls] .empty =
    (do let v ← read; pure (v.isSome.toNat,(v.map save).getD .empty))
  get : ∀ v, h.call fetch [k,r.cls] (save v) = pure (encode v,.empty)
  tag : ∀ v, encode v &&& 255 = r.tag

structure Objects where
  addr : String → Nat
  sym : String → Nat
  vec : List Nat → Nat
  record : Pending → Nat
  blank : Nat
  accepted : String → Nat

structure Laws (s : Source m) (h : Host m) (o : Objects) (d : Data) : Prop where
  empty : h.call CheckedView.vector [] .empty = pure (o.vec [],.empty)
  push : ∀ xs x, h.call CheckedView.push [o.vec xs,x] .empty = pure (o.vec (xs ++ [x]),.empty)
  pending : h.call fromBytes [pack d.pending,pack 12] .empty = pure (o.sym "PendingAdmin",.empty)
  field : h.call fromBytes [pack d.deadline,pack 17] .empty = pure (o.sym "live_until_ledger",.empty)
  topic : h.call fromBytes [pack d.topic,pack 24] .empty = pure (o.sym "admin_transfer_completed",.empty)
  previous : h.call fromBytes [pack d.previous,pack 14] .empty = pure (o.sym "previous_admin",.empty)
  chief : ReadLaw h admin (o.vec [CheckedAdmin.key]) (s.admin 2 "#Admin") .admin o.addr
  transfer : ReadLaw h AcceptFrames.pending (o.vec [o.sym "PendingAdmin"])
    (s.pending 0 "#PendingAdmin") .pending o.record
  now : h.call ledger [] .empty = (do let n ← s.now; pure (pack (word n).val,.empty))
  untilLedger : ∀ p, h.call lookup [o.record p,o.sym "live_until_ledger"] .empty =
    pure (pack (word p.2).val,.empty)
  account : ∀ p, h.call lookup [o.record p,address] .empty = pure (o.addr p.1,.empty)
  auth : ∀ a, h.call CheckedAdmin.auth [o.addr a] .empty = (do s.auth a; pure (2,.empty))
  delete : h.call remove [o.vec [o.sym "PendingAdmin"],0] .empty =
    (do s.delete 0 "#PendingAdmin"; pure (2,.empty))
  put : ∀ a, h.call SetterFrames.write [o.vec [CheckedAdmin.key],o.addr a,2] .empty =
    (do s.write 2 "#Admin" a; pure (2,.empty))
  map : h.call MemberFrames.newMap [] .empty = pure (o.blank,.empty)
  insert : ∀ old, h.call MemberFrames.insert [o.blank,o.sym "previous_admin",o.addr old] .empty =
    pure (o.accepted old,.empty)
  event : ∀ a old, h.call SetterFrames.event
    [o.vec [o.sym "admin_transfer_completed",o.addr a],o.accepted old] .empty =
    (do s.log a old; pure (2,.empty))
  failure : ∀ n, n ∈ [2001,2200,2203] →
    h.call MemberFrames.fail [MemberFrames.errorWord n] .empty = (do s.fail n; pure (2,.empty))

def Stops (s : Source m) := ∀ n, n ∈ [2001,2200,2203] →
  ∀ k t : Unit → m Nat, (s.fail n >>= k) = (s.fail n >>= t)

variable {s : Source m} {h : Host m} {o : Objects} {d : Data}
theorem error (c : Laws s h o d) (stop : Stops s) (n : Nat) (hn : n ∈ [2001,2200,2203]) :
    play h (abort n) .empty = (do s.fail n; pure 2) := by
  simp only [abort,play,c.failure n hn,bind_assoc,pure_bind]
  exact stop n hn _ _

theorem required (c : Laws s h o d) (stop : Stops s)
    {r : RequiredRead.Read} {k : Nat} {read : m (Option α)} {save : α → Cache} {encode : α → Nat}
    (law : ReadLaw h r k read save encode) (hn : r.missing ∈ [2001,2200,2203])
    (next : Nat → Trace) :
    play h (RequiredRead.requests r k next) .empty =
      (do let some v ← read | do s.fail r.missing; pure 2
          play h (next (encode v)) .empty) := by
  simp only [RequiredRead.requests,play,law.probe,bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext v
  cases v with
  | none => exact error c stop _ hn
  | some a => simp [play,law.get,law.tag]

theorem success (c : Laws s h o d) (old : String) (p : Pending) :
    play h (authorize d (o.addr old) (o.record p)) .empty =
      (do after s reviewed old p.1; pure 2) := by
  have tag : o.addr p.1 &&& 255 = 77 := c.chief.tag _
  simp only [authorize,changed,sent,vec,chief,play,c.account,tag,↓reduceIte,c.auth,c.empty,
    c.pending,c.push,c.delete,c.put,c.topic,c.map,c.previous,c.insert,c.event,List.nil_append,
    List.cons_append,pure_bind,bind_assoc,after,reviewed]

theorem time (c : Laws s h o d) (stop : Stops s) (old : String) (p : Pending) (n : Int) :
    play h (check d (o.addr old) (o.record p) (pack (word n).val) (pack (word p.2).val)) .empty =
      ((if abi n p.2 then s.fail 2203 else after s reviewed old p.1) >>= fun _ => pure 2) := by
  have tag : pack (word p.2).val % 2^32 = 4 := by unfold pack; omega
  have le : pack (word n).val ≤ pack (word p.2).val ↔ (word n).val ≤ (word p.2).val := by
    unfold pack; omega
  simp only [check,tag,↓reduceIte,le,abi,decide_eq_true_eq]
  split
  · rw [ite_eq_right (by omega)]
    exact success c old p
  · rw [ite_eq_left (by omega)]
    exact error c stop _ (by decide)

theorem agreement (c : Laws s h o d) (stop : Stops s) :
    (do s.enter reviewed.name; play h (requests d) .empty) =
      (do eval s reviewed abi; pure 2) := by
  simp only [requests,chief,play,c.empty,c.push,List.nil_append,pure_bind,
    required c stop c.chief (by decide),eval,bind_assoc]
  apply congrArg (Bind.bind _)
  funext _
  apply congrArg (Bind.bind _)
  funext v
  cases v with
  | none => rfl
  | some old =>
    simp only [vec,play,c.empty,c.pending,c.push,List.nil_append,pure_bind,
      required c stop c.transfer (by decide),bind_assoc]
    apply congrArg (Bind.bind _)
    funext hit
    cases hit with
    | none => rfl
    | some p =>
      simp only [deadline,play,c.now,c.field,c.untilLedger,bind_assoc,pure_bind]
      apply congrArg (Bind.bind _)
      funext n
      exact time c stop old p n
end CheckedAccept
