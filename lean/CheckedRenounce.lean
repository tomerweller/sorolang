import RenounceFrames
namespace CheckedRenounce
open WasmExecution WasmStorage RenounceFrames
open WasmExpr (pack U)
open CountFrames (fromBytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

structure Entry where
  gate : CheckedAdmin.Prefix
  probe : String
  clock : String
  comparison : String
  read : String
  missing : String
  recordName : String
  first : String
  firstType : String
  second : String
  secondType : String
  field : String
  error : String
  code : Nat
  pending : String
  temporary : Nat
  pendingKey : String
  admin : String
  adminClass : Nat
  adminKey : String
  topic : String
  principal : String
  payload : String
  deriving DecidableEq

def reviewed : Entry := ⟨AdminFrames.expected .renounce,"$roles_pending","ledger_sequence",">",
  "$roles_pending","trap","PendingTransfer","address","Address","live_until_ledger","u32",
  "live_until_ledger","TransferInProgress",2009,"$roles_pending",0,"#PendingAdmin",
  "$roles_chief",2,"#Admin","admin_renounced","old","@empty_map"⟩

structure Source (m : Type → Type) where
  present : Nat → String → m Bool
  now : m Int
  deadline : Nat → String → m (Option Int)
  deletePending : Nat → String → m Unit
  deleteAdmin : Nat → String → m Unit
  log : String → String → m Unit
  abort : Nat → m Unit
  missing : m Bool

variable {m : Type → Type} [Monad m] [LawfulMonad m]
def after (s : Source m) (e : Entry) (a : String) : m Unit := do
  s.deletePending e.temporary e.pendingKey
  s.deleteAdmin e.adminClass e.adminKey
  s.log e.topic a

def later (n w : Int) := decide (n > w)
def word (n : Int) : U := ⟨n.toNat % 2^32,Nat.mod_lt _ (by decide)⟩
def abi (n w : Int) := decide ((word n).val > (word w).val)
theorem valid (n w : Int) (hn : 0 ≤ n ∧ n < 2^32) (hw : 0 ≤ w ∧ w < 2^32) :
    abi n w = later n w := by
  simp only [abi,later,word,Nat.mod_eq_of_lt (show n.toNat < 2^32 by omega),
    Nat.mod_eq_of_lt (show w.toNat < 2^32 by omega)]
  simp only [decide_eq_decide]
  omega

def eval (s : Source m) (e : Entry) (gt : Int → Int → Bool) (a : String) : m Unit := do
  let hit ← s.present e.temporary e.pendingKey
  let ok ← if !hit then pure true else do
    let n ← s.now
    let some w ← s.deadline e.temporary e.pendingKey | s.missing
    pure (gt n w)
  if !ok then s.abort e.code
  after s e a

inductive Stage where
  | probe | read | cached (w : Int)
abbrev Host (m : Type → Type) := Runtime m Stage
structure Objects where
  addr : String → Nat
  sym : String → Nat
  vec : List Nat → Nat
  record : Int → Nat
  emptyMap : Nat

structure Laws (s : Source m) (h : Host m) (o : Objects) (d : Data) : Prop where
  empty : ∀ st, h.call CheckedView.vector [] st = pure (o.vec [],st)
  push : ∀ xs x st, h.call CheckedView.push [o.vec xs,x] st = pure (o.vec (xs ++ [x]),st)
  pending : ∀ st, h.call fromBytes [pack d.pending,pack 12] st = pure (o.sym "PendingAdmin",st)
  field : ∀ st, h.call fromBytes [pack d.deadline,pack 17] st = pure (o.sym "live_until_ledger",st)
  topic : ∀ st, h.call fromBytes [pack d.topic,pack 15] st = pure (o.sym "admin_renounced",st)
  probe : h.call hasKey [o.vec [o.sym "PendingAdmin"],0] .probe =
    (do let b ← s.present 0 "#PendingAdmin"; pure (b.toNat,.read))
  now : h.call ledger [] .read = (do let n ← s.now; pure (pack (word n).val,.read))
  read : h.call hasKey [o.vec [o.sym "PendingAdmin"],0] .read =
    (do let w ← s.deadline 0 "#PendingAdmin"
        pure (w.isSome.toNat,(w.map Stage.cached).getD .read))
  get : ∀ w, h.call fetch [o.vec [o.sym "PendingAdmin"],0] (.cached w) =
    pure (o.record w,.read)
  tag : ∀ w, o.record w &&& 255 = 76
  lookup : ∀ w, h.call RenounceFrames.lookup [o.record w,o.sym "live_until_ledger"] .read =
    pure (pack (word w).val,.read)
  abort : h.call MemberFrames.fail [MemberFrames.errorWord 2009] .read =
    (do s.abort 2009; pure (2,.read))
  delPending : h.call remove [o.vec [o.sym "PendingAdmin"],0] .read =
    (do s.deletePending 0 "#PendingAdmin"; pure (2,.read))
  delAdmin : h.call remove [o.vec [CheckedAdmin.key],2] .read =
    (do s.deleteAdmin 2 "#Admin"; pure (2,.read))
  map : h.call MemberFrames.newMap [] .read = pure (o.emptyMap,.read)
  log : ∀ a, h.call SetterFrames.event [o.vec [o.sym "admin_renounced",o.addr a],o.emptyMap] .read =
    (do s.log "admin_renounced" a; pure (2,.read))

variable {s : Source m} {h : Host m} {o : Objects} {d : Data}
theorem clear (c : Laws s h o d) (a : String) :
    play h (cleared d (o.addr a)) .read = (do after s reviewed a; pure 2) := by
  simp only [cleared,vec,play,c.empty,c.push,c.pending,c.topic,c.delPending,c.delAdmin,
    c.map,c.log,List.nil_append,List.cons_append,pure_bind,bind_assoc,after,reviewed]

def finish (s : Source m) (a : String) (ok : Bool) : m Nat := do
  if !ok then s.abort 2009
  after s reviewed a
  pure 2

theorem time (c : Laws s h o d) (a : String) (n w : Int)
    (stop : ∀ k t : Unit → m Nat, (s.abort 2009 >>= k) = (s.abort 2009 >>= t)) :
    play h (decideTime d (o.addr a) (pack (word n).val) (pack (word w).val)) .read =
      finish s a (abi n w) := by
  have tag : pack (word w).val % 2^32 = 4 := by unfold pack; omega
  have gt : pack (word n).val > pack (word w).val ↔ (word n).val > (word w).val := by
    unfold pack; omega
  simp only [decideTime,tag,↓reduceIte,gt,abi]
  split
  next ok => simpa [finish,ok] using clear c a
  next no =>
    simp only [denied,play,c.abort,bind_assoc,pure_bind,finish,decide_eq_false no,
      Bool.not_false,↓reduceIte]
    exact stop _ _

theorem agreement (c : Laws s h o d) (a : String)
    (stop : ∀ k t : Unit → m Nat, (s.abort 2009 >>= k) = (s.abort 2009 >>= t))
    (trap : ∀ k : Bool → m Nat, h.trap = (s.missing >>= k)) :
    play h (requests d (o.addr a)) .probe = (do eval s reviewed abi a; pure 2) := by
  simp only [requests,vec,play,c.empty,c.pending,c.push,List.nil_append,c.probe,pure_bind,
    bind_assoc,eval]
  apply congrArg (Bind.bind _)
  funext hit
  cases hit with
  | false => simpa [play] using clear c a
  | true =>
    simp only [Bool.toNat_true,show (1:Nat) ≠ 0 by decide,↓reduceIte,Bool.not_true,Bool.false_eq_true,
      play,c.now,bind_assoc,pure_bind]
    apply congrArg (Bind.bind _)
    funext n
    simp only [pending,vec,play,c.empty,c.pending,c.push,List.nil_append,c.read,pure_bind,bind_assoc]
    apply congrArg (Bind.bind _)
    funext v
    cases v with
    | none =>
      simp only [bind_assoc]
      exact trap _
    | some w =>
      simp only [Option.isSome_some,Bool.toNat_true,Option.map_some,Option.getD_some,
        show 1%2^32 ≠ 0 by decide,↓reduceIte,play,c.get,pure_bind,c.tag,c.field,c.lookup,
        time c a n w stop]
      cases e : abi n w <;> simp [finish,reviewed]
end CheckedRenounce
