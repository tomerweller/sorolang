import TransferLocals
namespace CheckedTransfer
open WasmExecution WasmStorage TransferBranches
open WasmExpr (pack U)
open TransferLocals (Bound marker ptr frame)
open TransferImage (Extra)
open CountFrames (fromBytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

abbrev Body := List (String × String × String × Nat)
abbrev Fields := List (String × String)
structure Entry where
  gate : CheckedAdmin.Prefix
  suffix : Body
  cancel : String × Fields × Body
  nominate : String × Fields × Body
  storage : Nat
  key : String
  recordName : String
  pending : Fields
  event : Fields
  errors : List (String × Nat)
  deriving DecidableEq

def reviewed : Entry :=
  let who := ("value","new_admin","Address",0)
  let limit := ("value","live_until_ledger","u32",0)
  let next := ("value","new","Address",0)
  let deadline := ("value","deadline","u32",0)
  let clock := ("builtin","ledger_sequence","u32",0)
  let ttl := ("value","ttl","u32",0)
  ⟨AdminFrames.expected .transfer,
   [("stmt","discard","",1),("branch","if:","void",3),("compare","==","bool",2),
    limit,("value","0","u32",0),("call","@$roles_cancel","void",1),who,
    ("call","@$roles_nominate","void",2),who,limit,("stmt","emit","",3),
    ("value","'admin_transfer_initiated'","Symbol",0),("value","old","Address",0),
    ("construct","@Nomination","Nomination",2),who,limit],
   ("$roles_cancel",[("new","Address")],
    [("stmt","let","p",1),("require","NoPendingTransfer","PendingTransfer",1),
     ("read","$roles_pending","Option<PendingTransfer>",0),
     ("stmt","check","InvalidPendingAccount",1),("compare","==","bool",2),
     ("field",".address","Address",1),("value","p","PendingTransfer",0),next,
     ("stmt","delete","$roles_pending",0)]),
   ("$roles_nominate",[("new","Address"),("deadline","u32")],
    [("stmt","check","InvalidTransferDeadline",1),("logic","&&","bool",2),
     ("compare","<=","bool",2),deadline,("builtin","max_live_until_ledger","u32",0),
     ("compare",">=","bool",2),deadline,clock,
     ("stmt","let","ttl",1),("checked","-","u32",2),deadline,clock,
     ("stmt","write","$roles_pending",1),("construct","@PendingTransfer","PendingTransfer",2),
     next,deadline,("stmt","extend","$roles_pending",2),ttl,ttl]),
   0,"#PendingAdmin","PendingTransfer",[("address","Address"),("live_until_ledger","u32")],
   [("new_admin","Address"),("live_until_ledger","u32")],
   [("NoPendingTransfer",2200),("InvalidPendingAccount",2202),("InvalidTransferDeadline",2201)]⟩

structure Source (m : Type → Type) where
  read : Nat → String → m (Option String)
  delete : Nat → String → m Unit
  maxLive : m U
  now : m U
  put : Nat → String → String → U → m Unit
  extend : Nat → String → U → m Unit
  log : String → String → U → m Unit
  fail : Nat → m Unit
  arithmetic : m Unit

variable {m : Type → Type} [Monad m] [LawfulMonad m]
def cancelSource (s : Source m) (e : Entry) (next : String) : m Unit := do
  let some a ← s.read e.storage e.key | s.fail 2200
  if a == next then s.delete e.storage e.key else s.fail 2202
def change (s : Source m) (e : Entry) (next : String) (d : U) : m Unit := do
  let now ← s.now
  let some ttl := WasmExpr.arith .sub d now | s.arithmetic
  s.put e.storage e.key next d
  s.extend e.storage e.key ttl
def nominateSource (s : Source m) (e : Entry) (next : String) (d : U) : m Unit := do
  let last ← s.maxLive
  if d.val ≤ last.val then
    let n ← s.now
    if d.val ≥ n.val then change s e next d else s.fail 2201
  else s.fail 2201
def eval (s : Source m) (e : Entry) (old next : String) (d : U) : m Unit := do
  if d.val = 0 then cancelSource s e next else nominateSource s e next d
  s.log old next d

abbrev Host (m : Type → Type) := Runtime m (Option String)
structure Objects where
  addr : String → Nat
  sym : String → Nat
  vec : List Nat → Nat
  map : List (Nat × Nat) → Nat
  record : String → Nat

def key (o : Objects) := o.vec [o.sym "PendingAdmin"]
def record (o : Objects) (a : String) (d : U) :=
  o.map [(address,o.addr a),(o.sym "live_until_ledger",pack d.val)]
def payload (o : Objects) (a : String) (d : U) :=
  o.map [(TransferFrames.field,o.addr a),(o.sym "live_until_ledger",pack d.val)]

structure Laws (s : Source m) (h : Host m) (o : Objects) (x : Extra) : Prop where
  empty : h.call CheckedView.vector [] none = pure (o.vec [],none)
  push : ∀ xs w, h.call CheckedView.push [o.vec xs,w] none = pure (o.vec (xs ++ [w]),none)
  pending : h.call fromBytes [pack (ptr x),pack 12] none = pure (o.sym "PendingAdmin",none)
  deadline : h.call fromBytes [pack x.deadline,pack 17] none = pure (o.sym "live_until_ledger",none)
  topic : h.call fromBytes [pack x.topic,pack 24] none = pure (o.sym "admin_transfer_initiated",none)
  read : h.call hasKey [key o,0] none = (do let v ← s.read 0 "#PendingAdmin"; pure (v.isSome.toNat,v))
  get : ∀ a, h.call fetch [key o,0] (some a) = pure (o.record a,none)
  mapTag : ∀ a, o.record a &&& 255 = 76
  lookup : ∀ a, h.call RenounceFrames.lookup [o.record a,address] none = pure (o.addr a,none)
  addrTag : ∀ a, o.addr a &&& 255 = 77
  compare : ∀ a b, ∃ w, (w = 0 ↔ a = b) ∧
    h.call TransferBranches.cmp [o.addr a,o.addr b] none = pure (w,none)
  delete : h.call RenounceFrames.remove [key o,0] none =
    (do s.delete 0 "#PendingAdmin"; pure (2,none))
  maxLive : h.call maximum [] none = (do let n ← s.maxLive; pure (pack n.val,none))
  now : h.call RenounceFrames.ledger [] none = (do let n ← s.now; pure (pack n.val,none))
  fail : ∀ n, n ∈ [2200,2201,2202] →
    h.call MemberFrames.fail [MemberFrames.errorWord n] none = (do s.fail n; pure (2,none))
  newMap : h.call MemberFrames.newMap [] none = pure (o.map [],none)
  first : ∀ k a, k ∈ [address,TransferFrames.field] →
    h.call MemberFrames.insert [o.map [],k,o.addr a] none = pure (o.map [(k,o.addr a)],none)
  second : ∀ k a (d : U), k ∈ [address,TransferFrames.field] →
    h.call MemberFrames.insert [o.map [(k,o.addr a)],o.sym "live_until_ledger",pack d.val] none =
      pure (o.map [(k,o.addr a),(o.sym "live_until_ledger",pack d.val)],none)
  put : ∀ a d, h.call SetterFrames.write [key o,record o a d,0] none =
    (do s.put 0 "#PendingAdmin" a d; pure (2,none))
  renew : ∀ t : U, h.call IndexedFrames.ttl [key o,0,pack t.val,pack t.val] none =
    (do s.extend 0 "#PendingAdmin" t; pure (2,none))
  log : ∀ old a d, h.call SetterFrames.event
    [o.vec [o.sym "admin_transfer_initiated",o.addr old],payload o a d] none =
      (do s.log old a d; pure (2,none))

-- Execute the only nested local call in nomination. Its trap represents
-- checked subtraction failure, distinct from a host rejection.
def dispatch (h : Host m) (x : Extra) : Host m := {h with
  call := fun fn args st => if fn = marker x then do
    let [a,b] := args | do let v ← h.invalid; pure (v,st)
    let v ← play h (TransferFrames.runPair x.subtract a b) st
    pure (v,st)
  else h.call fn args st}

variable {s : Source m} {h : Host m} {o : Objects} {x : Extra} {i : AdminImage.Image}
omit [LawfulMonad m] in
theorem hostCall (h : Host m) (x : Extra) (fn : WasmDecode.Import) (ne : fn.1 ≠ []) :
    (dispatch h x).call fn = h.call fn := by
  have diff : fn ≠ marker x := fun eq => ne (congrArg Prod.fst eq)
  simp [dispatch,diff]

def Stops (s : Source m) := ∀ n, n ∈ [2200,2201,2202] →
  ∀ k t : Unit → m Nat, (s.fail n >>= k) = (s.fail n >>= t)

theorem error (c : Laws s h o x) (stop : Stops s) (n : Nat) (hn : n ∈ [2200,2201,2202]) :
    play h (abort n) none = (do s.fail n; pure 2) := by
  simp only [abort,play,c.fail n hn,bind_assoc,pure_bind]
  exact stop n hn _ _

theorem cancel_ok (c : Laws s h o x) (stop : Stops s) (next : String) :
    play h (cancel (ptr x) (o.addr next)) none = (do cancelSource s reviewed next; pure 2) := by
  simp only [cancel,RenounceFrames.vec,play,c.empty,c.pending,c.push,List.nil_append,pure_bind,
    cancelSource,bind_assoc]
  rw [show o.vec [o.sym "PendingAdmin"] = key o by rfl,c.read,bind_assoc]
  simp only [pure_bind]
  apply congrArg (Bind.bind _)
  funext v
  cases v with
  | none => exact error c stop 2200 (by decide)
  | some a =>
    obtain ⟨w,eq,call⟩ := c.compare a next
    simp only [Option.isSome_some,Bool.toNat_true,show 1%2^32 ≠ 0 by decide,↓reduceIte,
      play,c.get,pure_bind,c.mapTag,account,c.lookup,c.addrTag,call,eq,beq_iff_eq]
    split
    · simp only [deleted,RenounceFrames.vec,play,c.empty,c.pending,c.push,List.nil_append,pure_bind]
      rw [show o.vec [o.sym "PendingAdmin"] = key o by rfl,c.delete,bind_assoc]
      simp only [pure_bind]
      rfl
    · exact error c stop 2202 (by decide)

theorem emit_ok (c : Laws s h o x) (old next : String) (d : U) :
    play h (TransferFrames.emitTrace x.topic x.deadline (o.addr old) (o.addr next) (pack d.val)) none =
      (do s.log old next d; pure 2) := by
  have log := c.log old next d
  unfold payload at log
  simp only [TransferFrames.emitTrace,RenounceFrames.vec,play,c.empty,c.topic,c.push,c.newMap,
    c.first TransferFrames.field next (by decide),c.deadline,
    c.second TransferFrames.field next d (by decide),List.nil_append,List.cons_append,pure_bind,
    log,bind_assoc]

theorem saved_ok (c : Laws s h o x) (next : String) (d t : U) :
    play (dispatch h x) (saved (ptr x) x.deadline (o.addr next) (pack d.val) (pack t.val)) none =
      (do s.put 0 "#PendingAdmin" next d; s.extend 0 "#PendingAdmin" t; pure 2) := by
  have put := c.put next d
  have renew := c.renew t
  unfold key record at put
  unfold key at renew
  simp only [saved,renewed,RenounceFrames.vec,play,hostCall h x CheckedView.vector (by decide),
    hostCall h x CheckedView.push (by decide),hostCall h x fromBytes (by decide),
    hostCall h x MemberFrames.newMap (by decide),hostCall h x MemberFrames.insert (by decide),
    hostCall h x SetterFrames.write (by decide),hostCall h x IndexedFrames.ttl (by decide),
    c.empty,c.pending,c.push,c.newMap,c.first address next (by decide),c.deadline,
    c.second address next d (by decide),List.nil_append,pure_bind,put,renew,bind_assoc]

def Arithmetic (s : Source m) (h : Host m) :=
  ∀ k : Nat → m Nat, (h.trap >>= k) = (do s.arithmetic; pure 2)

theorem change_ok (c : Laws s h o x) (link : Bound i x) (trap : Arithmetic s h)
    (next : String) (d : U) :
    play (dispatch h x) (updated (marker x) (ptr x) x.deadline (o.addr next) (pack d.val)) none =
      (do change s reviewed next d; pure 2) := by
  simp only [updated,play,hostCall h x RenounceFrames.ledger (by decide),c.now,change,
    bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext n
  have call : (dispatch h x).call (marker x) [pack d.val,pack n.val] none =
      (do let v ← play h (TransferFrames.reply (WasmExpr.encoded (WasmExpr.arith .sub d n))) none
          pure (v,none)) := by simp only [dispatch,↓reduceIte,link.subtract]
  rw [call,bind_assoc]
  cases e : WasmExpr.arith .sub d n with
  | none => exact trap _
  | some t =>
    simp only [WasmExpr.encoded,Option.map_some,TransferFrames.reply,play,pure_bind,bind_assoc]
    exact saved_ok c next d t

theorem nominate_ok (c : Laws s h o x) (link : Bound i x) (stop : Stops s)
    (trap : Arithmetic s h) (next : String) (d : U) :
    play (dispatch h x) (nominate (marker x) (ptr x) x.deadline (o.addr next) (pack d.val)) none =
      (do nominateSource s reviewed next d; pure 2) := by
  have err : play (dispatch h x) (abort 2201) none = (do s.fail 2201; pure 2) := by
    rw [← error c stop 2201 (by decide)]
    simp only [abort,play,hostCall h x MemberFrames.fail (by decide)]
    rfl
  simp only [nominate,play,hostCall h x maximum (by decide),c.maxLive,nominateSource,
    bind_assoc,pure_bind]
  apply congrArg (Bind.bind _)
  funext last
  simp only [show pack d.val ≤ pack last.val ↔ d.val ≤ last.val by unfold pack; omega]
  split
  · simp only [play,hostCall h x RenounceFrames.ledger (by decide),c.now,pure_bind,bind_assoc]
    apply congrArg (Bind.bind _)
    funext n
    simp only [show pack d.val ≥ pack n.val ↔ d.val ≥ n.val by unfold pack; omega]
    split
    · exact change_ok c link trap next d
    · exact err
  · exact err

def resume (i : AdminImage.Image) (x : Extra) (h : Host m) : Trace → m Nat
  | .request fn [a] k => if fn = x.cancel.marker then do
      let v ← play h (frame i x.cancel.body 46 [a]) none
      play h (k v) none
    else h.invalid
  | .request fn [a,b] k => if fn = x.nominate.marker then do
      let v ← play (dispatch h x) (frame i x.nominate.body 43 [a,b]) none
      play h (k v) none
    else h.invalid
  | _ => h.invalid

theorem agreement (c : Laws s h o x) (link : Bound i x) (stop : Stops s)
    (trap : Arithmetic s h) (old next : String) (d : U) :
    resume i x h (TransferFrames.requests x.cancel.marker x.nominate.marker x.topic x.deadline
      (o.addr old) (o.addr next) (pack d.val)) = (do eval s reviewed old next d; pure 2) := by
  have zero : pack d.val = 4 ↔ d.val = 0 := by unfold pack; omega
  unfold TransferFrames.requests eval
  simp only [zero]
  split <;> simp only [resume,↓reduceIte,link.cancel,link.nominate,cancel_ok c stop,
    nominate_ok c link stop trap,emit_ok c,bind_assoc,pure_bind]
end CheckedTransfer
