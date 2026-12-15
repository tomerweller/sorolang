import MemberFrames
import CheckedCount
namespace CheckedMember
open WasmExecution WasmStorage MemberFrames
open CheckedRole (Helper dispatch)
open CheckedCount (buildPair hostCall)
open IndexedFrames (pair ttl)
open CountFrames (fromBytes longKey)
open WasmExpr (pack shortSymbol U)
open WasmKeyMemory (Memory)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Entry where
  name : String
  view : Bool
  role : String
  index : String
  recordType : String
  first : String
  second : String
  roleArg : String
  indexArg : String
  keyVar : String
  field : String
  storage : Nat
  key : String
  readArg : String
  error : String
  code : Nat
  account : String
  renewArg : String
  threshold : Nat
  target : Nat
  returned : String
  deriving DecidableEq

def reviewed : Entry := ⟨"get_role_member",false,"role","index","RoleAccountKey","role",
  "index","role","index","key","$roles_members",1,"RoleAccounts","key","IndexOutOfBounds",
  2002,"account","key",1537920,1555200,"account"⟩

structure Key where
  role : String
  index : U

structure Source (m : Type → Type) where
  enter : String → Key → m Unit
  get : Nat → String → Key → m (Option String)
  extend : Nat → String → Key → Nat → Nat → m Unit
  missing : Nat → m String
  invalid : m String

variable {m : Type → Type} [Monad m] [LawfulMonad m]
def eval (s : Source m) (e : Entry) (r : String) (n : U) : m String := do
  if e.roleArg != e.role || e.indexArg != e.index || e.readArg != e.keyVar ||
      e.renewArg != e.keyVar || e.returned != e.account then return ← s.invalid
  let key : Key := ⟨r,n⟩
  s.enter e.name key
  let some a ← s.get e.storage e.key key | return ← s.missing e.code
  s.extend e.storage e.key key e.threshold e.target
  return a

def text := "RoleAccounts".toUTF8.toList
abbrev Ready := CheckedCount.KeyReady 12 text
abbrev Host (m : Type → Type) := Runtime m (Option String × Memory)
structure Objects where
  role : Nat
  empty : Nat
  partialMap : Nat
  record : Nat
  name : Nat
  vec : Nat
  addr : String → Nat

structure Laws (s : Source m) (h : Host m) (o : Objects) (key : Key) : Prop where
  tag : IndexedFrames.symbol o.role
  address : ∀ a, o.addr a &&& 255 = 77
  nameBound : o.name < 2^64
  recordBound : o.record < 2^64
  empty : ∀ mem, h.call newMap [] (none,mem) = pure (o.empty,none,mem)
  role : ∀ mem, h.call insert [o.empty,shortSymbol "role",o.role] (none,mem) =
    pure (o.partialMap,none,mem)
  index : ∀ mem, h.call insert [o.partialMap,shortSymbol "index",pack key.index.val] (none,mem) =
    pure (o.record,none,mem)
  symbol : ∀ mem p, p+12 ≤ 65536 → CheckedCount.bytes mem p 12 = text →
    h.call fromBytes [pack p,pack 12] (none,mem) = pure (o.name,none,mem)
  vector : ∀ mem p, p+16 ≤ 65536 → WasmKeyMemory.slice mem p 2 = [o.name,o.record] →
    h.call WasmKeyMemory.fromMemory [pack p,pack 2] (none,mem) = pure (o.vec,none,mem)
  read : ∀ mem, h.call hasKey [o.vec,1] (none,mem) =
    (do let v ← s.get 1 "RoleAccounts" key; pure (v.isSome.toNat,v,mem))
  fetch : ∀ a mem, h.call WasmStorage.fetch [o.vec,1] (some a,mem) =
    pure (o.addr a,none,mem)
  renew : ∀ mem, h.call ttl [o.vec,1,pack 1537920,pack 1555200] (none,mem) =
    (do s.extend 1 "RoleAccounts" key 1537920 1555200; pure (2,none,mem))
  abort : ∀ mem, h.call MemberFrames.fail [errorWord 2002] (none,mem) =
    (do let _ ← s.missing 2002; pure (2,none,mem))

variable {s : Source m} {h : Host m} {o : Objects} {key : Key}
  {d : Helper} {ptr : Nat} {mem : Memory}

theorem build (c : Laws s h o key) (ok : Ready d ptr mem) (k : Nat → Trace) :
    ∃ out, Ready d ptr out ∧ play (dispatch pair h d) (longKey ptr 12 o.record k) (none,mem) =
      play (dispatch pair h d) (k o.vec) (none,out) :=
  buildPair ok none k c.nameBound c.recordBound (c.symbol mem ptr) c.vector

theorem renew_ok (c : Laws s h o key) (ok : Ready d ptr mem) (a : Nat) :
    play (dispatch pair h d) (after ptr o.record a) (none,mem) =
      (do s.extend 1 "RoleAccounts" key 1537920 1555200; pure a) := by
  obtain ⟨_,_,built⟩ := build c ok fun k =>
    .request ttl [k,1,pack 1537920,pack 1555200] fun _ => .result a
  rw [after,built]
  simp [play,hostCall h d ttl (by decide),c.renew]

theorem agreement (c : Laws s h o key) (ok : Ready d ptr mem)
    (stop : ∀ k l : String → m Nat, (s.missing 2002 >>= k) = (s.missing 2002 >>= l)) :
    play (dispatch pair h d) (requests ptr o.role (pack key.index.val)) (none,mem) =
      (do let v ← s.get 1 "RoleAccounts" key
          match v with
          | none => return o.addr (← s.missing 2002)
          | some a =>
            s.extend 1 "RoleAccounts" key 1537920 1555200
            return o.addr a) := by
  simp only [requests,withRecord,play,hostCall h d newMap (by decide),
    hostCall h d insert (by decide),c.empty,c.role,c.index,pure_bind]
  obtain ⟨out,ready,built⟩ := build c ok fun k =>
    .request hasKey [k,1] fun b => if b%2^32 = 0 then
      .request MemberFrames.fail [errorWord 2002] fun _ => .trap
    else .request fetch [k,1] fun a => if a &&& 255 = 77 then after ptr o.record a else .trap
  rw [lookup,built]
  simp only [play,hostCall h d hasKey (by decide),c.read,bind_assoc,pure_bind]
  congr 1
  funext v
  cases v with
  | none =>
    simp [play,hostCall h d MemberFrames.fail (by decide),c.abort]
    rw [← bind_pure_comp]
    exact stop _ _
  | some a =>
    simp [play,hostCall h d fetch (by decide),c.fetch,c.address,renew_ok c ready]
end CheckedMember
