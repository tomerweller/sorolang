import CheckedBytes
import AccountAgreement

namespace AccountSource
open Soro Soro_SimpleAccount AccountAgreement
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def owner : CheckedBytes.Cell := ⟨"owner",2,"#Owner",.fixed 32⟩
def reviewed : CheckedBytes.Program :=
  ⟨[owner],[
    ⟨"__constructor",false,[("public_key",.fixed 32)],
      [.absent "owner",.write "owner" (.arg "public_key" (.fixed 32))]⟩,
    ⟨"__check_auth",false,[("signature_payload",.fixed 32),("signature",.fixed 64),
      ("_auth_context",.values)],[.verify (.required "owner" (.fixed 32))
        (.arg "signature_payload" (.fixed 32)) (.arg "signature" (.fixed 64))]⟩]⟩

def host : CheckedBytes.Host SoroM where
  enter := enter
  auth _ := throw .decode
  callUnit _ _ _ := throw .decode
  present c := if c = owner then present else throw .decode
  read c := if c = owner then readKey else throw .decode
  write c bs := if c = owner then store bs else throw .decode
  verify := signature
  verifyMlDsa _ _ _ _ := throw .decode
  trap := throw .trap
  invalid := throw .decode

theorem absent_bind (b : Bool) (k : Unit → SoroM Unit) :
    ((if b then throw .trap else pure ()) >>= k) =
      (if b then throw .trap else k ()) := by cases b <;> rfl

theorem constructor (hp : t = reviewed) (pk : Bytes) (size : pk.length = 32) :
    CheckedBytes.invoke host t "__constructor" [.bytes pk] = entry___constructor pk := by
  subst t
  simp [CheckedBytes.invoke,reviewed,CheckedBytes.accepts,CheckedBytes.statement,
    CheckedBytes.eval,CheckedBytes.resolve,CheckedBytes.Input.val,owner,host,size,List.forM,bind_assoc,
    entry___constructor,f___constructor,enter,present,store,cell,absent_bind]

theorem require_eq (bs : Option Bytes) :
    CheckedBytes.requireValue host bs = readM bs (throw .trap) := by cases bs <;> rfl

theorem authentication (ht : t = reviewed) (p s : Bytes) (ctx : List Val)
    (hp : p.length = 32) (hs : s.length = 64) :
    CheckedBytes.invoke host t "__check_auth" [.bytes p,.bytes s,.vector ctx] =
      entry___check_auth p s ctx := by
  subst t
  simp [CheckedBytes.invoke,reviewed,CheckedBytes.accepts,CheckedBytes.statement,
    CheckedBytes.eval,CheckedBytes.resolve,CheckedBytes.Input.val,owner,hp,hs,List.forM,bind_assoc,
    entry___check_auth,f___check_auth,require_eq,List.lookup]
  simp [host,owner,enter,readKey,signature,cell]
end AccountSource
