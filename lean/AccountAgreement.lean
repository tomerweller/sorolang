import AccountTransitions
import ByteStorage
import examples.simple_account.simple_account

namespace AccountAgreement
open Soro Soro_SimpleAccount WasmExecution AccountTransitions
open WasmByteRequests ByteStorage
set_option maxHeartbeats 3000000

def cell : Location := ⟨2,"#Owner",[]⟩
def present : SoroM (Option Unit) :=
  storageRead cell (fun s => s.s_owner.map fun _ => ()) true (some fun _ => some ())
def readKey : SoroM (Option Soro.Bytes) :=
  storageRead cell (fun s => s.s_owner) false
    (some fun raw => raw.rawBytes.filter fun bs => bs.length == 32)
def store (bs : Soro.Bytes) : SoroM Unit := do
  storageWrite cell (some (.bytes "Bytes" bs))
  modify fun s => {s with s_owner := some bs}
def signature (pk p s : Soro.Bytes) : SoroM Unit := do
  ordinary (← dispatch "@verify_ed25519"
    [.bytes "Bytes" pk,.bytes "Bytes" p,.bytes "Bytes" s]
    (fun st => st.hooks.host_verify_ed25519_Bytes32_Bytes32_Bytes64 st.toHostState pk p s))

def enter (entry : String) (scope : List Val) : SoroM Unit :=
  modify fun s => {s with
    entry, scope, pending := [], active := if s.ancestors.isEmpty then [] else s.active}

-- Per-import platform contracts. Object words stand for related logical
-- values, not bitwise equality between handles from different VMs.
structure Registration (h : Machine Failure State) (o : Objects) : Prop extends Common h o owner .trap where
  has : h.call hasFn [o.ownerKey,2] none =
    (do let old ← present; pure (old.isSome.toNat,none))
  put : ∀ bs, h.call putFn [o.ownerKey,o.word bs,2] none =
    (do store bs; pure (2,none))

structure Authentication (h : Machine Failure State) (o : Objects) : Prop extends Common h o owner .trap where
  has : h.call hasFn [o.ownerKey,2] none =
    (do let old ← readKey; pure (old.isSome.toNat,old.map o.word))
  fetch : ∀ bs, h.call getFn [o.ownerKey,2] (some (o.word bs)) = pure (o.word bs,none)
  verify : ∀ pk p s, h.call verifyFn [o.word pk,o.word p,o.word s] none =
    (do signature pk p s; pure (2,none))

theorem register_ok (c : Registration h o) (pk : Soro.Bytes) (size : pk.length = 32) :
    play h (register (o.word pk)) none =
      (f___constructor pk >>= fun _ => pure 2) := by
  rw [register,length_ok c.toCommon pk size,makeKey,key_ok c.toCommon,play,c.has]
  simp only [bind_assoc,pure_bind,f___constructor]
  apply congrArg (fun f => present >>= f)
  funext old
  cases old with
  | none =>
    simp only [Option.isSome_none,Bool.toNat_false,↓reduceIte,makeKey,key_ok c.toCommon,play,c.put,
      bind_assoc,pure_bind,store,Bool.not_false,Bool.not_true,Bool.false_eq_true]
    rfl
  | some _ => exact c.trap

def ValidRead := Valid readKey 32

theorem auth_ok (c : Authentication h o) (p s : Soro.Bytes) (ctx : List Val)
    (hp : p.length = 32) (hs : s.length = 64) (hc : context &&& 255 = 75)
    (st : State) (valid : ValidRead st) :
    raw (play h (checkAuth (o.word p) (o.word s) context) none) st =
      raw (f___check_auth p s ctx >>= fun _ => pure 2) st := by
  rw [checkAuth,length_ok c.toCommon p hp,length_ok c.toCommon s hs,
    ite_eq_left hc,verify,makeKey,key_ok c.toCommon,play,c.has]
  simp only [bind_assoc,pure_bind,f___check_auth]
  apply after_read st valid
  · exact c.trap
  · intro pk len
    simp [play,c.fetch,length_ok c.toCommon pk len,c.verify,readM,signature]

def authState (p s : Soro.Bytes) (ctx : List Val) (st : State) : State :=
  {st with
    entry := "__check_auth", scope := [.bytes "Bytes" p,.bytes "Bytes" s,.vector ctx],
    pending := [], active := if st.ancestors.isEmpty then [] else st.active}

theorem constructor (m : WasmDecode.Module) (hm : m = image)
    (c : Registration h o) (pk : Soro.Bytes) (size : pk.length = 32) :
    (do enter "__constructor" [.bytes "Bytes" pk]
        play h (invoke m ctor [o.word pk]) none) =
      (entry___constructor pk >>= fun _ => pure 2) := by
  rw [hm,ctor_run,register_ok c pk size]
  simp only [entry___constructor,size,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    bind_assoc,enter]

theorem authenticate (m : WasmDecode.Module) (hm : m = image)
    (c : Authentication h o) (p s : Soro.Bytes) (ctx : List Val)
    (hp : p.length = 32) (hs : s.length = 64) (hc : context &&& 255 = 75)
    (st : State) (valid : ValidRead (authState p s ctx st)) :
    raw (do enter "__check_auth" [.bytes "Bytes" p,.bytes "Bytes" s,.vector ctx]
            play h (invoke m auth [o.word p,o.word s,context]) none) st =
      raw (entry___check_auth p s ctx >>= fun _ => pure 2) st := by
  rw [hm,auth_run]
  simp only [entry___check_auth,hp,hs,bne_self_eq_false,Bool.false_eq_true,
    ↓reduceIte,show ctx.map (fun item => item) = ctx by simp,bind_assoc]
  exact auth_ok c p s ctx hp hs hc _ valid
end AccountAgreement
