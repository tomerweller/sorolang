import ContextSignature
import ByteStorage
import examples.ml_dsa_account.ml_dsa_account

namespace ContextAgreement
open Soro Soro_MlDsaAccount WasmExecution WasmByteRequests ContextSignature ByteStorage
set_option maxHeartbeats 3000000

def key := WasmExpr.shortSymbol "Owner"
def module := image key 1952 3309
def spec :=
  let n := fun (s : String) => s.toUTF8.toList
  WasmHost.metadata (WasmHost.Entry.spec
    ⟨ctor,[],true,[(n "public_key",.fixed 1952)],.done,.unit⟩ ++ WasmHost.Entry.spec
    ⟨auth,[],true,[(n "signature_payload",.fixed 32),(n "signature",.fixed 3309),
      (n "_auth_contexts",.values)],.done,.unit⟩)

def cell : Location := ⟨2,"#Owner",[]⟩
def readKey : SoroM (Option Bytes) :=
  storageRead cell (fun s => s.s_owner) false
    (some fun raw => raw.rawBytes.filter fun bs => bs.length == 1952)
def store (bs : Bytes) : SoroM Unit := do
  storageWrite cell (some (.bytes "Bytes" bs))
  modify fun s => {s with s_owner := some bs}
def signature (pk p s ctx : Bytes) : SoroM Unit := do
  ordinary (← dispatch "@verify_ml_dsa_65"
    [.bytes "Bytes" pk,.bytes "Bytes" p,.bytes "Bytes" s,.bytes "Bytes" ctx]
    (fun st => st.hooks.host_verify_ml_dsa_65_Bytes1952_Bytes32_Bytes3309_Bytes
      st.toHostState pk p s ctx))

def enter (entry : String) (scope : List Val) : SoroM Unit :=
  modify fun s => {s with
    entry, scope, pending := [], active := if s.ancestors.isEmpty then [] else s.active}

structure Laws (h : Machine Failure State) (o : Objects) : Prop extends Common h o key .trap where
  put : ∀ bs, h.call putFn [o.ownerKey,o.word bs,2] none = (do store bs; pure (2,none))
  has : h.call hasFn [o.ownerKey,2] none =
    (do let old ← readKey; pure (old.isSome.toNat,old.map o.word))
  fetch : ∀ bs, h.call getFn [o.ownerKey,2] (some (o.word bs)) = pure (o.word bs,none)
  emptyBytes : h.call emptyFn [] none = pure (o.word [],none)
  verify : ∀ pk p s ctx, h.call verifyFn [o.word pk,o.word p,o.word s,o.word ctx] none =
    (do signature pk p s ctx; pure (2,none))

theorem registration (c : Laws h o) (pk : Bytes) (size : pk.length = 1952) :
    (do enter "__constructor" [.bytes "Bytes" pk]
        play h (invoke module ctor [o.word pk]) none) =
      (entry___constructor pk >>= fun _ => pure 2) := by
  rw [module,ctor_run,register,length_ok c.toCommon pk size,makeKey,key_ok c.toCommon,play,c.put]
  simp [entry___constructor,size,f___constructor,play,store,enter,cell]

theorem auth_ok (c : Laws h o) (p s : Bytes) (ctx : List Val)
    (hp : p.length = 32) (hs : s.length = 3309) (hc : context &&& 255 = 75)
    (st : State) (valid : Valid readKey 1952 st) :
    raw (play h (checkAuth key 1952 3309 (o.word p) (o.word s) context) none) st =
      raw (f___check_auth p s ctx >>= fun _ => pure 2) st := by
  rw [checkAuth,length_ok c.toCommon p hp,length_ok c.toCommon s hs,
    ite_eq_left hc,verify,makeKey,key_ok c.toCommon,play,c.has]
  simp only [bind_assoc,pure_bind,f___check_auth]
  apply after_read st valid
  · exact c.trap
  · intro pk len
    simp [play,c.fetch,length_ok c.toCommon pk len,c.emptyBytes,c.verify,readM,signature]

def authState (p s : Bytes) (ctx : List Val) (st : State) : State :=
  {st with
    entry := "__check_auth", scope := [.bytes "Bytes" p,.bytes "Bytes" s,.vector ctx],
    pending := [], active := if st.ancestors.isEmpty then [] else st.active}

theorem authentication (c : Laws h o) (p s : Bytes) (ctx : List Val)
    (hp : p.length = 32) (hs : s.length = 3309) (hc : context &&& 255 = 75)
    (st : State) (valid : Valid readKey 1952 (authState p s ctx st)) :
    raw (do enter "__check_auth" [.bytes "Bytes" p,.bytes "Bytes" s,.vector ctx]
            play h (invoke module auth [o.word p,o.word s,context]) none) st =
      raw (entry___check_auth p s ctx >>= fun _ => pure 2) st := by
  rw [module,auth_run]
  simp only [entry___check_auth,hp,hs,bne_self_eq_false,Bool.false_eq_true,
    ↓reduceIte,show ctx.map (fun item => item) = ctx by simp,bind_assoc]
  exact auth_ok c p s ctx hp hs hc _ valid
end ContextAgreement
