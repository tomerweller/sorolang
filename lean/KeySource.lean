import CheckedByteFold
import examples.openzeppelin.multisig_smart_account.ed25519_verifier

namespace KeySource
open Soro Soro_Ed25519Verifier
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def reviewed : CheckedByteFold.Program := [
  .predicate ⟨"verify",true,[("signature_payload",.bytes),("key_data",.fixed 32),("sig_data",.fixed 64)],
    [.verify (.arg "key_data" (.fixed 32)) (.arg "signature_payload" .bytes)
      (.arg "sig_data" (.fixed 64))]⟩ true,
  .convert "canonicalize_key" "key_data" (.fixed 32) (.asBytes (.arg "key_data" (.fixed 32))),
  .push "append" "keys" "key" "i" "keys" "canonicalize_key" (.arg "key" (.fixed 32)),
  .foldEmpty "batch_canonicalize_key" "keys_data" "keys_data" "append"]

def enter (entry : String) (scope : List Val) : SoroM Unit :=
  modify fun s => {s with
    entry, scope, pending := [], active := if s.ancestors.isEmpty then [] else s.active}
def signature (k p s : Bytes) : SoroM Unit := do
  ordinary (← dispatch "@verify_ed25519" [.bytes "Bytes" k,.bytes "Bytes" p,.bytes "Bytes" s]
    (fun st => st.hooks.host_verify_ed25519_Bytes32_Bytes_Bytes64 st.toHostState k p s))
def host : CheckedBytes.Host SoroM where
  enter := enter
  auth _ := throw .decode
  callUnit _ _ _ := throw .decode
  present _ := throw .decode
  read _ := throw .decode
  write _ _ := throw .decode
  verify := signature
  verifyMlDsa _ _ _ _ := throw .decode
  trap := throw .trap
  invalid := throw .decode

def Valid (xs : List Bytes) := ∀ x ∈ xs, x.length = 32

theorem verify (hp : t = reviewed) (p k s : Bytes) (hk : k.length = 32) (hs : s.length = 64) :
    CheckedByteFold.predicate host t "verify" [p,k,s] = entry_verify p k s := by
  subst t
  simp [CheckedByteFold.predicate,CheckedByteFold.lookup,CheckedByteFold.Function.name,
    reviewed,CheckedBytes.invoke,CheckedBytes.accepts,CheckedBytes.Input.val,List.forM,
    CheckedBytes.statement,CheckedBytes.eval,host,enter,signature,entry_verify,f_verify,hk,hs,List.lookup]

theorem canonical (hp : t = reviewed) (k : Bytes) (hk : k.length = 32) :
    CheckedByteFold.convert host t true "canonicalize_key" k = entry_canonicalize_key k := by
  subst t
  simp [CheckedByteFold.convert,CheckedByteFold.lookup,CheckedByteFold.Function.name,reviewed,
    CheckedBytes.accepts,CheckedBytes.eval,host,enter,entry_canonicalize_key,f_canonicalize_key,hk]

theorem callback (x : Bytes) (acc : List Bytes) (hx : x.length = 32) :
    CheckedByteFold.step host reviewed "append" acc x = pure (acc ++ [x]) := by
  simp [CheckedByteFold.step,CheckedByteFold.convert,CheckedByteFold.lookup,
    CheckedByteFold.Function.name,reviewed,CheckedBytes.accepts,CheckedBytes.eval,hx]

theorem fold (xs acc : List Bytes) (valid : Valid xs) :
    CheckedByteFold.fold host reviewed "append" xs acc = pure (acc ++ xs) := by
  induction xs generalizing acc with
  | nil => simp [CheckedByteFold.fold]
  | cons x xs ih =>
    rw [CheckedByteFold.fold,callback x acc (valid x (by simp)),pure_bind,
      ih _ (fun y h => valid y (by simp [h]))]
    simp

theorem generated (xs acc : List Bytes) (i : Nat) :
    (xs.zipIdx i).foldlM (fun a p => f_append a p.1 p.2) acc = pure (acc ++ xs) := by
  induction xs generalizing acc i with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.foldlM_cons]
    change (pure (acc ++ [x]) >>= fun a =>
      (xs.zipIdx (i+1)).foldlM (fun a p => f_append a p.1 p.2) a) = _
    rw [pure_bind,ih]
    simp

theorem batch (hp : t = reviewed) (xs : List Bytes) (valid : Valid xs) :
    CheckedByteFold.batch host t "batch_canonicalize_key" xs = entry_batch_canonicalize_key xs := by
  subst t
  have find : CheckedByteFold.lookup reviewed "batch_canonicalize_key" =
      some (.foldEmpty "batch_canonicalize_key" "keys_data" "keys_data" "append") := rfl
  simp only [CheckedByteFold.batch,find,fold xs [] valid,entry_batch_canonicalize_key,
    f_batch_canonicalize_key,Soro_Ed25519Verifier.foldM,generated,pure_bind]
  rfl
end KeySource
