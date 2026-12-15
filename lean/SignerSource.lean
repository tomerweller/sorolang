import CheckedMembership
import examples.multisig_1_of_n_account.multisig_1_of_n_account

namespace SignerSource
open Soro Soro_OneOfN
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def reviewed : CheckedMembership.Program :=
  ⟨⟨"keys","Signer","Signature","public_key","signature","UnknownSigner","__constructor",
    "signers","register","register","acc","key","index","keys","__check_auth",
    "signature_payload","signature","_auth_context","UnknownSigner"⟩,2,1,"signers",.arg "key",
    "keys",.field "signature" "public_key",.field "signature" "public_key",
    .arg "signature_payload",.field "signature" "signature"⟩
def enter (entry : String) (scope : List Val) : SoroM Unit :=
  modify fun s => {s with
    entry,scope,pending := [],active := if s.ancestors.isEmpty then [] else s.active}
def loc (x : Bytes) : Location := ⟨2,"Signer",[.bytes "Bytes" x]⟩
def write (l : Location) (x : Bytes) : SoroM Unit := do
  storageWrite l (some Val.unit)
  modify fun st => {st with s_keys := fun k => if k == x then some () else st.s_keys k}
def present (l : Location) (x : Bytes) : SoroM Bool := do
  return (← storageRead l (fun st => (st.s_keys x).map fun _ => ())
    true (some (fun _ => some ()))).isSome
def verify (k p s : Bytes) : SoroM Unit := do
  ordinary (← dispatch "@verify_ed25519" [.bytes "Bytes" k,.bytes "Bytes" p,.bytes "Bytes" s]
    (fun st => st.hooks.host_verify_ed25519_Bytes32_Bytes32_Bytes64 st.toHostState k p s))
def host : CheckedMembership.Host SoroM where
  enter := enter
  write := write
  present := present
  verify := verify
  fail n := if n = 1 then throw (.contract .err_UnknownSigner) else throw .decode
  invalid := throw .decode

def Valid (xs : List Bytes) := ∀ x ∈ xs, x.length = 32
def writes (xs : List Bytes) := forM xs (fun x => write (loc x) x)

theorem fold (xs : List Bytes) (valid : Valid xs) :
    forM xs (CheckedMembership.register host reviewed) = writes xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have step : CheckedMembership.register host reviewed x = write (loc x) x := by
      simp [CheckedMembership.register,reviewed,valid x (by simp)]
      rfl
    unfold writes at *
    rw [List.forM_cons,step,ih (fun y hy => valid y (by simp [hy]))]
    rfl

theorem generated (xs : List Bytes) (i : Nat) :
    (xs.zipIdx i).foldlM (fun a p => f_register a p.1 p.2) () = writes xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.foldlM_cons]
    have next (a : Unit) : (xs.zipIdx (i+1)).foldlM (fun b p => f_register b p.1 p.2) a =
        writes xs := ih _
    simp only [next]
    simp [f_register,writes,write,loc]

theorem constructor (hp : t = reviewed) (xs : List Bytes) (valid : Valid xs) :
    CheckedMembership.init host t xs = entry___constructor xs := by
  subst t
  simp only [CheckedMembership.init,fold xs valid,entry___constructor,f___constructor,
    Soro_OneOfN.foldM,generated]
  rfl

theorem auth (hp : t = reviewed) (p k s : Bytes) (ctx : List Val) (ok : p.length = 32) :
    CheckedMembership.auth host t p k s ctx = entry___check_auth p ⟨k,s⟩ ctx := by
  subst t
  simp [CheckedMembership.auth,reviewed,ok,entry___check_auth,CheckedMembership.eval,
    f___check_auth,host,present,verify,enter,CheckedMembership.loc,R_Signature.toVal]
  <;> rfl
end SignerSource
