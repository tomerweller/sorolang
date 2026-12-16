import CheckedAddressFold
import examples.modular_account.modular_account
namespace DelegateSource
open Soro Soro_ModularAccount
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def reviewed : CheckedAddressFold.Program :=
  ⟨"members",1,"Signer",[("InsufficientDelegates",2),("UnknownDelegate",1)],
    [⟨"register",false,"acc","signer","i",.write "members" "signer"⟩,
     ⟨"verify",true,"acc","signer","i",.member "members" "signer" "UnknownDelegate"⟩,
     ⟨"delegate",false,"acc","signer","i",.grant "signer"⟩],
    [⟨"__constructor",.vector "signers",[.walk "signers" none "register" none]⟩,
     ⟨"__check_auth",.auth "_signature_payload" "_signatures" "_auth_contexts",
       [.fetch "signers",.more "signers" 0 "InsufficientDelegates",
        .walk "signers" none "verify" (some "verified"),
        .walk "signers" (some "verified") "delegate" none]⟩]⟩
def enter (entry : String) (scope : List Val) : SoroM Unit :=
  modify fun s => {s with
    entry,scope,pending := [],active := if s.ancestors.isEmpty then [] else s.active}
def loc (x : Address) : Location := ⟨1,"Signer",[.text "Address" x]⟩
def write (l : Location) (x : Address) : SoroM Unit := do
  storageWrite l (some Val.unit)
  modify fun st => {st with s_members := fun k => if k == x then some () else st.s_members k}
def has (l : Location) (x : Address) : SoroM Bool := do
  return (← storageRead l (fun st => (st.s_members x).map fun _ => ())
    true (some (fun _ => some ()))).isSome
def host : CheckedAddressFold.Host SoroM where
  enter := enter
  write := write
  has := has
  fetch := delegatedSigners
  grant := delegateAuth
  fail n := match n with
    | 1 => throw (.contract .err_UnknownDelegate)
    | 2 => throw (.contract .err_InsufficientDelegates)
    | _ => throw .decode
  invalid := throw .decode

def member (x : Address) : SoroM Unit := do
  if !(← has (loc x) x) then throw (.contract .err_UnknownDelegate)
def store (x : Address) := write (loc x) x
def check (xs : List Address) : SoroM Unit := do
  if !decide (xs.length > 0) then throw (.contract .err_InsufficientDelegates)
  forM xs member
  forM xs delegateAuth
  pure ()

theorem fold (cb : Unit → Address → Int → SoroM Unit) (act : Address → SoroM Unit)
    (ok : ∀ x i, cb () x i = act x) (xs : List Address) (u : Unit) :
    Soro_ModularAccount.foldM xs u cb = forM xs act := by
  unfold Soro_ModularAccount.foldM
  generalize (0 : Nat) = i
  induction xs generalizing i u with
  | nil => rfl
  | cons x xs ih =>
    cases u
    rw [List.zipIdx_cons,List.foldlM_cons,ok,List.forM_cons]
    simp only [ih]
    <;> rfl

theorem register_eq (xs : List Address) :
    f___constructor xs = (do forM xs store; pure ()) := by
  rw [f___constructor,fold f_register store (by intros; simp [f_register,store,write,loc])]

theorem check_eq (p : Bytes) (ctx : List Val) :
    f___check_auth p () ctx = (delegatedSigners >>= check) := by
  have eq : ∀ x i, f_verify () x i = member x := by
    intros
    simp [f_verify,member,has,loc]
  simp only [f___check_auth,fold f_verify member eq,
    fold f_delegate delegateAuth (by intros; simp [f_delegate])]
  apply congrArg (fun g => delegatedSigners >>= g)
  funext xs
  simp [check]

theorem constructor (hp : t = reviewed) (xs : List Address) :
    CheckedAddressFold.init host t "__constructor" xs = entry___constructor xs := by
  subst t
  rw [entry___constructor,register_eq]
  rfl

theorem authentication (hp : t = reviewed) (p : Bytes) (ctx : List Val) :
    CheckedAddressFold.auth host t "__check_auth" p ctx = entry___check_auth p () ctx := by
  subst t
  rw [entry___check_auth,check_eq]
  rw [show (delegatedSigners >>= check) = (do
      let xs ← delegatedSigners
      if !decide (xs.length > 0) then throw (.contract .err_InsufficientDelegates)
      forM xs member
      forM xs delegateAuth
      pure ()) from rfl]
  simp [CheckedAddressFold.auth,CheckedAddressFold.run,reviewed,host,enter]
  <;> rfl
end DelegateSource
