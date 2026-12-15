import AddressFrames
import DelegateSource
namespace DelegateAgreement
open Soro Soro_ModularAccount WasmExecution AddressFrames WasmByteRequests
open WasmVectorFold (countFn getItem locals)
open WasmExpr (pack)
open DelegateSource (store member has loc enter)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Machine := Runtime SoroM Unit
structure Objects where
  address : Address → Nat
  vector : List Address → Nat
  bytes : Bytes → Nat
  context : List Val → Nat
  empty : Nat
  head : Nat
  cell : Address → Nat

structure Laws (h : Machine) (o : Objects) : Prop where
  vectorTag : ∀ xs, o.vector xs &&& 255 = 75
  addressTag : ∀ x, o.address x &&& 255 = 77
  contextTag : ∀ ctx, o.context ctx &&& 255 = 75
  width : ∀ p, p.length = 32 → h.call lengthFn [o.bytes p] () = pure (pack 32,())
  count : ∀ xs, xs.length < 2^32 → h.call countFn [o.vector xs] () = pure (pack xs.length,())
  get : ∀ xs i x, xs.length < 2^32 → xs[i]? = some x →
    h.call getItem [o.vector xs,pack i] () = pure (o.address x,())
  empty : h.call vectorFn [] () = pure (o.empty,())
  head : h.call pushFn [o.empty,key] () = pure (o.head,())
  cell : ∀ x, h.call pushFn [o.head,o.address x] () = pure (o.cell x,())
  put : ∀ x, h.call putFn [o.cell x,2,1] () = (do store x; pure (2,()))
  has : ∀ x, h.call hasFn [o.cell x,1] () = (do return ((← has (loc x) x).toNat,()))
  unknown : h.call failFn [1*2^32+3] () = throw (.contract .err_UnknownDelegate)
  insufficient : h.call failFn [2*2^32+3] () = throw (.contract .err_InsufficientDelegates)
  fetch : h.call fetchFn [] () = (do return (o.vector (← delegatedSigners),()))
  grant : ∀ x, h.call grantFn [o.address x] () = (do delegateAuth x; pure (2,()))

theorem count_ok (c : Laws h o) (xs : List Address) (bound : xs.length < 2^32) (t : Trace) :
    play h t () = play h (fixed (o.vector xs) xs.length t) () := by
  induction t with
  | result | invalid | exhausted | trap => rfl
  | request fn args k ih =>
    rw [fixed]
    split
    · rename_i eq
      rw [eq.1,eq.2,play,c.count xs bound,pure_bind]
      exact ih _
    · simp only [play,← ih]

def effect : Pass → Address → SoroM Unit
  | .store => store
  | .member => member
  | .grant => delegateAuth

theorem action_ok (c : Laws h o) (p : Pass) (x : Address) (t : Trace) :
    play h (action p (o.address x) t) () = (do effect p x; play h t ()) := by
  cases p with
  | store => simp only [action,cell,play,c.empty,c.head,c.cell,c.put,pure_bind,bind_assoc,effect]
  | grant => simp only [action,play,c.grant,pure_bind,bind_assoc,effect]
  | member =>
    simp only [action,cell,play,c.empty,c.head,c.cell,c.has,pure_bind,bind_assoc,effect,member]
    apply congrArg (fun g => has (loc x) x >>= g)
    funext found
    cases found with
    | false =>
      change play h (reject 1) () = _
      rw [reject,play,c.unknown]
      rfl
    | true => simp

theorem fold_ok (c : Laws h o) (p : Pass) (xs pre : List Address) (next : Trace)
    (bound : (pre ++ xs).length < 2^32) :
    play h (fold p (o.vector (pre ++ xs)) next xs.length pre.length) () =
      (do forM xs (effect p); play h next ()) := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    have item : (pre ++ x::xs)[pre.length]? = some x := by
      rw [List.getElem?_append_right (by omega),Nat.sub_self]; rfl
    rw [List.length_cons,fold,play,c.get _ _ _ bound item]
    have step := ih (pre ++ [x]) (by simpa using bound)
    simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at step
    simp only [pure_bind,c.addressTag,↓reduceIte,action_ok c,step,List.forM_cons,bind_assoc]

theorem all_ok (c : Laws h o) (p : Pass) (xs : List Address) (next : Trace)
    (bound : xs.length < 2^32) :
    play h (fold p (o.vector xs) next xs.length 0) () =
      (do forM xs (effect p); play h next ()) := fold_ok c p xs [] next bound

theorem init_ok (c : Laws h o) (f : Nat) (xs : List Address) (bound : xs.length < 2^32) :
    play h (enterExport image ctor [o.vector xs] (f+xs.length*23+29)) () =
      (do f___constructor xs; pure 2) := by
  rw [count_ok c xs bound,init_run f _ _ (c.vectorTag xs) bound,all_ok c _ _ _ bound,
    DelegateSource.register_eq]
  simp [effect,play]

theorem passes_ok (c : Laws h o) (f : Nat) (xs : List Address) (l : WasmDecode.Locals)
    (bound : xs.length < 2^32) :
    play h (remaining (budget f xs.length) (o.vector xs) l) () =
      (do DelegateSource.check xs; pure 2) := by
  rw [count_ok c xs bound,remaining_run f _ _ l bound,result]
  by_cases pos : xs.length > 0
  · rw [ite_eq_left pos,all_ok c _ _ _ bound,all_ok c _ _ _ bound]
    simp [DelegateSource.check,effect,play,pos]
  · rw [ite_eq_right pos,reject,play,c.insufficient]
    simp [DelegateSource.check,pos]
    <;> rfl

def raw (m : SoroM Nat) (st : State) := (ExceptT.run m).run st
def scope (p : Bytes) (ctx : List Val) :=
  enter "__check_auth" [.bytes "Bytes" p,.unit,.vector ctx]

theorem auth_ok (c : Laws h o) (f : Nat) (p : Bytes) (ctx : List Val)
    (hp : p.length = 32) (st : State) (bound : st.signers.length < 2^32) :
    raw (do scope p ctx
            play h (enterExport image auth [o.bytes p,2,o.context ctx]
              (budget f st.signers.length+22)) ()) st =
      raw (do entry___check_auth p () ctx; pure 2) st := by
  rw [auth_run _ _ _ (c.contextTag ctx),sized,play,c.width p hp,entry___check_auth,
    DelegateSource.check_eq]
  simp only [hp,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    show ctx.map (fun item => item) = ctx by simp,
    pure_bind,play,c.fetch,bind_assoc]
  let post := {st with
    entry := "__check_auth",scope := [.bytes "Bytes" p,.unit,.vector ctx],
    pending := [],active := if st.ancestors.isEmpty then [] else st.active}
  change raw (play h (remaining (budget f st.signers.length) (o.vector st.signers)
    (locals [o.bytes p,2,o.context ctx])) ()) post =
      raw (do DelegateSource.check st.signers; pure 2) post
  rw [passes_ok c _ _ _ bound]
end DelegateAgreement
