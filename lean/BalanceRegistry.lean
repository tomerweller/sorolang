import ReceiveRuntime
import Nonnegative
namespace BalanceRegistry
open WasmExecution WasmDecode
open RegistryReceive (key read)
open IndexedFrames (pair ttl)
open CheckedView (const_run call)
open RankFrames (load Ends)
open SetterFrames (drop_run)
open WasmExpr (pack)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def controller : Import := ([],[82],1)
structure Image where
  shared : RemovalImage.Image
  body : Body
  get : Nat
  ext : Nat
def decode (idx : Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let s ← RemovalImage.decode bs md
  let g ← d.exports.lookup "get_compliance_address".toUTF8.toList
  let f ← d.lookup (d.imports.length+idx)
  guard (f.arity == 2)
  return ⟨{s with slots := s.slots.set g controller},f.code,g,d.imports.idxOf ttl⟩
def make (i : Image) : Ops := [(66,key),(32,0),(16,i.shared.p.pair)]
def renew (i : Image) := make i ++
  [(66,1),(66,pack 501120),(66,pack 518400),(16,i.ext),(26,0),(32,5)]
def fetch (i : Image) := make i ++ RequiredRead.ops i.shared.p.base read (renew i)
def ops (i : Image) : Ops := [(32,0),(16,i.get),(16,i.shared.q.auth),(26,0),(32,1)] ++
  (Nonnegative.compareOps 2 i.shared.q.cmp ++
    (Nonnegative.guardOps i.shared.p.abort 390 ++ fetch i))
def accepts (i : Image) :=
  let s := i.shared
  RemovalImage.linked s.slots s.p s.q && s.slots[i.get]? == some controller &&
    s.slots[i.ext]? == some ttl &&
    WasmKeyMemory.check s.pair.imports 2 s.pair.body == some s.pair.ptr &&
    i.body == (4,ops i ++ [(11,0)])
def trace (i : Image) (a w : Nat) :=
  run i.shared.slots 46 i.body.2.dropLast [] (CheckedRole.localArgs [a,w])
def stored (a : Nat) := Trace.request pair [key,a] fun k =>
  RequiredRead.requests read k fun addr => .request pair [key,a] fun u =>
    .request ttl [u,1,pack 501120,pack 518400] fun _ => .result addr
def requests (a w : Nat) := Trace.request controller [a] fun x =>
  .request CheckedAdmin.auth [x] fun _ => Nonnegative.test w 390 (stored a)
variable {i : Image}
theorem fetch_run (h : RemovalEffects.Linked i.shared.slots i.shared.p)
    (ext : i.shared.slots[i.ext]? = some ttl) (l : Locals) (f : Nat) :
    run i.shared.slots (f+29) (fetch i) [] l = stored (l 0) := by
  simp only [fetch,make,List.cons_append,List.nil_append]
  rw [const_run _ (f+28),load _ (f+27),call h.pair (f+26) _ _ _ rfl,stored]
  apply congrArg (Trace.request _ _)
  funext k
  rw [RequiredRead.runLinked h.base.base.2.2.1 h.base.base.2.2.2 h.base.abort _ _ _ _ (f+10)]
  unfold RequiredRead.requests
  apply congrArg (Trace.request _ _)
  funext flag
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext addr
  split
  · simp only [renew,make,List.cons_append,List.nil_append]
    rw [const_run _ (f+9),load _ (f+8),call h.pair (f+7) _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext u
    rw [const_run _ (f+6),const_run _ (f+5),const_run _ (f+4),call ext (f+3) _ _ _ rfl]
    rfl
  · rfl
theorem sound (ok : accepts i = true) (a w : Nat) :
    trace i a w = requests a w ∧ CheckedRole.Valid i.shared.pair := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨links,get⟩,ext⟩,valid⟩,body⟩ := ok
  obtain ⟨p,q⟩ := RemovalImage.links links
  refine ⟨?_,valid⟩
  simp only [trace,body,List.dropLast_concat]
  simp only [ops,List.cons_append,List.nil_append]
  rw [load _ 45,call get 44 _ _ _ rfl,requests]
  apply congrArg (Trace.request _ _)
  funext x
  rw [call q.auth 43 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext _
  rw [drop_run _ 42,load _ 41]
  apply Nonnegative.guard_run q.cmp p.base.abort 26
  intro k
  rw [Nat.add_comm 29 k,fetch_run p ext]
  rfl
theorem ends (ok : accepts i = true) (a w : Nat) : Ends (trace i a w) := by
  have done : Ends (stored a) := by
    refine .request fun _ _ => .request fun _ _ => ?_
    split
    · exact .request fun _ _ => .trap
    refine .request fun _ _ => ?_
    split
    · exact .request fun _ _ => .request fun _ _ => .result
    · exact .trap
  have denied : Ends (Nonnegative.denied 390) := .request fun _ _ => .trap
  rw [(sound ok a w).1]
  refine .request fun _ _ => .request fun _ _ => ?_
  unfold Nonnegative.test
  split
  · split <;> assumption
  · refine .request fun _ _ => ?_
    split <;> assumption
open RemovalRuntime
open WasmStorage (hasKey)
open MemberFrames (fail errorWord)
variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure Source (m : Type → Type) where
  control : m String
  auth : String → m Unit
  invalid : m String
  registry : m (Option String)
  missing : m String
  extend : m Unit
def lookup (s : Source m) : m String := do
  let x ← (match ← s.registry with | some x => pure x | none => s.missing)
  s.extend
  pure x
def eval (s : Source m) (n : Int) : m String := do
  s.auth (← s.control)
  if n ≥ 0 then lookup s else s.invalid
def dispatch (i : Image) (h : Host m) (g : Calls m) (ctl : Nat → m Nat) : Local m
  | ([],[82],1),[a] => ctl a
  | fn,args => base i.shared h g fn args
structure Laws (s : Source m) (h : Host m) (g : Calls m) (addr : String → Nat)
    (a k : Nat) : Prop where
  bound : a < 2^64
  auth : ∀ x, h.call CheckedAdmin.auth [addr x] .ready = (do s.auth x; pure (2,.ready))
  invalid : h.call fail [errorWord 390] .ready = (do let _ ← s.invalid; pure (2,.ready))
  build : g.vector [key,a] = pure k
  has : h.call hasKey [k,1] .ready = (do
    match ← s.registry with
    | none => pure (0,.ready)
    | some x => pure (1,.addr x))
  get : ∀ x, h.call WasmStorage.fetch [k,1] (.addr x) = pure (addr x,.ready)
  tag : ∀ x, addr x &&& 255 = 77
  missing : h.call fail [errorWord 396] .ready = (do let _ ← s.missing; pure (2,.ready))
  extend : h.call ttl [k,1,pack 501120,pack 518400] .ready = (do s.extend; pure (2,.ready))
variable {s : Source m} {h : Host m} {g : Calls m} {addr : String → Nat}
  {a k : Nat} {ctl : Nat → m Nat}
theorem lookup_eq (valid : CheckedRole.Valid i.shared.pair) (c : Laws s h g addr a k)
    (stop : ∀ f t : String → m Nat, (s.missing >>= f) = (s.missing >>= t)) :
    play (layer h (dispatch i h g ctl)) (stored a) .ready = (do return addr (← lookup s)) := by
  let f := dispatch i h g ctl
  have build : f pair [key,a] = pure k := by
    have bounds : ∀ j, j < 2 → CheckedRole.localArgs [key,a] j < 2^64 := by
      intro j hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · change key < 2^64
        decide
      · exact c.bound
    obtain ⟨_,exec,words,_⟩ := WasmKeyMemory.checked valid _ (fun _ => 0) bounds
    change keyCall h g i.shared.pair [key,a] = _
    simp only [keyCall,exec,List.length_cons,List.length_nil,true_and,↓reduceIte,words]
    exact c.build
  change play (layer h f) _ _ = _
  rw [stored,privateCall _ _ pair rfl,build,pure_bind,RequiredRead.requests,
    play,host _ _ hasKey (by decide)]
  simp only [RegistryReceive.read,c.has,lookup,bind_assoc]
  apply congrArg (Bind.bind _)
  funext v
  cases v with
  | none =>
    simp only [pure_bind,↓reduceIte,TransferBranches.abort,play,host h f fail (by decide),
      c.missing,bind_assoc]
    exact stop _ _
  | some x =>
    simp only [pure_bind,show (1:Nat)%2^32 ≠ 0 by decide,↓reduceIte,play,
      host h f WasmStorage.fetch (by decide),c.get,c.tag]
    have pairEq : (layer h f).call pair [key,a] .ready = pure (k,.ready) := by
      simp [layer,show pair.1 = [] from rfl,build]
    rw [pairEq,pure_bind]
    simp only [host h f ttl (by decide),c.extend,bind_assoc,pure_bind]
theorem agreement (ok : accepts i = true) (c : Laws s h g addr a k)
    (control : ctl a = (do return addr (← s.control))) (n : Int) (w : Nat)
    (rep : Nonnegative.Represents n w)
    (cmp : w &&& 64 ≠ 0 → ∃ r, h.call WideCompare.cmp [w,11] .ready = pure (r,.ready) ∧
      (signed64 r ≥ 0 ↔ n ≥ 0))
    (stop : ∀ f t : String → m Nat, (s.missing >>= f) = (s.missing >>= t))
    (halt : ∀ f t : String → m Nat, (s.invalid >>= f) = (s.invalid >>= t)) :
    play (layer h (dispatch i h g ctl)) (trace i a w) .ready = (do return addr (← eval s n)) := by
  let f := dispatch i h g ctl
  obtain ⟨eq,valid⟩ := sound ok a w
  change play (layer h f) _ _ = _
  rw [eq,requests,privateCall _ _ controller rfl,show f controller [a] = ctl a from rfl,control]
  simp only [eval,bind_assoc,pure_bind,play,host h f CheckedAdmin.auth (by decide),c.auth]
  have next := Nonnegative.agreement (layer h f) .ready n w 390 (stored a) rep cmp
  by_cases pos : n ≥ 0
  · simp only [next,pos,↓reduceIte,f,lookup_eq valid c stop]
  · have bad : play (layer h f) (Nonnegative.denied 390) .ready =
        (do return addr (← s.invalid)) := by
      simp only [Nonnegative.denied,play,host h f fail (by decide),c.invalid,bind_assoc,pure_bind]
      exact halt _ _
    simp only [next,pos,↓reduceIte,bad]
end BalanceRegistry
