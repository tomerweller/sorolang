import SetterFrames
import CheckedCount
namespace CheckedSetter
open WasmExecution WasmStorage SetterFrames
open WasmKeyMemory (Memory)
open CheckedRole (Helper dispatch localArgs)
open CheckedCount (bytes preserved)
open WasmExpr (pack)
open CountFrames (fromBytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Entry where
  gate : CheckedAdmin.Prefix
  field : String
  storage : Nat
  name : String
  index : String
  fallback : String
  old : String
  writeIndex : String
  value : String
  topic : String
  topicArg : String
  recordName : String
  first : String
  second : String
  before : String
  after : String
  deriving DecidableEq

def reviewed : Entry := ⟨AdminFrames.expected .setRole,"$roles_managers",1,"RoleAdmin",
  "role","","old","role","admin_role","role_admin_changed","role","AdminChange",
  "previous_admin_role","new_admin_role","old","admin_role"⟩

structure Source (m : Type → Type) where
  read : Nat → String → String → m (Option String)
  put : Nat → String → String → String → m Unit
  log : String → String → String → String → m Unit
  invalid : m Unit

variable {m : Type → Type} [Monad m] [LawfulMonad m]
def eval (s : Source m) (e : Entry) (r a : String) : m Unit := do
  if e.gate.params != [(e.index,"Symbol"),(e.value,"Symbol")] || e.writeIndex != e.index ||
      e.topicArg != e.index || e.before != e.old || e.after != e.value then return ← s.invalid
  let old := (← s.read e.storage e.name r).getD e.fallback
  s.put e.storage e.name r a
  s.log e.topic r old a

def marker (id : WasmDecode.Bytes) : WasmDecode.Import := ([],id,2)
def Ready (d : Data) (aux : Helper) (mem : Memory) :=
  CheckedRole.Valid aux ∧ aux.ptr+16 ≤ 65536 ∧
  d.topic+18 ≤ aux.ptr ∧ d.previous+19 ≤ aux.ptr ∧ d.next+14 ≤ aux.ptr ∧
  bytes mem d.topic 18 = "role_admin_changed".toUTF8.toList ∧
  bytes mem d.previous 19 = "previous_admin_role".toUTF8.toList ∧
  bytes mem d.next 14 = "new_admin_role".toUTF8.toList

abbrev Host (m : Type → Type) := Runtime m (Option String × Memory)
structure Objects where
  sym : String → Nat
  vec : List String → Nat
  map : List (String × String) → Nat

structure Laws (s : Source m) (h : Host m) (o : Objects) (r a : String) : Prop where
  tag : ∀ x, IndexedFrames.symbol (o.sym x)
  bound : o.sym r < 2^64
  blank : o.sym "" = 14
  pair : ∀ mem p, p+16 ≤ 65536 → WasmKeyMemory.slice mem p 2 = [key,o.sym r] →
    h.call WasmKeyMemory.fromMemory [pack p,pack 2] (none,mem) =
      pure (o.vec ["RoleAdmin",r],none,mem)
  read : ∀ mem, h.call hasKey [o.vec ["RoleAdmin",r],1] (none,mem) =
    (do let v ← s.read 1 "RoleAdmin" r; pure (v.isSome.toNat,v,mem))
  get : ∀ old mem, h.call fetch [o.vec ["RoleAdmin",r],1] (some old,mem) =
    pure (o.sym old,none,mem)
  put : ∀ mem, h.call write [o.vec ["RoleAdmin",r],o.sym a,1] (none,mem) =
    (do s.put 1 "RoleAdmin" r a; pure (2,none,mem))
  symbol : ∀ (x : String) mem p n, p+n ≤ 65536 → bytes mem p n = x.toUTF8.toList →
    h.call fromBytes [pack p,pack n] (none,mem) = pure (o.sym x,none,mem)
  empty : ∀ mem, h.call CheckedView.vector [] (none,mem) = pure (o.vec [],none,mem)
  push : ∀ xs x mem, h.call CheckedView.push [o.vec xs,o.sym x] (none,mem) =
    pure (o.vec (xs ++ [x]),none,mem)
  newMap : ∀ mem, h.call MemberFrames.newMap [] (none,mem) = pure (o.map [],none,mem)
  previous : ∀ old mem, h.call MemberFrames.insert
    [o.map [],o.sym "previous_admin_role",o.sym old] (none,mem) =
    pure (o.map [("previous_admin_role",old)],none,mem)
  next : ∀ old mem, h.call MemberFrames.insert
    [o.map [("previous_admin_role",old)],o.sym "new_admin_role",o.sym a] (none,mem) =
    pure (o.map [("new_admin_role",a),("previous_admin_role",old)],none,mem)
  log : ∀ old mem, h.call event [o.vec ["role_admin_changed",r],
      o.map [("new_admin_role",a),("previous_admin_role",old)]] (none,mem) =
    (do s.log "role_admin_changed" r old a; pure (2,none,mem))

variable {s : Source m} {h : Host m} {o : Objects} {r a : String}
  {d : Data} {aux : Helper} {mem : Memory} {id : WasmDecode.Bytes}

omit [LawfulMonad m] in
theorem build (c : Laws s h o r a) (ok : Ready d aux mem) (id : WasmDecode.Bytes) :
    ∃ out, Ready d aux out ∧ (dispatch (marker id) h aux).call (marker id)
      [key,o.sym r] (none,mem) = pure (o.vec ["RoleAdmin",r],none,out) := by
  obtain ⟨valid,bound,st,sp,sn,t,p,n⟩ := ok
  have fits : ∀ i, i < 2 → localArgs [key,o.sym r] i < 2^64 := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact show key < 2^64 by decide
    · exact c.bound
  obtain ⟨out,exec,words,keep⟩ := WasmKeyMemory.checked valid _ mem fits
  refine ⟨out,⟨valid,bound,st,sp,sn,(preserved st keep).trans t,
    (preserved sp keep).trans p,(preserved sn keep).trans n⟩,?_⟩
  simp only [dispatch,↓reduceIte,exec]
  exact c.pair out _ bound words

omit [LawfulMonad m] in
theorem hostCall (h : Host m) (aux : Helper) (id : WasmDecode.Bytes)
    (fn : WasmDecode.Import) (ne : fn.1 ≠ []) :
    (dispatch (marker id) h aux).call fn = h.call fn := by
  have diff : fn ≠ marker id := fun eq => ne (congrArg Prod.fst eq)
  simp [dispatch,diff]

theorem emit_ok (c : Laws s h o r a) (ok : Ready d aux mem) (old : String) :
    play (dispatch (marker id) h aux) (emitTrace d (o.sym r) (o.sym a) (o.sym old)) (none,mem) =
      (do s.log "role_admin_changed" r old a; pure 2) := by
  obtain ⟨_,bound,st,sp,sn,t,p,n⟩ := ok
  have topic := c.symbol "role_admin_changed" mem _ _ (by exact Nat.le_trans st (by omega)) t
  have prev := c.symbol "previous_admin_role" mem _ _ (by exact Nat.le_trans sp (by omega)) p
  have next := c.symbol "new_admin_role" mem _ _ (by exact Nat.le_trans sn (by omega)) n
  simp only [emitTrace,play,hostCall h aux id CheckedView.vector (by decide),
    hostCall h aux id CheckedView.push (by decide),hostCall h aux id fromBytes (by decide),
    hostCall h aux id MemberFrames.newMap (by decide),hostCall h aux id MemberFrames.insert (by decide),
    hostCall h aux id event (by decide),c.empty,c.push,c.newMap,c.previous,c.next,topic,prev,next,
    pure_bind,List.nil_append,List.cons_append,c.log,bind_assoc]

theorem save_ok (c : Laws s h o r a) (ok : Ready d aux mem) (old : String) :
    play (dispatch (marker id) h aux) (save (marker id) d (o.sym r) (o.sym a) (o.sym old)) (none,mem) =
      (do s.put 1 "RoleAdmin" r a; s.log "role_admin_changed" r old a; pure 2) := by
  obtain ⟨out,ready,built⟩ := build c ok id
  simp only [save,play,built,pure_bind,hostCall h aux id write (by decide),c.put,bind_assoc,
    emit_ok c ready]

theorem agreement (c : Laws s h o r a) (ok : Ready d aux mem) :
    play (dispatch (marker id) h aux) (requests (marker id) d (o.sym r) (o.sym a)) (none,mem) =
      (do eval s reviewed r a; pure 2) := by
  obtain ⟨out,ready,built⟩ := build c ok id
  simp only [requests,play,built,pure_bind,hostCall h aux id hasKey (by decide),c.read,bind_assoc]
  simp [eval,reviewed,AdminFrames.expected]
  apply congrArg (Bind.bind _)
  funext v
  cases v with
  | none =>
    have missing := save_ok (id := id) c ready ""
    rw [c.blank] at missing
    simp [missing]
  | some old =>
    have tag : ((if o.sym old &&& 255 = 14 then 0 else 1 : Nat) &&&
        (if o.sym old &&& 255 = 74 then 0 else 1 : Nat)) = 0 := by
      rcases c.tag old with eq|eq <;> rw [eq] <;> rfl
    simp [play,hostCall h aux id fetch (by decide),c.get,tag,save_ok c ready]
end CheckedSetter
