import IndexedFrames

namespace CheckedRole
open WasmExecution WasmStorage IndexedFrames
open WasmKeyMemory (Memory)
open WasmExpr (pack shortSymbol)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Entry where
  name : String
  view : Bool
  parameter : List String
  field : String
  storage : Nat
  key : String
  probeIndex : List String
  renewIndex : List String
  threshold : Nat
  target : Nat
  readIndex : List String
  deriving DecidableEq

structure IndexedSource (m : Type → Type) (α β : Type) where
  enter : String → α → m Unit
  present : Nat → String → α → m Bool
  extend : Nat → String → α → Nat → Nat → m Unit
  get : Nat → String → α → m (Option β)
  invalid : m (Option β)

abbrev Source (m : Type → Type) := IndexedSource m String String

variable {m : Type → Type} [Monad m] [LawfulMonad m]

def eval (s : IndexedSource m α β) (e : Entry) (arg : α) : m (Option β) := do
  if e.probeIndex != e.parameter || e.renewIndex != e.parameter || e.readIndex != e.parameter then
    return ← s.invalid
  s.enter e.name arg
  if ← s.present e.storage e.key arg then
    s.extend e.storage e.key arg e.threshold e.target
  s.get e.storage e.key arg

def reviewed : Entry := ⟨"get_role_admin",false,["role"],"$roles_managers",1,"RoleAdmin",
  ["role"],["role"],1537920,1555200,["role"]⟩

-- The presence-only read and the subsequent typed read are distinct source
-- observations. Only the latter can supply a cached fetch.
inductive ReadStage (β : Type) where
  | probe
  | read
  | cached (v : β)

abbrev Stage := ReadStage String

abbrev Host (m : Type → Type) := Runtime m (Stage × Memory)

structure Helper where
  imports : List WasmDecode.Import
  body : WasmDecode.Body
  ptr : Nat

def Valid (d : Helper) := WasmKeyMemory.check d.imports 2 d.body = some d.ptr
def localArgs (args : List Nat) : WasmDecode.Locals := fun i => args[i]?.getD 0

def dispatch (marker : WasmDecode.Import) (h : Runtime m (σ × Memory)) (d : Helper) :
    Runtime m (σ × Memory) := { h with
  call := fun fn args state =>
    if fn = marker then
      match WasmKeyMemory.execute d.imports (localArgs args) d.body.2 [] state.2 with
      | .request op words mem => h.call op words (state.1,mem)
      | .trap => do return (← h.trap,state)
      | .invalid => do return (← h.invalid,state)
    else h.call fn args state }

def machine (h : Host m) (d : Helper) : Host m := dispatch pair h d

def key := shortSymbol "RoleAdmin"
structure Laws (s : Source m) (h : Host m) (enc vec : String → Nat) : Prop where
  tag : ∀ role, symbol (enc role)
  bound : ∀ role, enc role < 2^64
  vector : ∀ role st mem ptr, ptr+16 ≤ 65536 →
    WasmKeyMemory.slice mem ptr 2 = [key,enc role] →
    h.call WasmKeyMemory.fromMemory [pack ptr,pack 2] (st,mem) = pure (vec role,st,mem)
  probe : ∀ role mem, h.call hasKey [vec role,1] (.probe,mem) =
    (do let b ← s.present 1 "RoleAdmin" role; pure (b.toNat,.read,mem))
  renew : ∀ role mem, h.call ttl [vec role,1,pack 1537920,pack 1555200] (.read,mem) =
    (do s.extend 1 "RoleAdmin" role 1537920 1555200; pure (2,.read,mem))
  read : ∀ role mem, h.call hasKey [vec role,1] (.read,mem) =
    (do let v ← s.get 1 "RoleAdmin" role
        pure (v.isSome.toNat,(v.map ReadStage.cached).getD .read,mem))
  fetch : ∀ role v mem, h.call WasmStorage.fetch [vec role,1] (.cached v,mem) =
    pure (enc v,.read,mem)

variable {s : Source m} {h : Host m} {enc vec : String → Nat} {d : Helper}

omit [LawfulMonad m] in
theorem buildKey (c : Laws s h enc vec) (valid : Valid d) (role : String) (st : Stage) (mem : Memory) :
    ∃ out, (machine h d).call pair [key,enc role] (st,mem) = pure (vec role,st,out) := by
  have bound : ∀ i, i < 2 → localArgs [key,enc role] i < 2^64 := by
    intro i hi
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl|rfl
    · exact show key < 2^64 by decide
    · exact c.bound role
  obtain ⟨out,exec,words,_⟩ := WasmKeyMemory.checked valid _ mem bound
  have ok : d.ptr + 16 ≤ 65536 := by
    unfold Valid WasmKeyMemory.check at valid
    split at valid
    · dsimp only at valid
      split at valid
      · rename_i good
        cases valid
        exact good.2.1
      · contradiction
    · contradiction
  refine ⟨out,?_⟩
  simp only [machine,dispatch,↓reduceIte,exec]
  exact c.vector role st out d.ptr ok words

theorem read_ok (c : Laws s h enc vec) (valid : Valid d) (role : String) (mem : Memory) :
    play (machine h d) (readTrace key (enc role)) (.read,mem) =
      (do let v ← s.get 1 "RoleAdmin" role; pure ((v.map enc).getD 2)) := by
  obtain ⟨out,built⟩ := buildKey c valid role .read mem
  have get := c.read role out
  change (machine h d).call hasKey [vec role,1] (.read,out) = _ at get
  simp only [readTrace,withKey,play,built,pure_bind,get,bind_assoc]
  congr 1
  funext hit
  cases hit with
  | none => simp [play]
  | some v =>
    have fetched := c.fetch role v out
    change (machine h d).call fetch [vec role,1] (.cached v,out) = _ at fetched
    have tag : ((if enc v &&& 255 = 14 then 0 else 1 : Nat) &&&
        (if enc v &&& 255 = 74 then 0 else 1 : Nat)) = 0 := by
      rcases c.tag v with a|a <;> rw [a] <;> rfl
    simp only [pure_bind,Option.isSome_some,Bool.toNat_true,Option.map_some,Option.getD_some,
      show ¬ (1:Nat)%2^32 = 0 by decide,↓reduceIte,play,fetched,tag]

theorem agreement (c : Laws s h enc vec) (valid : Valid d) (role : String) (mem : Memory) :
    play (machine h d) (requests key (enc role) 1537920 1555200) (.probe,mem) =
      (do if ← s.present 1 "RoleAdmin" role then s.extend 1 "RoleAdmin" role 1537920 1555200
          let v ← s.get 1 "RoleAdmin" role
          pure ((v.map enc).getD 2)) := by
  obtain ⟨out,built⟩ := buildKey c valid role .probe mem
  have probe := c.probe role out
  change (machine h d).call hasKey [vec role,1] (.probe,out) = _ at probe
  simp only [requests,withKey,play,built,pure_bind,probe,bind_assoc]
  congr 1
  funext hit
  cases hit
  · simp [read_ok c valid]
  · obtain ⟨last,built'⟩ := buildKey c valid role .read out
    have renew := c.renew role last
    change (machine h d).call ttl [vec role,1,pack 1537920,pack 1555200] (.read,last) = _ at renew
    simp [play,built',renew,read_ok c valid]
end CheckedRole
