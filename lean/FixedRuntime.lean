import FixedRead
namespace FixedRead
open WasmExecution WasmStorage
open WasmExpr (pack)
open WasmKeyMemory (Memory)
open CheckedRole (ReadStage Helper Valid dispatch localArgs)
open IndexedFrames (pair ttl withKey)
open CheckedCount (hostCall)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Value := List UInt8
abbrev Host (m : Type → Type) := Runtime m (ReadStage Value × Memory)
structure Source (m : Type → Type) where
  get : m (Option Value)
  reject : m Value
  extend : m Unit
  malformed : m Nat
variable {m : Type → Type} [Monad m] [LawfulMonad m]
def eval (s : Source m) (enc : Value → Nat) : m Nat := do
  match ← s.get with
  | none => return enc (← s.reject)
  | some w =>
    if w.length = 64 then s.extend; pure (enc w) else s.malformed

structure Laws (s : Source m) (h : Host m) (a vec : Nat) (enc : Value → Nat) : Prop where
  vector : ∀ st mem p, p+16 ≤ 65536 → WasmKeyMemory.slice mem p 2 = [key,pack a] →
    h.call WasmKeyMemory.fromMemory [pack p,pack 2] (st,mem) = pure (vec,st,mem)
  probe : ∀ mem, h.call hasKey [vec,1] (.probe,mem) =
    (do let v ← s.get; pure (v.isSome.toNat,(v.map ReadStage.cached).getD .read,mem))
  fail : ∀ mem, h.call MemberFrames.fail [MemberFrames.errorWord 3301] (.read,mem) =
    (do let _ ← s.reject; pure (2,.read,mem))
  fetch : ∀ w mem, h.call WasmStorage.fetch [vec,1] (.cached w,mem) = pure (enc w,.cached w,mem)
  length : ∀ w mem, h.call ManagerUpgrade.len [enc w] (.cached w,mem) =
    pure (pack w.length,.read,mem)
  trap : h.trap = s.malformed
  extend : ∀ mem, h.call ttl [vec,1,pack 501120,pack 518400] (.read,mem) =
    (do s.extend; pure (2,.read,mem))

variable {s : Source m} {h : Host m} {a vec : Nat} {enc : Value → Nat} {d : Helper}
omit [LawfulMonad m] in
theorem build (c : Laws s h a vec enc) (valid : Valid d) (bound : a < 2^32)
    (st : ReadStage Value) (mem : Memory) :
    ∃ out, (dispatch pair h d).call pair [key,pack a] (st,mem) = pure (vec,st,out) := by
  have fits : ∀ j, j < 2 → localArgs [key,pack a] j < 2^64 := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact show key < 2^64 by decide
    · change pack a < 2^64
      unfold pack
      omega
  obtain ⟨out,exec,words,_⟩ := WasmKeyMemory.checked valid _ mem fits
  have room : d.ptr + 16 ≤ 65536 := by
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
  simp only [dispatch,↓reduceIte,exec]
  exact c.vector st out d.ptr room words

theorem agreement (c : Laws s h a vec enc) (valid : Valid d) (bound : a < 2^32)
    (stop : ∀ f g : Value → m Nat, (s.reject >>= f) = (s.reject >>= g)) (mem : Memory) :
    play (dispatch pair h d) (requests a) (.probe,mem) = eval s enc := by
  obtain ⟨out,first⟩ := build c valid bound .probe mem
  simp only [requests,withKey,read,play,first,pure_bind,hostCall h d hasKey (by decide),
    c.probe,bind_assoc,eval]
  apply congrArg (Bind.bind _)
  funext hit
  cases hit with
  | none =>
    simp only [Option.isSome_none,Bool.toNat_false,Nat.zero_mod,↓reduceIte,Option.map_none,
      Option.getD_none,TransferBranches.abort,play,hostCall h d MemberFrames.fail (by decide),
      c.fail,bind_assoc,pure_bind]
    exact stop _ _
  | some w =>
    obtain ⟨_,again⟩ := build c valid bound .read out
    have size : pack w.length = pack 64 ↔ w.length = 64 := by unfold pack; omega
    have trap : (dispatch pair h d).trap = s.malformed := c.trap
    by_cases eq : w.length = 64 <;>
      simp [hostCall h d fetch (by decide),c.fetch,hostCall h d ManagerUpgrade.len (by decide),
        c.length,size,eq,play,again,hostCall h d ttl (by decide),c.extend,trap]
end FixedRead
