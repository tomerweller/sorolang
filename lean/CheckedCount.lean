import CountFrames
namespace CheckedCount
open WasmExecution WasmStorage CountFrames
open CheckedRole (ReadStage Helper dispatch localArgs)
open IndexedFrames (pair ttl)
open WasmExpr (pack U)
open WasmKeyMemory (Memory)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure Entry where
  read : CheckedRole.Entry
  fallback : Nat
  deriving DecidableEq

def reviewed : Entry := ⟨⟨"get_role_member_count",false,["role"],"$roles_sizes",1,
  "RoleAccountsCount",["role"],["role"],1537920,1555200,["role"]⟩,0⟩
abbrev Source (m : Type → Type) := CheckedRole.IndexedSource m String Int
variable {m : Type → Type} [Monad m] [LawfulMonad m]

def eval (s : Source m) (e : Entry) (r : String) : m Int := do
  return (← CheckedRole.eval s e.read r).getD e.fallback

def result (bad : m (Option U)) (n : Int) : m Nat := do
  return pack ((← CheckedRank.checked bad (some n)).getD 0).val

def bytes (mem : Memory) (ptr n : Nat) : WasmDecode.Bytes :=
  (List.range n).map fun i => mem (ptr+i)

theorem preserved {mem out : Memory} {ptr n start : Nat} (sep : ptr+n ≤ start)
    (keep : ∀ i, i < start → out i = mem i) : bytes out ptr n = bytes mem ptr n := by
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  exact keep _ (by omega)

def literal := "RoleAccountsCount".toUTF8.toList
def KeyReady (n : Nat) (text : WasmDecode.Bytes) (d : Helper) (ptr : Nat) (mem : Memory) :=
  CheckedRole.Valid d ∧ ptr+n ≤ d.ptr ∧ d.ptr+16 ≤ 65536 ∧ bytes mem ptr n = text
abbrev Ready := KeyReady 17 literal

abbrev Host := CheckedRank.Host
structure Laws (s : Source m) (h : Host m) (r : String) (role name vec : Nat)
    (bad : m (Option U)) : Prop where
  tag : IndexedFrames.symbol role
  bound : role < 2^64
  key : name < 2^64
  symbol : ∀ st mem p, p+17 ≤ 65536 → bytes mem p 17 = literal →
    h.call fromBytes [pack p,pack 17] (st,mem) = pure (name,st,mem)
  vector : ∀ st mem p, p+16 ≤ 65536 → WasmKeyMemory.slice mem p 2 = [name,role] →
    h.call WasmKeyMemory.fromMemory [pack p,pack 2] (st,mem) = pure (vec,st,mem)
  probe : ∀ mem, h.call hasKey [vec,1] (.probe,mem) =
    (do let b ← s.present 1 "RoleAccountsCount" r; pure (b.toNat,.read,mem))
  renew : ∀ mem, h.call ttl [vec,1,pack 1537920,pack 1555200] (.read,mem) =
    (do s.extend 1 "RoleAccountsCount" r 1537920 1555200; pure (2,.read,mem))
  read : ∀ mem, h.call hasKey [vec,1] (.read,mem) =
    (do let v ← CheckedRank.checked bad (← s.get 1 "RoleAccountsCount" r)
        pure (v.isSome.toNat,(v.map ReadStage.cached).getD .read,mem))
  fetch : ∀ v mem, h.call WasmStorage.fetch [vec,1] (.cached v,mem) =
    pure (pack v.val,.read,mem)

variable {s : Source m} {h : Host m} {r : String} {role name vec ptr : Nat}
  {bad : m (Option U)} {d : Helper} {mem : Memory}

theorem buildPair {n : Nat} {text : WasmDecode.Bytes} {h : Runtime m (σ × Memory)}
    (ok : KeyReady n text d ptr mem) (st : σ) (k : Nat → Trace)
    (keyBound : name < 2^64) (argBound : role < 2^64)
    (symbol : ptr+n ≤ 65536 → bytes mem ptr n = text →
      h.call fromBytes [pack ptr,pack n] (st,mem) = pure (name,st,mem))
    (vector : ∀ out p, p+16 ≤ 65536 → WasmKeyMemory.slice out p 2 = [name,role] →
      h.call WasmKeyMemory.fromMemory [pack p,pack 2] (st,out) = pure (vec,st,out)) :
    ∃ out, KeyReady n text d ptr out ∧ play (dispatch pair h d) (longKey ptr n role k) (st,mem) =
      play (dispatch pair h d) (k vec) (st,out) := by
  obtain ⟨valid,sep,bound,lit⟩ := ok
  have fits : ∀ i, i < 2 → localArgs [name,role] i < 2^64 := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact keyBound
    · exact argBound
  obtain ⟨out,exec,words,keep⟩ := WasmKeyMemory.checked valid _ mem fits
  have sym := symbol (by omega) lit
  change (dispatch pair h d).call fromBytes _ _ = _ at sym
  have call : (dispatch pair h d).call pair [name,role] (st,mem) = pure (vec,st,out) := by
    simp only [dispatch,↓reduceIte,exec]
    exact vector out _ bound words
  refine ⟨out,⟨valid,sep,bound,(preserved sep keep).trans lit⟩,?_⟩
  simp only [longKey,IndexedFrames.withKey,play,sym,pure_bind,call]

theorem build (c : Laws s h r role name vec bad) (ok : Ready d ptr mem)
    (st : ReadStage U) (k : Nat → Trace) :
    ∃ out, Ready d ptr out ∧ play (dispatch pair h d) (longKey ptr 17 role k) (st,mem) =
      play (dispatch pair h d) (k vec) (st,out) :=
  buildPair ok st k c.key c.bound (c.symbol st mem ptr) (c.vector st)

omit [LawfulMonad m] in
theorem hostCall (h : Runtime m (σ × Memory)) (d : Helper) (fn : WasmDecode.Import) (ne : fn ≠ pair) :
    (dispatch pair h d).call fn = h.call fn := by simp [dispatch,ne]

theorem final_ok (c : Laws s h r role name vec bad) (ok : Ready d ptr mem) :
    play (dispatch pair h d) (finish ptr role) (.read,mem) =
      (do let v ← s.get 1 "RoleAccountsCount" r; result bad (v.getD 0)) := by
  obtain ⟨out,_,built⟩ := build c ok .read fun k =>
    .request hasKey [k,1] fun b => if b%2^32 = 0 then .result 4 else
      .request fetch [k,1] fun w => if w%2^32 = 4 then .result w else .trap
  rw [finish,built]
  simp only [play,hostCall h d hasKey (by decide),c.read,bind_assoc,pure_bind]
  congr 1
  funext v
  cases v with
  | none =>
    simp [CheckedRank.checked,play,result,pack]
  | some n =>
    unfold result
    simp only [Option.getD_some]
    congr 1
    funext hit
    cases hit with
    | none =>
      simp [play,pack]
    | some x =>
      have tag : pack x.val % 2^32 = 4 := by unfold pack; omega
      simp [play,hostCall h d fetch (by decide),c.fetch,tag]

theorem agreement (c : Laws s h r role name vec bad) (ok : Ready d ptr mem) :
    play (dispatch pair h d) (count ptr role) (.probe,mem) =
      (do if ← s.present 1 "RoleAccountsCount" r then
            s.extend 1 "RoleAccountsCount" r 1537920 1555200
          let v ← s.get 1 "RoleAccountsCount" r
          result bad (v.getD 0)) := by
  let extend := fun v => Trace.request ttl [v,1,pack 1537920,pack 1555200] fun _ => finish ptr role
  obtain ⟨out,ready,built⟩ := build c ok .probe fun k =>
    .request hasKey [k,1] fun b => if b%2^32 = 0 then finish ptr role else longKey ptr 17 role extend
  unfold extend at built
  rw [count,built]
  simp only [play,hostCall h d hasKey (by decide),c.probe,bind_assoc,pure_bind]
  congr 1
  funext hit
  cases hit
  · simp [final_ok c ready]
  · obtain ⟨last,lastOk,again⟩ := build c ready .read extend
    unfold extend at again
    simp [again,play,hostCall h d ttl (by decide),c.renew,final_ok c lastOk]
end CheckedCount
