import RankFrames
namespace CheckedRank
open WasmExecution RankFrames WasmStorage
open CheckedRole (Helper ReadStage localArgs)
open WasmKeyMemory (Memory)
open WasmExpr (pack U)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

abbrev Entry := CheckedRole.Entry
def reviewed : Entry := ⟨"has_role",false,["account","role"],"$roles_ranks",1,"HasRole",
  ["account","role"],["account","role"],1537920,1555200,["account","role"]⟩
abbrev Source (m : Type → Type) := CheckedRole.IndexedSource m (String × String) Int
abbrev Host (m : Type → Type) := Runtime m (ReadStage U × Memory)
structure Objects where
  addr : String → Nat
  sym : String → Nat
  vec : List Nat → Nat

def words (o : Objects) (a r : String) := [key,o.addr a,o.sym r]

variable {m : Type → Type} [Monad m] [LawfulMonad m]
-- Validate at the ABI boundary, including when the unlinked source model
-- supplies an arbitrary mathematical integer instead of a decoded cell.
def checked (bad : m (Option U)) : Option Int → m (Option U)
  | none => pure none
  | some n => if hn : 0 ≤ n ∧ n.toNat < 2^32 then pure (some ⟨n.toNat,hn.2⟩) else bad

def encode (v : Option U) := (v.map (fun x => pack x.val)).getD 2

omit [LawfulMonad m] in
theorem typed (bad : m (Option U)) (n : Int) (ok : 0 ≤ n ∧ n < 2^32) :
    checked bad (some n) = pure (some ⟨n.toNat,by omega⟩) := by
  rw [checked,dite_eq_left (by omega)]

theorem present_not_void (n : U) : encode (some n) ≠ encode none := by
  change pack n.val ≠ 2
  unfold pack
  omega

def machine (h : Host m) (d : Option Helper) : Host m :=
  match d with
  | none => h
  | some aux => CheckedRole.dispatch triple h aux

def Valid : Builder → Option Helper → Prop
  | .pushes .., none => True
  | .localKey _, some d => WasmKeyMemory.check d.imports 3 d.body = some d.ptr
  | _,_ => False

structure Laws (s : Source m) (h : Host m) (o : Objects) (a r : String)
    (bad : m (Option U)) : Prop where
  address : o.addr a &&& 255 = 77 ∧ o.addr a < 2^64
  symbol : IndexedFrames.symbol (o.sym r) ∧ o.sym r < 2^64
  empty : ∀ st mem, h.call CheckedView.vector [] (st,mem) = pure (o.vec [],st,mem)
  push : ∀ xs x st mem, h.call CheckedView.push [o.vec xs,x] (st,mem) =
    pure (o.vec (xs ++ [x]),st,mem)
  vector : ∀ st mem ptr, ptr+24 ≤ 65536 →
    WasmKeyMemory.slice mem ptr 3 = words o a r →
    h.call WasmKeyMemory.fromMemory [pack ptr,pack 3] (st,mem) =
      pure (o.vec (words o a r),st,mem)
  probe : ∀ mem, h.call hasKey [o.vec (words o a r),1] (.probe,mem) =
    (do let b ← s.present 1 "HasRole" (a,r); pure (b.toNat,.read,mem))
  renew : ∀ mem, h.call IndexedFrames.ttl
    [o.vec (words o a r),1,pack 1537920,pack 1555200] (.read,mem) =
      (do s.extend 1 "HasRole" (a,r) 1537920 1555200; pure (2,.read,mem))
  -- The final read is typed, but need not equal the initial presence test.
  read : ∀ mem, h.call hasKey [o.vec (words o a r),1] (.read,mem) =
    (do let v ← checked bad (← s.get 1 "HasRole" (a,r))
        pure (v.isSome.toNat,(v.map ReadStage.cached).getD .read,mem))
  fetch : ∀ v mem, h.call WasmStorage.fetch [o.vec (words o a r),1] (.cached v,mem) =
    pure (pack v.val,.read,mem)

variable {s : Source m} {h : Host m} {o : Objects} {b : Builder} {d : Option Helper}
variable {a r : String} {bad : m (Option U)}

theorem buildKey (c : Laws s h o a r bad) (valid : Valid b d) (st : ReadStage U)
    (mem : Memory) (k : Nat → Trace) :
    ∃ out, play (machine h d) (withKey b (o.addr a) (o.sym r) k) (st,mem) =
      play (machine h d) (k (o.vec (words o a r))) (st,out) := by
  cases b <;> cases d
  · exact ⟨mem,by simp [machine,withKey,play,c.empty,c.push,words]⟩
  · exact False.elim valid
  · exact False.elim valid
  rename_i idx aux
  have bound : ∀ i, i < 3 → localArgs (words o a r) i < 2^64 := by
    intro i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl|rfl|rfl
    · exact show key < 2^64 by decide
    · exact c.address.2
    · exact c.symbol.2
  change WasmKeyMemory.check aux.imports 3 aux.body = some aux.ptr at valid
  obtain ⟨out,exec,slice,_⟩ := WasmKeyMemory.checked valid _ mem bound
  have ok : aux.ptr + 24 ≤ 65536 := by
    unfold WasmKeyMemory.check at valid
    split at valid
    · dsimp only at valid
      split at valid
      · rename_i good
        cases valid
        exact good.2.1
      · contradiction
    · contradiction
  have call : (machine h (some aux)).call triple (words o a r) (st,mem) =
      pure (o.vec (words o a r),st,out) := by
    simp only [machine,CheckedRole.dispatch,↓reduceIte,exec]
    exact c.vector st out aux.ptr ok slice
  unfold words at call
  exact ⟨out,by simp only [withKey,play,call,pure_bind,words]⟩

omit [LawfulMonad m] in
theorem hostCall (h : Host m) (d : Option Helper) (fn : WasmDecode.Import) (ne : fn ≠ triple) :
    (machine h d).call fn = h.call fn := by
  cases d <;> simp [machine,CheckedRole.dispatch,ne]

theorem read_ok (c : Laws s h o a r bad) (valid : Valid b d) (mem : Memory) :
    play (machine h d) (readTrace b (o.addr a) (o.sym r)) (.read,mem) =
      (do let v ← checked bad (← s.get 1 "HasRole" (a,r)); pure (encode v)) := by
  unfold readTrace
  obtain ⟨out,built⟩ := buildKey c valid .read mem (fun k =>
    .request hasKey [k,1] fun hit => if hit % 2^32 = 0 then .result 2 else
      .request fetch [k,1] fun w => if w % 2^32 = 4 then .result w else .trap)
  rw [built]
  simp only [play,hostCall h d hasKey (by decide),c.read,bind_assoc,pure_bind]
  iterate 2 (congr 1; funext hit)
  cases hit with
  | none => simp [play,encode]
  | some v =>
    have tag : pack v.val % 2^32 = 4 := by unfold pack; omega
    simp [play,hostCall h d fetch (by decide),c.fetch,tag,encode]

theorem agreement (c : Laws s h o a r bad) (valid : Valid b d) (mem : Memory) :
    play (machine h d) (requests b (o.addr a) (o.sym r)) (.probe,mem) =
      (do if ← s.present 1 "HasRole" (a,r) then s.extend 1 "HasRole" (a,r) 1537920 1555200
          let v ← checked bad (← s.get 1 "HasRole" (a,r))
          pure (encode v)) := by
  let final := readTrace b (o.addr a) (o.sym r)
  let extend := fun v => Trace.request IndexedFrames.ttl [v,1,pack 1537920,pack 1555200] fun _ => final
  obtain ⟨out,built⟩ := buildKey c valid .probe mem (fun k =>
    .request hasKey [k,1] fun hit => if hit%2^32 = 0 then final else
      withKey b (o.addr a) (o.sym r) extend)
  unfold requests
  unfold extend final at built
  rw [built]
  simp only [play,hostCall h d hasKey (by decide),c.probe,bind_assoc,pure_bind]
  congr 1
  funext hit
  cases hit
  · simp [read_ok c valid]
  · obtain ⟨last,again⟩ := buildKey c valid .read out extend
    unfold extend final at again
    simp [again,play,hostCall h d IndexedFrames.ttl (by decide),c.renew,read_ok c valid]
end CheckedRank
