import GuardSource
import WasmGuard
import WasmTracked
import WasmHost

namespace GuardAgreement
open Soro Soro_IncrementWithPause GuardSource WasmExecution WasmGuard
open WasmExpr (pack U shortSymbol)
open WasmStorage (hasKey fetch put extend requests commit)
open WasmByteRequests (vectorFn)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def guardKey := shortSymbol "PAUSE"
def countKey := shortSymbol "COUNTER"
def method := shortSymbol "paused"
def module := image guardKey method 1 countKey 50 100
def spec := WasmHost.metadata (WasmHost.errors [("Paused".toUTF8.toList,1)] ++
  WasmHost.Entry.spec ⟨ctor,[],true,[("pause".toUTF8.toList,.address)],.done,.unit⟩ ++
  WasmHost.Entry.spec ⟨entry,[],true,[],.done,.result (.num (.slot 0))⟩)

inductive Cache where
  | initial
  | address (w : Nat)
  | count (v : Option U)
abbrev Machine := Runtime SoroM Cache
def classify : Cache → SoroM Nat
  | .count _ => throw .arithmetic
  | _ => throw .trap
def counted := requests countKey 50 100

structure Laws (h : Machine) (addr : Address → Nat) (empty : Nat)
    (typed : SoroM (Option U)) : Prop where
  tag : ∀ a, addr a &&& 255 = 77
  store : ∀ a, h.call put [guardKey,addr a,2] .initial = (do storeGuard a; pure (2,.initial))
  guardHas : h.call hasKey [guardKey,2] .initial =
    (do let old ← readGuard
        pure (old.isSome.toNat,match old with | none => .initial | some a => .address (addr a)))
  guardGet : ∀ a, h.call fetch [guardKey,2] (.address (addr a)) = pure (addr a,.initial)
  vector : h.call vectorFn [] .initial = pure (empty,.initial)
  call : ∀ a, h.call callFn [addr a,method,empty] .initial =
    (do let paused ← child a; pure (paused.toNat,.initial))
  fail : h.call WasmLimit.reject [WasmLimit.errorWord 1] .initial = throw (.contract .err_Paused)
  valid : words.read countCell = (do let old ← typed; pure (old.map fun x => (x.val : Int)))
  countHas : h.call hasKey [countKey,2] .initial =
    (do let old ← typed; pure (old.isSome.toNat,.count old))
  countGet : ∀ x : U, h.call fetch [countKey,2] (.count (some x)) = pure (pack x.val,.count none)
  write : ∀ n : Nat, n < 2^32 → h.call put [countKey,pack n,2] (.count none) =
    (do words.write countCell n; pure (2,.initial))
  renew : h.call extend [pack 50,pack 100] .initial = (do renewInstance 50 100; pure (2,.initial))

variable {typed : SoroM (Option U)}
theorem init_ok (c : Laws h addr empty typed) (a : Address) :
    playTracked h classify (invoke module ctor [addr a]) .initial =
      (do f___constructor a; pure 2) := by
  rw [module,init_run,ite_eq_left (c.tag a),playTracked,c.store]
  simp only [playTracked,storeGuard,f___constructor,bind_assoc,pure_bind]

def tail (old : Option Int) : SoroM Nat := do
  let x ← readM old (pure 0)
  let n ← checked 32 false (x+1)
  words.write countCell n
  renewInstance 50 100
  pure (pack n.toNat)

theorem bump_ok (c : Laws h addr empty typed) (x : U) :
    playTracked h classify (WasmStorage.afterGet countKey 50 100 (pack x.val)) (.count none) =
      tail (some x.val) := by
  rw [WasmStorage.checked_add _ _ _ _ x.isLt]
  by_cases ok : x.val+1 < 2^32
  · have valid : inRange 32 false ((x.val : Int)+1) = true := by simp [inRange]; omega
    rw [ite_eq_left ok,commit,playTracked,c.write _ ok]
    simp [tail,checked,readM,valid,playTracked,c.renew]
    <;> rw [show ((x.val : Int)+1).toNat = x.val+1 by omega]
  · have bad : inRange 32 false ((x.val : Int)+1) = false := by simp [inRange]; omega
    simp [ok,tail,checked,readM,bad,playTracked,classify]

theorem count_ok (c : Laws h addr empty typed) :
    playTracked h classify counted .initial = (words.read countCell >>= tail) := by
  rw [counted,requests,playTracked,c.countHas,c.valid]
  simp only [bind_assoc,pure_bind]
  apply congrArg (fun f => typed >>= f)
  funext old
  cases old with
  | none =>
    have zero : WasmStorage.arithmetic countKey 50 100 4 =
        WasmStorage.afterGet countKey 50 100 (pack (0 : U).val) := by
      unfold WasmStorage.afterGet
      rw [ite_eq_left (by decide)]
      rfl
    simp only [Option.isSome_none,Bool.toNat_false,Nat.zero_mod,↓reduceIte,zero,bump_ok c]
    rfl
  | some x =>
    simp only [Option.isSome_some,Bool.toNat_true,show ¬ 1 % 2^32 = 0 by decide,
      ↓reduceIte,playTracked,c.countGet,pure_bind,Option.map_some]
    exact bump_ok c x

def afterChild (paused : Bool) : SoroM Nat :=
  if paused then throw (.contract .err_Paused) else words.read countCell >>= tail

theorem query_ok (c : Laws h addr empty typed) (a : Address) :
    playTracked h classify (query method 1 (addr a) counted) .initial =
      (child a >>= afterChild) := by
  rw [query,playTracked,c.vector]
  simp only [pure_bind,playTracked,c.call,bind_assoc]
  apply congrArg (fun f => child a >>= f)
  funext paused
  cases paused with
  | false => exact count_ok c
  | true =>
    simp [decideReply,playTracked,c.fail,afterChild]

theorem increment_ok (c : Laws h addr empty typed) :
    playTracked h classify (invoke module entry []) .initial =
      (do let n ← f_increment; pure (pack n.toNat)) := by
  rw [module,execution,guarded,playTracked,c.guardHas]
  simp only [bind_assoc,pure_bind,f_increment]
  apply congrArg (fun f => readGuard >>= f)
  funext old
  cases old with
  | none => rfl
  | some a =>
    simp only [Option.isSome_some,Bool.toNat_true,show ¬ 1 % 2^32 = 0 by decide,
      ↓reduceIte,playTracked,c.guardGet,pure_bind,c.tag]
    rw [← show counted = requests countKey 50 100 by rfl,query_ok c]
    unfold afterChild tail
    simp [child,readM,words,countCell,check_map]
    <;> rfl
end GuardAgreement
