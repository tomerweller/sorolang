import WasmParity
import WasmHost
import CheckedSource
import examples.alloc.alloc

namespace ParityAgreement
open Soro Soro_Alloc WasmExecution WasmParity
open WasmExpr (pack U)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def spec := WasmHost.metadata (WasmHost.Entry.spec
  ⟨name,[],true,[("count".toUTF8.toList,.u32)],.done,.result (.num (.slot 0))⟩)

def reviewed : CheckedSource.Program :=
  ⟨[],[⟨"sum",true,["count"],true,[
    .bind "half" (.divConst (.localVar "count") 2),
    .ret (.ifEq (.localVar "count") (.lit 0) (.lit 0)
      (.ifEq (.mul (.localVar "half") (.lit 2)) (.localVar "count")
        (.mul (.localVar "half") (.sub (.localVar "count") (.lit 1)))
        (.mul (.localVar "half") (.localVar "count"))))]⟩],[]⟩

def enter (n : String) (args : List Int) : SoroM Unit := modify fun s => {s with
  entry := n, scope := args.map (.number "u32" ·), pending := [],
  active := if s.ancestors.isEmpty then [] else s.active}

def host : CheckedSource.Host SoroM where
  enter := enter
  guardArg x := do if !(inRange 32 false x) then throw .decode
  read _ := throw .decode
  write _ _ := throw .decode
  renew _ _ := throw .decode
  renewCell _ _ _ := throw .decode
  emit _ _ := throw .decode
  reject _ := throw .decode
  checked := checked 32 false
  trap := throw .trap
  invalid := throw .decode

theorem valid (x : Nat) (h : x < 2^32) : inRange 32 false x = true := by simp [inRange]; omega

theorem evaluate {m : Type → Type} [Monad m] [LawfulMonad m] (h : CheckedSource.Host m)
    (x : Int) : CheckedSource.invoke h reviewed "sum" [x] = (do
      h.guardArg x
      h.enter "sum" [x]
      let half ← h.checked (x.tdiv 2)
      let n ← (if x == 0 then pure 0 else do
        let twice ← h.checked (half*2)
        if twice == x then h.checked (half*(← h.checked (x-1))) else h.checked (half*x))
      pure (some n)) := by
  have lookup (v : Int) : [("half",v),("count",x)].lookup "count" = some x := rfl
  simp [CheckedSource.invoke,reviewed,CheckedSource.body,CheckedSource.eval,
    CheckedSource.expression,lookup,List.forM]

theorem agrees (hp : p = reviewed) (x : U) :
    CheckedSource.invoke host p "sum" [x.val] = (do return some (← entry_sum x.val)) := by
  rw [hp,evaluate]
  simp [host,enter,entry_sum,f_sum,Soro_Alloc.quotient,chooseM,valid _ x.isLt]

def answer (x : Nat) := if x = 0 then 0 else
  if x/2*2 = x then x/2*(x-1) else x/2*x

theorem small (x : Nat) (h : x < 2^32) : checked 32 false x = pure (x : Int) := by
  simp [checked,valid x h]

theorem result (x : Nat) (h : x < 2^32) : f_sum x = checked 32 false (answer x) := by
  have half : (x : Int).tdiv 2 = ↑(x/2) := rfl
  have twice : (↑(x/2) : Int)*2 = ↑(x/2*2) := by omega
  simp only [f_sum,Soro_Alloc.quotient,chooseM,show ((2 : Int) == 0) = false by decide,
    Bool.false_eq_true,↓reduceIte,pure_bind,bind_pure,half,small _ (by omega : x/2 < 2^32),
    twice,small _ (by omega : x/2*2 < 2^32),beq_iff_eq,answer]
  by_cases zero : x = 0
  · subst x; simp [checked,inRange]
  have dec : (x : Int)-1 = ↑(x-1) := by omega
  by_cases even : x/2*2 = x
  · simp only [zero,show (x : Int) ≠ 0 by omega,even,↓reduceIte,dec,
      small _ (by omega : x-1 < 2^32),pure_bind,Int.natCast_mul]
  · simp only [zero,show (x : Int) ≠ 0 by omega,Int.ofNat_inj,even,↓reduceIte]
    rw [Int.natCast_mul]

theorem target (x : Nat) : outcome x = WasmScale.checked (answer x) := by
  unfold outcome answer
  split
  · rfl
  split <;> rfl

def action (p : CheckedSource.Program) (x : U) : SoroM Int := do
  let some n ← CheckedSource.invoke host p "sum" [x.val] | throw .decode
  pure n

def frame (x : U) (s : State) := {s with
  entry := "sum", scope := [.number "u32" x.val], pending := [],
  active := if s.ancestors.isEmpty then [] else s.active}

def Matches (m : SoroM Int) (s t : State) : Trace → Prop
  | .trap => step m s = (.error .arithmetic,s)
  | .result w => ∃ n : Int, step m s = (.ok n,t) ∧ w = pack n.toNat
  | _ => False

theorem transfer (hp : p = reviewed) (x : U) (s : State) (fuel : Nat) :
    SoroM.attempted (action p x) s = [] ∧
    Matches (action p x) s (frame x s) (enterExport image name [pack x.val] (fuel+67)) := by
  rw [action,agrees hp,execution _ _ x.isLt,target,WasmScale.checked]
  simp only [entry_sum,valid _ x.isLt,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    bind_assoc,pure_bind,bind_pure,result _ x.isLt]
  split
  next ok =>
    rw [small _ ok]
    constructor
    · change s.trace.drop s.trace.length = []; simp
    · exact ⟨↑(answer x.val),rfl,by rw [Int.toNat_natCast]⟩
  next bad =>
    have invalid : inRange 32 false (answer x.val) = false := by simp [inRange]; omega
    simp only [checked,invalid,Bool.not_false,↓reduceIte]
    constructor
    · change s.trace.drop s.trace.length = []; simp
    · rfl
end ParityAgreement
