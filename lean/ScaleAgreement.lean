import WasmScale
import WasmHost
import CheckedSource
import examples.math.math

namespace ScaleAgreement
open Soro Soro_Math WasmExecution
open WasmExpr (pack U)
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def name := "sum".toUTF8.toList
def spec := WasmHost.metadata (WasmHost.Entry.spec
  ⟨name,[],true,[([97],.u32),([98],.u32)],.done,.result (.num (.slot 0))⟩)
def reviewed : CheckedSource.Program :=
  ⟨[],[⟨"sum",true,["a","b"],true,
    [.bind "total" (.add (.localVar "a") (.call "double" (.localVar "b"))),
     .ret (.localVar "total")]⟩],
    [⟨"double",true,["n"],true,[.ret (.mul (.localVar "n") (.lit 2))]⟩]⟩

def host : CheckedSource.Host SoroM where
  enter n args := modify fun s => {s with
    entry := n, scope := args.map (.number "u32" ·), pending := [],
    active := if s.ancestors.isEmpty then [] else s.active}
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

def action (p : CheckedSource.Program) (a b : U) : SoroM Int := do
  let some n ← CheckedSource.invoke host p "sum" [a.val,b.val] | throw .decode
  pure n

theorem valid (a : U) : inRange 32 false a.val = true := by simp [inRange]; omega

theorem evaluate {m : Type → Type} [Monad m] [LawfulMonad m] (h : CheckedSource.Host m)
    (a b : Int) : CheckedSource.invoke h reviewed "sum" [a,b] = (do
      h.guardArg a
      h.guardArg b
      h.enter "sum" [a,b]
      let y ← h.checked (b*2)
      return some (← h.checked (a+y))) := by
  have arg : [("a",a),("b",b)].lookup "b" = some b := rfl
  simp [CheckedSource.invoke,reviewed,CheckedSource.body,CheckedSource.eval,
    CheckedSource.expression,CheckedSource.localCall,arg,bind_assoc,List.forM]

theorem agrees (hp : p = reviewed) (a b : U) : action p a b = entry_sum a.val b.val := by
  rw [action,hp,evaluate]
  simp only [host,entry_sum,f_sum,f_double,valid,bind_assoc,pure_bind,bind_pure,
    Bool.not_true,Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil]

def frame (a b : U) (s : State) := {s with
  entry := "sum", scope := [.number "u32" a.val,.number "u32" b.val], pending := [],
  active := if s.ancestors.isEmpty then [] else s.active}

def Matches (m : SoroM Int) (s t : State) : Trace → Prop
  | .trap => step m s = (.error .arithmetic,s)
  | .result w => ∃ n : Int, step m s = (.ok n,t) ∧ w = pack n.toNat
  | _ => False

theorem arithmetic (n : Nat) :
    checked 32 false n = (if n < 2^32 then pure (n : Int) else throw .arithmetic) := by
  by_cases ok : n < 2^32
  · have h : inRange 32 false n = true := by simp [inRange]; omega
    simp [checked,ok,h]
  · have h : inRange 32 false n = false := by simp [inRange]; omega
    simp [checked,ok,h]

theorem transfer (hp : p = reviewed) (a b : U) (s : State) (fuel : Nat) :
    SoroM.attempted (action p a b) s = [] ∧
    Matches (action p a b) s (frame a b s)
      (enterExport (WasmScale.image name (2 : U).val) name [pack a.val,pack b.val] (fuel+32)) := by
  rw [agrees hp,WasmScale.execution name fuel a b (2 : U)]
  have twice : (b.val : Int)*2 = ↑(b.val*2) := by omega
  have plus : (a.val : Int)+↑(b.val*2) = ↑(a.val+b.val*2) := by omega
  simp only [entry_sum,valid,Bool.not_true,Bool.false_eq_true,↓reduceIte,f_sum,f_double,
    twice,arithmetic,bind_pure,WasmScale.sum,show (2 : U).val = 2 by rfl]
  split
  · simp only [pure_bind,plus,arithmetic,WasmScale.checked]
    split
    · constructor
      · change s.trace.drop s.trace.length = []; simp
      · exact ⟨↑(a.val+b.val*2),rfl,by rw [Int.toNat_natCast]⟩
    · constructor
      · change s.trace.drop s.trace.length = []; simp
      · rfl
  · constructor
    · change s.trace.drop s.trace.length = []; simp
    · rfl
end ScaleAgreement
