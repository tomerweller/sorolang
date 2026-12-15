import CheckedDispatch
import WasmWordDispatch
import WasmHost
import examples.cross_contract.contract_b

namespace WordCallAgreement
open Soro Soro_B WasmExecution
open WasmExpr (U pack)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def name := "add_with".toUTF8.toList
def sym := WasmExpr.shortSymbol "add"
def spec := WasmHost.metadata (WasmHost.Entry.spec
  ⟨name,[],true,[("contract".toUTF8.toList,.address),([120],.u32),([121],.u32)],
    .done,.result (.num (.slot 0))⟩)
def reviewed : CheckedDispatch.Entry :=
  ⟨"add_with",false,"contract",["x","y"],"Adder.add","contract",["x","y"]⟩

def enter (n : String) (args : List Val) : SoroM Unit := modify fun s => {s with
  entry := n, scope := args, pending := [], active := if s.ancestors.isEmpty then [] else s.active}

def child (a : Address) (x y : Int) : SoroM Int := do
  ordinary (← dispatch "call:Adder.add" [.text "Address" a,.number "u32" x,.number "u32" y]
    (fun s => s.hooks.call_Adder_add s.toHostState a x y))

def host : CheckedDispatch.Host SoroM where
  enter := enter
  call
    | "Adder.add", a, [x,y] => child a x y
    | _, _, _ => throw .decode
  invalid := throw .decode

def source (p : CheckedDispatch.Entry) (a : Address) (x y : U) :=
  CheckedDispatch.invoke host p "add_with" a [x.val,y.val]

theorem valid (x : U) : inRange 32 false x.val = true := by simp [inRange]; omega

theorem agrees (hp : p = reviewed) (a : Address) (x y : U) :
    source p a x y = entry_add_with a x.val y.val := by
  subst p
  simp only [source,CheckedDispatch.invoke,reviewed,List.all_cons,List.all_nil,valid,
    entry_add_with,f_add_with,bind_pure,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  rfl

structure Conditions (h : Runtime SoroM Unit) (a : Address) (x y : U)
    (w empty one two : Nat) (reply : SoroM U) : Prop where
  imports : WasmWordDispatch.Laws h sym w x.val y.val empty one two reply
  typed : child a x.val y.val = (do let z ← reply; pure (Int.ofNat z.val))

def target (m : WasmDecode.Module) (h : Runtime SoroM Unit) (a : Address)
    (x y : U) (w : Nat) : SoroM Nat := do
  enter "add_with" [.text "Address" a,.number "u32" x.val,.number "u32" y.val]
  play h (invoke m name [w,pack x.val,pack y.val]) ()

theorem transfer (hp : p = reviewed) (c : Conditions h a x y w empty one two reply) :
    target (WasmWordDispatch.image name sym) h a x y w =
      (do let z ← source p a x y; pure (pack z.toNat)) := by
  rw [target,WasmWordDispatch.agreement c.imports,agrees hp]
  have f : f_add_with a x.val y.val = child a x.val y.val := by
    simp [f_add_with,child]
  simp only [entry_add_with,valid,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    f,c.typed,bind_assoc,pure_bind,enter]
  rfl
end WordCallAgreement
