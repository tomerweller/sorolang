import CheckedSettlement
import examples.swap.swap
namespace SwapSource
open Soro Soro_Swap
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def reviewed : CheckedSettlement.Program :=
  ⟨[("TooLittleA",2),("TooLittleB",1)],
   [⟨"swap",["a","b","token_a","token_b","amount_a","min_b_for_a","amount_b","min_a_for_b"],
    [.minimum "amount_b" "min_b_for_a" "TooLittleB",.minimum "amount_a" "min_a_for_b" "TooLittleA",
     .scope "a" "token_a" "token_b" "amount_a" "min_b_for_a",
     .scope "b" "token_b" "token_a" "amount_b" "min_a_for_b",
     .invoke "settle" "token_a" "a" "b" "amount_a" "min_a_for_b",
     .invoke "settle" "token_b" "b" "a" "amount_b" "min_b_for_a"]⟩],
   [⟨"settle",["asset","seller","buyer","offered","due"],
    [⟨"Token.transfer","asset",.named "seller",.current,.named "offered"⟩,
     ⟨"Token.transfer","asset",.current,.named "buyer",.named "due"⟩,
     ⟨"Token.transfer","asset",.current,.named "seller",.sub "offered" "due"⟩]⟩]⟩

def enter (entry : String) (scope : List Val) : SoroM Unit :=
  modify fun s => {s with
    entry,scope,pending := [],active := if s.ancestors.isEmpty then [] else s.active}
def send (asset src dst : Address) (n : Int) : SoroM Unit := do
  ordinary (← dispatch "call:Token.transfer"
    [.text "Address" asset,.text "Address" src,.text "Address" dst,.number "i128" n]
    (fun st => st.hooks.call_Token_transfer st.toHostState asset src dst n))
def host : CheckedSettlement.Host SoroM where
  enter := enter
  current := do return (← get).self
  check := checked 128 true
  send fn a b c x := if fn == "Token.transfer" then send a b c x else throw .decode
  auth who := authorize who true
  fail n := match n with
    | 1 => throw (.contract .err_TooLittleB)
    | 2 => throw (.contract .err_TooLittleA)
    | _ => throw .decode
  invalid := throw .decode

abbrev Valid (x : Int) := inRange 128 true x = true
theorem agrees (hp : t = reviewed) (a b ta tb : Address) (x y z w : Int)
    (hx : Valid x) (hy : Valid y) (hz : Valid z) (hw : Valid w) :
    CheckedSettlement.invoke host t "swap" [a,b,ta,tb] [x,y,z,w] =
      entry_swap a b ta tb x y z w := by
  subst t
  unfold Valid at *
  simp [CheckedSettlement.invoke,CheckedSettlement.stmt,CheckedSettlement.transfer,
    CheckedSettlement.bindArgs,CheckedSettlement.party,CheckedSettlement.amount,
    CheckedSettlement.getArg,CheckedSettlement.args,host,reviewed,enter,send,entry_swap,
    List.lookup,f_swap,f_settle,hx,hy,hz,hw]
  by_cases lowB : z < y <;> by_cases lowA : x < w <;> simp [lowA,lowB] <;> rfl
end SwapSource
