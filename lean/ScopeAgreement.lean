import ScopeSource
import WasmScope
import WasmHost

namespace ScopeAgreement
open Soro Soro_ContractA ScopeSource WasmScope WasmExecution
open WasmByteRequests (vectorFn pushFn)
open WasmDispatch (symbolFn callFn)
open WasmExpr (pack shortSymbol)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def name := "call_b".toUTF8.toList
def data := "authorized_fn_csub_invocationsauthorized_fn_b".toUTF8.toList
def spec := WasmHost.metadata (WasmHost.Entry.spec
  ⟨name,[],true,[("contract_b_address".toUTF8.toList,.address),
    ("contract_c_address".toUTF8.toList,.address)],.done,.unit⟩)

abbrev Machine := Runtime SoroM Unit
abbrev Encode := Val → Nat
def dest (c : Address) := Val.dict [(sym "contract",addr c)]
def named (c : Address) := Val.dict [(sym "contract",addr c),(sym "fn_name",sym "authorized_fn_c")]
def base (v : Val) := Val.dict [(sym "context",v)]
def leaf (v : Val) := Val.dict [(sym "context",v),(sym "sub_invocations",.vector [])]

structure Laws (h : Machine) (w : Encode) : Prop where
  tag : ∀ a, w (addr a) &&& 255 = 77
  current : h.call currentFn [] () = (do return (w (addr (← ScopeSource.current)),()))
  symbol : ∀ i (s : String), WasmMemory.slice data (pack i) (pack 15) = some s.toUTF8.toList →
    h.call symbolFn [pack i,pack 15] () = pure (w (sym s),())
  vector : h.call vectorFn [] () = pure (w (.vector []),())
  push : ∀ xs x, h.call pushFn [w (.vector xs),w x] () = pure (w (.vector (xs ++ [x])),())
  contract : w (sym "Contract") = shortSymbol "Contract"
  map : h.call mapFn [] () = pure (w (.dict []),())
  target : ∀ c, h.call putFn [w (.dict []),shortSymbol "contract",w (addr c)] () =
    pure (w (dest c),())
  method : ∀ c, h.call putFn [w (dest c),shortSymbol "fn_name",w (sym "authorized_fn_c")] () =
    pure (w (named c),())
  args : ∀ c a, h.call putFn [w (named c),shortSymbol "args",w (.vector [addr a])] () =
    pure (w (ctx c a),())
  context : ∀ v, h.call putFn [w (.dict []),shortSymbol "context",w v] () = pure (w (base v),())
  subs : ∀ v, h.call putFn [w (base v),w (sym "sub_invocations"),w (.vector [])] () =
    pure (w (leaf v),())
  grant : ∀ v, h.call grantFn [w (.vector (tree v))] () = (do authorizeCalls (tree v); pure (2,()))
  call : ∀ b a c, h.call callFn [w (addr b),w (sym "authorized_fn_b"),w (.vector [addr a,addr c])] () =
    (do child b a c; pure (2,()))

theorem context_ok (l : Laws h w) (c : Address) (k : Nat → Trace) :
    play h (context (w (addr c)) k) () =
      (do let a ← current; play h (k (w (ctx c a))) ()) := by
  have s := l.symbol 0 "authorized_fn_c" (by decide +kernel)
  simp only [context,play,l.map,l.target,s,l.method,l.vector,l.current,l.push,l.args,
    List.nil_append,bind_assoc,pure_bind]

theorem grant_ok (l : Laws h w) (v : Val) (next : Trace) :
    play h (grant (w v) next) () = (do authorizeCalls (tree v); play h next ()) := by
  have s := l.symbol 15 "sub_invocations" (by decide +kernel)
  have g := l.grant v
  unfold tree at g
  simp only [grant,play,l.vector,← l.contract,l.push,l.map,l.context,s,l.subs,
    List.cons_append,List.nil_append,pure_bind]
  unfold leaf
  rw [g]
  simp only [bind_assoc,pure_bind,tree]

theorem dispatch_ok (l : Laws h w) (b c : Address) :
    play h (WasmScope.dispatch (w (addr b)) (w (addr c))) () =
      (do child b (← current) c; pure 2) := by
  have s := l.symbol 30 "authorized_fn_b" (by decide +kernel)
  simp only [WasmScope.dispatch,play,s,l.vector,l.current,l.push,l.call,List.cons_append,
    List.nil_append,bind_assoc,pure_bind,↓reduceIte]

def action (h : Machine) (w : Encode) (m : WasmMemory.Image) (b c : Address) : SoroM Nat := do
  enter "call_b" [addr b,addr c]
  play h (invoke (WasmDispatch.module m name) name [w (addr b),w (addr c)]) ()

theorem agreement (l : Laws h w) (b c : Address) :
    action h w (image data) b c = (do entry_call_b b c; pure 2) := by
  simp only [action,execution,requests,l.tag,↓reduceIte,context_ok l,grant_ok l,dispatch_ok l]
  simp [entry_call_b,f_call_b,enter,current,child,addr,tree,ctx,sym,
    R_SubContractInvocation.toVal,R_ContractContext.toVal]
end ScopeAgreement
