import WasmMemory

namespace WasmMemory
open WasmDecode

def addressGuard (i : Nat) : WasmExpr.Ops :=
  [(32,i),(66,255),(131,0),(66,77),(82,0),(4,64),(0,0),(11,0)]

theorem address_guard (l : Locals) (i : Nat) (tail : WasmExpr.Ops) :
    block (addressGuard i ++ tail) [] l =
      if l i % 256 = 77 then block tail [] l else .trap := by
  change (if (if l i &&& 255 = 77 then 0 else 1 : Nat) = 0 then block tail [] l else .trap) = _
  rw [show l i &&& 255 = l i % 256 from Nat.and_two_pow_sub_one_eq_mod _ 8]
  split <;> rfl

def receipt : WasmExpr.Ops := [(34,2),(66,2),(82,0),(4,64),(0,0),(11,0),(32,2)]

theorem receipt_guard (l : Locals) (w : Nat) :
    block receipt [w] l =
      if w = 2 then .ok [w] (update l 2 w) else .trap := by
  change (if (if w = 2 then 0 else 1 : Nat) = 0 then
    Outcome.ok [update l 2 w 2] (update l 2 w) else .trap) = _
  split <;> rfl

structure Route where
  auth : Nat
  target : Nat
  method : Bytes
  arg : Nat
  deriving DecidableEq

def prefixOps := addressGuard 0 ++ addressGuard 1

def route (m : Image) : Option Route := do
  guard (m.locals == 1 && m.code.take prefixOps.length == prefixOps)
  let (32,a)::(16,auth)::(26,0)::(32,t)::(66,offset)::(66,n)::(16,sym)::
      (16,empty)::(32,x)::(16,push)::(16,call)::rest := m.code.drop prefixOps.length | none
  guard (a < 2 && t < 2 && x < 2 && rest == receipt ++ [(26,0),(66,2),(11,0)])
  guard (m.imports[auth]? == some ([97],[48],1) &&
    m.imports[sym]? == some ([98],[106],2) &&
    m.imports[empty]? == some ([118],[95],0) &&
    m.imports[push]? == some ([118],[54],2) &&
    m.imports[call]? == some ([100],[95],3))
  return ⟨a,t,← slice m.data offset n,x⟩

end WasmMemory
