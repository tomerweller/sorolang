import WasmMemoryCall

namespace WasmMemory
open WasmDecode

-- Symbolic evaluation of the values passed to authorize_as_curr_contract
-- and call. Keep the current address distinct from both input addresses.
inductive Item where
  | word (n : Nat)
  | arg (i : Nat)
  | self
  | symbol (bytes : Bytes)
  | vector
  | push (xs v : Item)
  | record
  | put (fields key value : Item)
  | unit
  deriving DecidableEq

structure ScopedCall where
  grant : Item
  target : Item
  method : Item
  args : Item
  deriving DecidableEq

structure Eval where
  stack : List Item := []
  ctx : Option Item := none
  grant : Option Item := none

def applyHost (data : Bytes) (binding : WasmDecode.Import) (f : Eval) : Option Eval := do
  match binding,f.stack with
  | ([109],[95],0),s => return {f with stack := .record :: s}
  | ([109],[48],3),v::k::fields::s =>
    return {f with stack := .put fields k v :: s}
  | ([98],[106],2),.word n::.word pos::s =>
    return {f with stack := .symbol (← slice data pos n) :: s}
  | ([118],[95],0),s => return {f with stack := .vector :: s}
  | ([118],[54],2),v::xs::s => return {f with stack := .push xs v :: s}
  | ([120],[55],0),s => return {f with stack := .self :: s}
  | ([97],[51],1),[g] =>
    guard f.grant.isNone
    return {f with grant := some g,stack := [.unit]}
  | _,_ => none

def evalScope (m : Image) : WasmExpr.Ops → Eval → Option ScopedCall
  | (66,n)::rest,f => evalScope m rest {f with stack := .word n :: f.stack}
  | (32,i)::rest,f => do
    guard (i ≤ 2)
    let v ← if i == 2 then f.ctx else some (.arg i)
    evalScope m rest {f with stack := v :: f.stack}
  | (33,2)::rest,f => do
    let v::s := f.stack | none
    evalScope m rest {f with stack := s, ctx := some v}
  | (26,0)::rest,f => do
    let .unit::s := f.stack | none
    evalScope m rest {f with stack := s}
  | (16,i)::rest,f => do
    let binding ← m.imports[i]?
    if binding == ([100],[95],3) then
      guard (rest == receiptAt 3 ++ [(26,0),(66,2),(11,0)])
      let [args,method,target] := f.stack | none
      return ⟨← f.grant,target,method,args⟩
    evalScope m rest (← applyHost m.data binding f)
  | _,_ => none

def scopedCall (m : Image) : Option ScopedCall := do
  guard (m.locals == 2 && m.code.take prefixOps.length == prefixOps)
  evalScope m (m.code.drop prefixOps.length) {}

def expected (to child : Nat) (method nested : String) : ScopedCall :=
  let key := fun s => Item.word (WasmExpr.shortSymbol s)
  let ctx := Item.put .record (key "contract") (.arg child)
  let ctx := ctx.put (key "fn_name") (.symbol nested.toUTF8.toList)
  let ctx := ctx.put (key "args") (.push .vector .self)
  let grant := Item.put .record (key "context") ctx
  let grant := grant.put (.symbol "sub_invocations".toUTF8.toList) .vector
  ⟨.push .vector (.push (.push .vector (key "Contract")) grant),.arg to,
    .symbol method.toUTF8.toList,.push (.push .vector .self) (.arg child)⟩

-- Extract both destinations from the request, then validate the complete
-- grant tree, including the second occurrence of the child in the call.
def destinations (r : ScopedCall) (method nested : String) : Option (Nat × Nat) := do
  let .arg dest := r.target | none
  let .push _ (.arg child) := r.args | none
  guard (dest < 2 && child < 2 && r == expected dest child method nested)
  return (dest,child)

end WasmMemory
