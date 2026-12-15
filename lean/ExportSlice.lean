import WasmExecution

namespace ExportSlice
open WasmDecode WasmExecution

-- A leaf proof needs the actual import table and the selected body. Keep
-- sibling bodies length-delimited and opaque: this cannot justify local calls.
structure Leaf where
  imports : List Import
  arity : Nat
  code : Body
  deriving DecidableEq

def read (name metadata : Bytes) : Bytes → Option Leaf
  | 0::97::115::109::1::0::0::0::bs => do
    let (ts,bs) ← readSection 1 bs
    let types ← vector functionType ts
    let (is,bs) ← readSection 2 bs
    let imports ← (← vector imported is).mapM fun (m,f,i) => do
      return (m,f,← types[i]?)
    let (fs,bs) ← readSection 3 bs
    let ids ← vector u32 fs
    let ([1,0,1],bs) ← readSection 5 bs | none
    let (es,bs) ← readSection 7 bs
    let (count,es) ← u32 es
    guard (count > 0)
    let (exports,es) ← many exported (count-1) es
    let (mem,[2,0]) ← chunk es | none
    guard (mem == "memory".toUTF8.toList)
    let i ← exports.lookup name
    guard (imports.length ≤ i)
    let j := i - imports.length
    let arity ← types[← ids[j]?]?
    let (cs,bs) ← readSection 10 bs
    let bodies ← vector chunk cs
    guard (bodies.length == ids.length)
    let (n,code) ← declarations (← bodies[j]?)
    let ops ← instructions code.length code
    guard (ops.getLast? == some (11,0))
    let (1::0::65::0::11::segment,bs) ← readSection 11 bs | none
    let (data,[]) ← chunk segment | none
    guard (data.length ≤ 65536 && bs == metadata)
    return ⟨imports,arity,n,ops⟩
  | _ => none

def execute (bs name metadata : Bytes) (args : List Nat) : Trace := Id.run do
  let some leaf := read name metadata bs | return .invalid
  if args.length != leaf.arity then return .invalid
  let (11,0)::rev := leaf.code.2.reverse | return .invalid
  return run leaf.imports leaf.code.2.length rev.reverse [] (fun i => args[i]?.getD 0)
end ExportSlice
