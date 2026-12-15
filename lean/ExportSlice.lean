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

structure Directory where
  imports : List Import
  arities : List Nat
  exports : List Export
  bodies : List Bytes
  data : Bytes

def directory (metadata : Bytes) : Bytes → Option Directory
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
    let arities ← ids.mapM (fun i => types[i]?)
    let (cs,bs) ← readSection 10 bs
    let bodies ← vector chunk cs
    guard (bodies.length == ids.length)
    let (1::0::65::0::11::segment,bs) ← readSection 11 bs | none
    let (data,[]) ← chunk segment | none
    guard (data.length ≤ 65536 && bs == metadata)
    return ⟨imports,arities,exports,bodies,data⟩
  | _ => none

-- All source functions precede synthesized helpers. Compare the complete
-- public directory (including order and indices), not a subset of names.
def Directory.matchesInterface (d : Directory) (arities : List Nat)
    (entries : List (Bytes × Nat × Nat)) : Bool :=
  d.arities.take arities.length == arities &&
  entries.all (fun (_,i,n) => arities[i]? == some n) &&
  d.exports == entries.map (fun (name,i,_) => (name,d.imports.length+i))

def Directory.lookup (d : Directory) (i : Nat) : Option Leaf := do
  guard (d.imports.length ≤ i)
  let j := i - d.imports.length
  let arity ← d.arities[j]?
  let (n,code) ← declarations (← d.bodies[j]?)
  let ops ← instructions code.length code
  guard (ops.getLast? == some (11,0))
  return ⟨d.imports,arity,n,ops⟩

def read (name metadata bs : Bytes) : Option Leaf := do
  let d ← directory metadata bs
  d.lookup (← d.exports.lookup name)

def execute (bs name metadata : Bytes) (args : List Nat) : Trace := Id.run do
  let some leaf := read name metadata bs | return .invalid
  if args.length != leaf.arity then return .invalid
  let (11,0)::rev := leaf.code.2.reverse | return .invalid
  return run leaf.imports leaf.code.2.length rev.reverse [] (fun i => args[i]?.getD 0)
end ExportSlice
