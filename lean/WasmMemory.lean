import WasmExpr

namespace WasmMemory
open WasmDecode

structure Image where
  imports : List WasmDecode.Import
  locals : Nat
  code : WasmExpr.Ops
  data : Bytes
  deriving DecidableEq

-- One page initialized by an active segment. Function indices in the
-- expected exports are relative to the first non-imported function.
def readModule (arities : List Nat) (exports : List (Bytes × Nat)) (metadata : Bytes) :
    Bytes → Option (List WasmDecode.Import × List Body × Bytes)
  | 0::97::115::109::1::0::0::0::bs => do
    let (ts,bs) ← readSection 1 bs
    let types ← vector functionType ts
    let (is,bs) ← readSection 2 bs
    let imports ← (← vector imported is).mapM fun (m,f,i) => do
      return (m,f,← types[i]?)
    let (fs,bs) ← readSection 3 bs
    let ids ← vector u32 fs
    guard (ids.map (fun i => types[i]?) == arities.map some)
    let ([1,0,1],bs) ← readSection 5 bs | none
    let (es,bs) ← readSection 7 bs
    let (count,es) ← u32 es
    guard (count == exports.length + 1)
    let es ← exports.foldlM (fun rest (name,i) => do
      let ((fn,j),rest) ← exported rest
      guard (fn == name && j == imports.length+i)
      pure rest) es
    let (mem,[2,0]) ← chunk es | none
    guard (mem == [109,101,109,111,114,121])
    let (cs,bs) ← readSection 10 bs
    let bodies ← vector body cs
    guard (bodies.length == arities.length)
    let (1::0::65::0::11::segment,bs) ← readSection 11 bs | none
    let (data,[]) ← chunk segment | none
    guard (data.length ≤ 65536 && bs == metadata)
    return (imports,bodies,data)
  | _ => none

def readArity (arity : Nat) (name metadata bs : Bytes) : Option Image := do
  let (imports,[(locals,code)],data) ← readModule [arity] [(name,0)] metadata bs | none
  return ⟨imports,locals,code,data⟩

abbrev read := readArity 1

-- The host sees initialized bytes and related logical objects. An untyped
-- word cannot be used where an object is required.
inductive Value where
  | word (w : Nat)
  | text (v : Bytes)
  | symbol (s : String)
  | strings (vs : List Bytes)
  deriving DecidableEq

structure Frame where
  stack : List Value := []
  locals : Nat → Option Value
  stored : Option (Nat × Value) := none
  logs : List (Bytes × String) := []

def slice (data : Bytes) (start size : Nat) : Option Bytes := do
  guard (start % 2^32 == 4 && size % 2^32 == 4)
  let i := start / 2^32
  let n := size / 2^32
  guard (i+n ≤ data.length)
  return (data.drop i).take n

def host (data : Bytes) (binding : WasmDecode.Import) (f : Frame) : Option Frame := do
  match binding,f.stack with
  | ([118],[95],0),s => return {f with stack := .strings [] :: s}
  | ([98],[105],2),.word n :: .word i :: s =>
    return {f with stack := .text (← slice data i n) :: s}
  | ([118],[54],2),.text v :: .strings xs :: s =>
    return {f with stack := .strings (xs ++ [v]) :: s}
  | ([120],[95],4),.word 4294967300 :: .word pos :: .word n :: .word i :: s =>
    let some (offset,.symbol v) := f.stored | none
    guard (pos == WasmExpr.pack offset && i / 2^32 + n / 2^32 ≤ offset)
    let msg ← slice data i n
    return {f with stack := .word 2 :: s, logs := f.logs ++ [(msg,v)]}
  | _,_ => none

def run (m : Image) : WasmExpr.Ops → Frame → Option (Value × List (Bytes × String))
  | [(11,0)],f => do
    let [v] := f.stack | none
    return (v,f.logs)
  | (32,i)::c,f => do
    run m c {f with stack := (← f.locals i) :: f.stack}
  | (33,i)::c,f => do
    let v::s := f.stack | none
    guard (i ≤ m.locals)
    run m c {f with stack := s, locals := fun j => if j == i then some v else f.locals j}
  | (65,n)::c,f | (66,n)::c,f => run m c {f with stack := .word n :: f.stack}
  | (55,0)::c,f => do
    let v :: .word pos :: s := f.stack | none
    guard (pos+8 ≤ 65536 && f.stored.isNone)
    run m c {f with stack := s, stored := some (pos,v)}
  | (16,j)::c,f => do run m c (← host m.data (← m.imports[j]?) f)
  | (26,0)::c,f => do
    let _::s := f.stack | none
    run m c {f with stack := s}
  | _,_ => none

def tagGuard (logging : Bool) : WasmExpr.Ops :=
  [(32,0),(66,255),(131,0)] ++
  (if logging then [(34,1),(66,14),(82,0),(32,1),(66,74),(82,0),(113,0)]
   else [(66,73),(82,0)]) ++ [(4,64),(0,0),(11,0)]

def accepts (logging : Bool) (w : Nat) :=
  if logging then w % 256 == 14 || w % 256 == 74 else w % 256 == 73

theorem guard_correct (logging : Bool) (l : Locals) :
    block (tagGuard logging) [] l =
      if accepts logging (l 0) then
        .ok [] (if logging then update l 1 (l 0 % 256) else l)
      else .trap := by
  have mask : l 0 &&& 255 = l 0 % 256 := Nat.and_two_pow_sub_one_eq_mod _ 8
  cases logging
  · change (if (if l 0 &&& 255 = 73 then 0 else 1 : Nat) = 0 then Outcome.ok [] l else .trap) = _
    rw [mask]
    by_cases h : l 0 % 256 = 73 <;> simp [accepts,h]
  · change (if ((if l 0 &&& 255 = 14 then 0 else 1 : Nat) &&&
          (if l 0 &&& 255 = 74 then 0 else 1 : Nat)) = 0
        then Outcome.ok [] (update l 1 (l 0 &&& 255)) else .trap) = _
    rw [mask]
    by_cases a : l 0 % 256 = 14 <;> by_cases b : l 0 % 256 = 74 <;>
      simp [accepts,a,b]

def execute (m : Image) (logging : Bool) (arg : Value) :=
  let guardOps := tagGuard logging
  if m.code.take guardOps.length == guardOps && (!logging || m.locals ≥ 1) then
    run m (m.code.drop guardOps.length) {locals := fun i => if i == 0 then some arg else none}
  else none

def stringPair (text : Bytes) : Image :=
  ⟨[([118],[95],0),([98],[105],2),([118],[54],2)],0,
   tagGuard false ++ [(16,0),(66,4),(66,WasmExpr.pack text.length),(16,1),
     (16,2),(32,0),(16,2),(11,0)], if text.isEmpty then [0] else text⟩

def diagnostic (text : Bytes) : Image :=
  let pos := (text.length + 7) / 8 * 8
  ⟨[([120],[95],4)],2,tagGuard true ++
    [(66,4),(66,WasmExpr.pack text.length),(32,0),(33,2),(65,pos),(32,2),(55,0),
     (66,WasmExpr.pack pos),(66,WasmExpr.pack 1),(16,0),(26,0),(66,2),(11,0)],
   text ++ List.replicate (pos + 8 - text.length) 255⟩

end WasmMemory
