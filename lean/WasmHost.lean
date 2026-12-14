import WasmExpr

/- Protocol 30. The finite import table below is
   independent of the Rust compiler's ABI bindings. Vector construction
   is pure in this model (sufficient host resources). -/
namespace WasmHost
open WasmExpr

inductive Import where
  | auth | scoped | write | remove | extend | instanceTTL | event | upgrade
  | empty | append | has | get | invoke | length | fail
  deriving DecidableEq

def signature : Import → UInt8 × UInt8 × Nat
  | .auth        => (97,48,1)
  | .scoped      => (97,95,2)
  | .write       => (108,95,3)
  | .remove      => (108,50,2)
  | .extend      => (108,55,4)
  | .instanceTTL => (108,56,2)
  | .event       => (120,49,2)
  | .upgrade     => (108,54,1)
  | .empty       => (118,95,0)
  | .append      => (118,54,2)
  | .has         => (108,48,2)
  | .get         => (108,49,2)
  | .invoke      => (100,95,3)
  | .length      => (98,56,1)
  | .fail        => (120,53,1)

def arity (h : Import) := (signature h).2.2

def symbol (s : String) : Nat :=
  let digit (c : Char) :=
    let n := c.toNat
    if n = 95 then 1 else if n ≤ 57 then n - 48 + 2
    else if n ≤ 90 then n - 65 + 12 else n - 97 + 38
  s.toList.foldl (fun a c => a * 64 + digit c) 0 * 256 + 14

inductive Atom where
  | principal | argument | word (n : Nat) | slot (i : Nat)
  deriving DecidableEq

inductive Arg where
  | scalar (v : Atom)
  | vector (vs : List Atom)
  deriving DecidableEq

inductive Num where
  | slot (i : Nat)
  | lit (n : U)
  deriving DecidableEq

structure Cell where
  key : String
  durability : Nat
  indexed : Bool
  deriving DecidableEq

inductive Instr where
  | load (v : Atom)
  | save (i : Nat)
  | tee (i : Nat)
  | helperCall (index : Nat)
  | localCall (index : Nat)
  | readBlock (i : Nat) (k : Cell) (fallback : Num)
  | unpack
  | arithmetic (op : Op) (i : Nat)
  | call (h : Import)
  | drop
  | checkAddress | checkLength | checkU32 | ifPresent | otherwise | endIf
  | guard (cmp : Cmp) (failure : Option Nat)

inductive Request where
  | host (h : Import) (args : List Arg)
  | guard (cmp : Cmp) (failure : Option Nat) (a b : Atom)

def vector (xs : List Atom) : List Instr :=
  .call .empty :: xs.flatMap (fun x => [.load x, .call .append])

def argument : Arg → List Instr
  | .scalar v => [.load v]
  | .vector vs => vector vs

def emitRequest : Request → List Instr
  | .host h args => args.flatMap argument ++ [.call h, .drop]
  | .guard cmp err a b => [.load a, .load b, .guard cmp err]

-- Independently run the operand stack up to each effectful import. The
-- return word of these imports is discarded, never fed to another call.
def trace : List Instr → List Arg → Option (List Request)
  | [], [] => some []
  | .load a :: c, s => trace c (.scalar a :: s)
  | .call .empty :: c, s => trace c (.vector [] :: s)
  | .call .append :: c, .scalar v :: .vector vs :: s => trace c (.vector (vs ++ [v]) :: s)
  | .call h :: .drop :: c, s =>
    if h = .empty ∨ h = .append ∨ s.length < arity h then none
    else (.host h (s.take (arity h)).reverse :: ·) <$> trace c (s.drop (arity h))
  | .guard cmp err :: c, .scalar b :: .scalar a :: s =>
    (.guard cmp err a b :: ·) <$> trace c s
  | _, _ => none

inductive Value where
  | who | hash | num (n : Num) | sym (s : String)
  deriving DecidableEq

def Num.atom : Num → Atom
  | .slot i => .slot i
  | .lit n => .word (pack n.val)

def Value.atom : Value → Atom
  | .who => .principal
  | .hash => .argument
  | .num n => n.atom
  | .sym s => .word (symbol s)

def Cell.arg (k : Cell) : Arg :=
  let key := Atom.word (symbol k.key)
  if k.indexed then .vector [key, .principal] else .scalar key

inductive Effect where
  | auth
  | scoped (args : List Value)
  | write (k : Cell) (n : Num)
  | remove (k : Cell)
  | extend (k : Cell) (threshold target : Num)
  | instanceTTL (threshold target : Num)
  | event (topics : List Value) (data : Value)
  | upgrade
  | guard (cmp : Cmp) (failure : Option Nat) (a b : Num)
  deriving DecidableEq

def request : Effect → Request
  | .auth => .host .auth [.scalar .principal]
  | .scoped xs => .host .scoped [.scalar .principal, .vector (xs.map Value.atom)]
  | .write k v => .host .write [k.arg, .scalar v.atom, .scalar (.word k.durability)]
  | .remove k => .host .remove [k.arg, .scalar (.word k.durability)]
  | .extend k a b => .host .extend [k.arg, .scalar (.word k.durability), .scalar a.atom, .scalar b.atom]
  | .instanceTTL a b => .host .instanceTTL [.scalar a.atom, .scalar b.atom]
  | .event ts v => .host .event [.vector (ts.map Value.atom), .scalar v.atom]
  | .upgrade => .host .upgrade [.scalar .argument]
  | .guard c err a b => .guard c err a.atom b.atom

-- Decode calls from the symbolic stack, not from the order of the source
-- statements. The symbol dictionary is only a source of preimages: a name
-- can be used only when it encodes to the word actually on the stack.
def symbols (es : List Effect) : List String :=
  let names := fun (vs : List Value) => vs.filterMap fun v =>
    match v with | .sym s => some s | _ => none
  es.flatMap fun e => match e with
    | .write k _ | .remove k | .extend k _ _ => [k.key]
    | .event ts v => names (v::ts)
    | .scoped xs => names xs
    | _ => []

def decodeSymbol (dict : List String) (word : Nat) :=
  dict.find? fun s => symbol s == word

def decodeNum (_hash : Bool) : Atom → Option Num
  | .slot i => some (.slot i)
  | .word w =>
    if h : w / 2^32 < 2^32 ∧ w % 2^32 = 4 then some (.lit ⟨w / 2^32, h.1⟩) else none
  | _ => none

def decodeValue (hash : Bool) (dict : List String) : Atom → Option Value
  | .slot i => some (.num (.slot i))
  | .principal => some .who
  | .argument => if hash then some .hash else none
  | .word w =>
    if w % 256 = 14 then Value.sym <$> decodeSymbol dict w
    else Value.num <$> decodeNum hash (.word w)

def decodeCell (dict : List String) (d : Nat) : Arg → Option Cell
  | .scalar (.word w) => (fun s => ⟨s,d,false⟩) <$> decodeSymbol dict w
  | .vector [.word w,.principal] => (fun s => ⟨s,d,true⟩) <$> decodeSymbol dict w
  | _ => none

def decode (hash : Bool) (dict : List String) : Request → Option Effect
  | .host .auth [.scalar .principal] => some .auth
  | .host .scoped [.scalar .principal, .vector vs] =>
    Effect.scoped <$> vs.mapM (decodeValue hash dict)
  | .host .write [k, .scalar v, .scalar (.word d)] => do
    return .write (← decodeCell dict d k) (← decodeNum hash v)
  | .host .remove [k, .scalar (.word d)] => Effect.remove <$> decodeCell dict d k
  | .host .extend [k, .scalar (.word d), .scalar a, .scalar b] => do
    return .extend (← decodeCell dict d k) (← decodeNum hash a) (← decodeNum hash b)
  | .host .instanceTTL [.scalar a, .scalar b] => do
    return .instanceTTL (← decodeNum hash a) (← decodeNum hash b)
  | .host .event [.vector ts, .scalar v] => do
    return .event (← ts.mapM (decodeValue hash dict)) (← decodeValue hash dict v)
  | .host .upgrade [.scalar .argument] => if hash then some .upgrade else none
  | .guard c err a b => do return .guard c err (← decodeNum hash a) (← decodeNum hash b)
  | _ => none

def schedule (hash : Bool) (dict : List String) (code : List Instr) : Option (List Effect) := do
  (← trace code []).mapM (decode hash dict)

inductive Term where
  | num (n : Num)
  | readOr (k : Cell) (fallback : Num)
  | reader (index : Nat) (k : Cell) (fallback : U)
  | unary (index : Nat) (arg body : Term)
  | bin (op : Op) (a b : Term)
  deriving DecidableEq

inductive Exit where
  | result (t : Term)
  | child (method : String) (args : List Num)
  | unit
  deriving DecidableEq

def validateU32 : Bytes := [167,65,4,71,4,64,0,11]

-- Unboxed address handles are related to the same logical principal
-- through the host object table. Length checking for Bytes32 is a host call.
def numericSlots (count : Nat) (address hash : Bool) : List Nat :=
  (List.range count).filter fun i => !(address && i == 0 || hash && i == 1)

def guards (count : Nat) (address hash : Bool) : List Instr :=
  (List.range count).flatMap fun i =>
    if address && i == 0 then [.load .principal, .checkAddress]
    else if hash && i == 1 then [.load .argument, .call .length, .load (.word (pack 32)), .checkLength]
    else [.load (.slot i), .checkU32]

-- Fixed return blocks: has/get with a lazy fallback, or an ordinary
-- child call. The success arm checks the returned u32 tag in both cases.
def readBlock (i : Nat) (k : Cell) (n : Num) : List Instr :=
    argument k.arg ++ [.tee i, .load (.word k.durability), .call .has,
      .ifPresent, .load (.slot i), .load (.word k.durability), .call .get,
      .tee (i+1), .checkU32, .load (.slot (i+1)), .otherwise, .load n.atom, .endIf]

abbrev Stage := List Effect × Term

def effectCode (es : List Effect) := (es.map request).flatMap emitRequest

-- Allocate scratch space in evaluation order, then reserve the result
-- local. Later terms can only reference previously saved results.
def lowerTerm (hs : List Op) (i : Nat) : Term → Nat × List Instr
  | .num n => (i, [.load n.atom])
  | .readOr k n => (i+2, [.readBlock i k n])
  | .reader j _ _ => (i, [.load .principal, .localCall j])
  | .unary j a _ =>
    let (k,code) := lowerTerm hs i a
    (k, code ++ [.localCall j])
  | .bin op a b =>
    let (j,l) := lowerTerm hs i a
    let (k,r) := lowerTerm hs j b
    if hs.contains op then (k, l ++ r ++ [.helperCall (hs.idxOf op)])
    else (k+1, l ++ [.unpack] ++ r ++ [.unpack, .arithmetic op k])

inductive Operand where
  | tagged (t : Term)
  | payload (t : Term)

-- Reconstruct the expression from the stack, checking the calling convention
-- and allocating scratch locals monotonically above all saved values.
abbrev Readers := Nat → Option (Bool × Term)

def recover (readers : Readers) (hash : Bool) (hs : List Op) (live : List Nat) :
    List Instr → Nat → List Operand → Option (Nat × Term)
  | [], i, [.tagged t] => some (i,t)
  | .load .principal :: .localCall j :: rest, i, s => do
    let (true,.readOr k (.lit n)) ← readers j | none
    recover readers hash hs live rest i (.tagged (.reader j k n) :: s)
  | .localCall j :: rest, i, .tagged a :: s => do
    let (false,body) ← readers j | none
    recover readers hash hs live rest i (.tagged (.unary j a body) :: s)
  | .load a :: rest, i, s => do
    let n ← decodeNum hash a
    if let .slot j := n then guard (live.contains j)
    recover readers hash hs live rest i (.tagged (.num n) :: s)
  | .readBlock j k n :: rest, i, s => do
    guard (i == j)
    if let .slot v := n then guard (live.contains v)
    recover readers hash hs live rest (i+2) (.tagged (.readOr k n) :: s)
  | .unpack :: rest, i, .tagged t :: s =>
    recover readers hash hs live rest i (.payload t :: s)
  | .arithmetic op j :: rest, i, .payload b :: .payload a :: s => do
    guard (i == j)
    recover readers hash hs live rest (i+1) (.tagged (.bin op a b) :: s)
  | .helperCall j :: rest, i, .tagged b :: .tagged a :: s => do
    let op ← hs[j]?
    recover readers hash hs live rest i (.tagged (.bin op a b) :: s)
  | _, _, _ => none

def decodeStages (readers : Readers) (hash : Bool) (hs : List Op) :
    Nat → List Nat → List Stage → Option (List Stage)
  | _, _, [] => some []
  | i, live, (es,t)::ts => do
    let actions ← schedule hash (symbols es) (effectCode es)
    let (j,c) := lowerTerm hs i t
    let (dest,v) ← recover readers hash hs live c i []
    guard (dest == j)
    return (actions,v) :: (← decodeStages readers hash hs (dest+1) (dest::live) ts)

def bindings (hs : List Op) : Nat → List Stage → Nat × List Instr
  | i, [] => (i, [])
  | i, (es,t)::ts =>
    let (j,c) := lowerTerm hs i t
    let (k,d) := bindings hs (j+1) ts
    (k, effectCode es ++ c ++ [.save j] ++ d)

def fuse : List Instr → List Instr
  | .save i :: .load (.slot j) :: rest =>
    if i = j then .tee i :: fuse rest else .save i :: .load (.slot j) :: fuse rest
  | h::t => h :: fuse t
  | [] => []

-- Semantics of local operations, parametric in the rest of the machine.
structure Frame where
  stack : List Nat
  locals : Nat → Nat

def localStep (other : Instr → Frame → Option Frame) (instr : Instr) (f : Frame) : Option Frame :=
  match instr with
  | .load (.slot i) => some {f with stack := f.locals i :: f.stack}
  | .save i | .tee i => do
    let v::s := f.stack | none
    let stack := match instr with | .save _ => s | _ => f.stack
    return ⟨stack, fun k => if k = i then v else f.locals k⟩
  | _ => other instr f

def runFrame (other : Instr → Frame → Option Frame) : List Instr → Frame → Option Frame
  | [], f => some f
  | h::t, f => (localStep other h f).bind (runFrame other t)

theorem fuse_correct (other : Instr → Frame → Option Frame) (xs : List Instr) :
    runFrame other (fuse xs) = runFrame other xs := by
  induction xs using fuse.induct with
  | case1 i rest ih =>
    funext f
    cases f with
    | mk stack locals =>
      cases stack <;> simp [fuse, runFrame, localStep, ih]
  | case2 i j rest h ih => simp [fuse, h, runFrame, ih]
  | case3 h t _ ih => simp only [fuse, runFrame, ih]
  | case4 => rfl

def encode (imports : List Import) (functions : Nat) : Instr → Bytes
  | .load .principal => [32,0]
  | .load .argument => [32,1]
  | .load (.slot i) => 32 :: leb i
  | .save i => 33 :: leb i
  | .tee i => 34 :: leb i
  | .helperCall j => 16 :: leb (imports.length + functions + j)
  | .localCall j => 16 :: leb (imports.length + j)
  | .unpack => [66,32,136]
  | .arithmetic op i => WasmExpr.finish op i
  | .readBlock _ _ _ => [] -- expanded before import resolution
  | .load (.word n) => const64 n
  | .call h => 16 :: leb (imports.idxOf h)
  | .drop => [26]
  | .checkAddress => [66,255,1,131,66,205,0,82,4,64,0,11]
  | .checkLength => [82,4,64,0,11]
  | .checkU32 => validateU32
  | .ifPresent => [167,4,126]
  | .otherwise => [5]
  | .endIf => [11]
  | .guard c err =>
    let fail : Bytes := match err with
      | none => []
      | some n => const64 (n * 2^32 + 3) ++ [16] ++ leb (imports.idxOf .fail)
    [comparison c,69,4,64] ++ fail ++ [0,11]

def funcType (n : Nat) : Bytes :=
  [96] ++ leb n ++ List.replicate n 126 ++ [1,126]

def binding (types : List Nat) (h : Import) : Bytes :=
  let (m, f, n) := signature h
  [1,m,1,f,0] ++ leb (types.idxOf n)

def be32 (n : Nat) : Bytes :=
  [(n / 2^24).toUInt8, (n / 2^16).toUInt8, (n / 2^8).toUInt8, n.toUInt8]

def errors (es : List (Bytes × Nat)) : Bytes :=
  if es.isEmpty then [] else
    [0,0,0,4,0,0,0,0,0,0,0,0] ++ xdrName [69,114,114,111,114] ++ be32 es.length ++
    es.flatMap fun (name,n) => [0,0,0,0] ++ xdrName name ++ be32 n

structure Entry where
  name : Bytes
  exported : Bool
  params : List Bytes
  address : Bool
  hash : Bool
  stages : List Stage
  effects : List Effect
  ret : Exit

-- A local call runs the body without resetting the current invocation.
-- Recover a summary only from the body at the actual function index.
def readers (entries : List Entry) : Readers := fun j => do
  let e ← entries[j]?
  guard (e.params.length == 1 && e.stages.isEmpty && e.effects.isEmpty)
  let .result t := e.ret | none
  return (e.address,t)

def decodeExit (entries : List Entry) (hs : List Op) (e : Entry) : Option Exit := do
  let .result t := e.ret | some e.ret
  let (i,live) := e.stages.foldl (fun (i,live) (_,rhs) =>
    let j := (lowerTerm hs i rhs).1
    (j+1, j::live)) (e.params.length, numericSlots e.params.length e.address e.hash)
  let (j,c) := lowerTerm hs i t
  let (dest,v) ← recover (readers entries) e.hash hs live c i []
  guard (dest == j)
  return .result v

def Entry.spec (e : Entry) : Bytes :=
  let result : Bytes := match e.ret with | .unit => [0,0,0,0] | _ => [0,0,0,1,0,0,0,4]
  [0,0,0,0,0,0,0,0] ++ xdrName e.name ++ be32 e.params.length ++
    (e.params.zipIdx.flatMap fun (p,i) =>
      [0,0,0,0] ++ xdrName p ++
        if e.address && i == 0 then [0,0,0,19]
        else if e.hash && i == 1 then [0,0,3,238,0,0,0,32] else [0,0,0,4]) ++ result

def contractMeta (entries : List Entry) (es : List (Bytes × Nat)) : Bytes :=
  [0,30,17,99,111,110,116,114,97,99,116,101,110,118,109,101,116,97,118,48,
   0,0,0,0,0,0,0,30,0,0,0,0,0] ++
  sized ([14,99,111,110,116,114,97,99,116,115,112,101,99,118,48] ++ errors es ++
    (entries.filter (·.exported)).flatMap Entry.spec)

def finish (hs : List Op) (i : Nat) : Exit → Nat × List Instr
  | .unit => (i, [.load (.word 2)])
  | .result t => lowerTerm hs i t
  | .child method args =>
    (i+1, [.load .principal, .load (.word (symbol method))] ++ vector (args.map Num.atom) ++
      [.call .invoke, .tee i, .checkU32, .load (.slot i)])

def Entry.body (hs : List Op) (e : Entry) : Nat × List Instr :=
  let count := e.params.length
  let (i, init) := bindings hs count e.stages
  let (endSlot, tail) := finish hs i e.ret
  let start := if e.exported then guards count e.address e.hash else []
  let program := (init ++ effectCode e.effects ++ tail).flatMap fun instr => match instr with
    | .readBlock j k n => readBlock j k n
    | _ => [instr]
  (endSlot - count, fuse (start ++ program))

def importTable (bodies : List (Nat × List Instr)) : List Import :=
  ((bodies.flatMap Prod.snd).filterMap fun i => match i with
    | .call h => some h
    | .guard _ (some _) => some .fail
    | _ => none).eraseDups

def binary (entries : List Entry) (es : List (Bytes × Nat)) (hs : List Op) : Bytes :=
  let bodies := entries.map (Entry.body hs)
  let imports := importTable bodies
  let arities := entries.map (·.params.length) ++ List.replicate hs.length 2
  let types := (imports.map arity ++ arities).eraseDups
  let code := bodies.flatMap fun (n,program) =>
    let decl : Bytes := if n = 0 then [0] else [1] ++ leb n ++ [126]
    sized (decl ++ program.flatMap (encode imports entries.length) ++ [11])
  let publicFns := entries.zipIdx.filter (·.1.exported)
  let exports := publicFns.flatMap fun (e,i) => sized e.name ++ [0] ++ leb (imports.length+i)
  [0,97,115,109,1,0,0,0,1] ++ sized (leb types.length ++ types.flatMap funcType) ++
    [2] ++ sized (leb imports.length ++ imports.flatMap (binding types)) ++
    [3] ++ sized (leb arities.length ++ arities.flatMap fun a => leb (types.idxOf a)) ++
    [7] ++ sized (leb publicFns.length ++ exports) ++
    [10] ++ sized (leb arities.length ++ code ++ hs.flatMap helper) ++ contractMeta entries es

def ops (imports : List Import) (count : Nat) : Instr → Ops
  | .load .principal => [(32,0)]
  | .load .argument => [(32,1)]
  | .load (.slot i) => [(32,i)]
  | .load (.word n) => [(66,n)]
  | .save i => [(33,i)]
  | .tee i => [(34,i)]
  | .helperCall j => [(16,imports.length + count + j)]
  | .localCall j => [(16,imports.length + j)]
  | .call h => [(16,imports.idxOf h)]
  | .drop => [(26,0)]
  | .unpack => [(66,32),(136,0)]
  | .arithmetic op i => arithmeticOps op i
  | .readBlock _ _ _ => [(255,0)] -- impossible in a decoded body
  | .checkAddress => [(66,255),(131,0),(66,77),(82,0),(4,64),(0,0),(11,0)]
  | .checkLength => [(82,0),(4,64),(0,0),(11,0)]
  | .checkU32 => [(167,0),(65,4),(71,0),(4,64),(0,0),(11,0)]
  | .ifPresent => [(167,0),(4,126)]
  | .otherwise => [(5,0)]
  | .endIf => [(11,0)]
  | .guard c err =>
    let fail : Ops := match err with
      | none => []
      | some n => [(66,n * 2^32 + 3),(16,imports.idxOf .fail)]
    [(comparison c,0),(69,0),(4,64)] ++ fail ++ [(0,0),(11,0)]

def decoded (entries : List Entry) (hs : List Op) : WasmDecode.Module :=
  let bodies := entries.map (Entry.body hs)
  let imports := importTable bodies
  let bindings := imports.map fun h =>
    let (m,f,n) := signature h
    ([m],[f],n)
  let arities := entries.map (·.params.length) ++ List.replicate hs.length 2
  let exports := entries.zipIdx.filterMap fun (e,i) =>
    if e.exported then some (e.name,imports.length+i) else none
  let code := bodies.map fun (n,program) =>
    (n, program.flatMap (ops imports entries.length) ++ [(11,0)])
  ⟨bindings,arities,exports,code ++ hs.map helperBody⟩

end WasmHost
