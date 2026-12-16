import WasmExpr

/- Protocol 30. The finite import table below is
   independent of the Rust compiler's ABI bindings. Vector construction
   is pure in this model (sufficient host resources). -/
namespace WasmHost
open WasmExpr

inductive Import where
  | objCmp
  | emptyMap | mapPut | mapGet
  | slice | fromBE | toBE | concat | tryAdd | limbs | sub256
  | current | deploy
  | verifyEd | verifyMl | emptyBytes
  | auth | scoped | write | remove | extend | instanceTTL | event | upgrade
  | empty | append | has | get | invoke | tryInvoke | length | byteAt | fail
  deriving DecidableEq

def signature : Import → UInt8 × UInt8 × Nat
  | .objCmp      => (120,48,2)
  | .emptyMap    => (109,95,0)
  | .mapPut      => (109,48,3)
  | .mapGet      => (109,49,2)
  | .slice       => (98,102,3)
  | .fromBE      => (105,97,1)
  | .toBE        => (105,98,1)
  | .concat      => (98,101,2)
  | .tryAdd      => (105,72,2)
  | .limbs       => (105,57,4)
  | .sub256      => (105,111,2)
  | .current     => (120,55,0)
  | .deploy      => (108,101,4)
  | .verifyEd    => (99,48,3)
  | .verifyMl    => (99,66,4)
  | .emptyBytes  => (98,52,0)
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
  | .tryInvoke   => (100,48,3)
  | .length      => (98,56,1)
  | .byteAt      => (98,54,2)
  | .fail        => (120,53,1)

def arity (h : Import) := (signature h).2.2

export WasmExpr (shortSymbol)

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
  singleton : Bool
  deriving DecidableEq

def Cell.name (k : Cell) := if k.singleton then "#" ++ k.key else k.key

inductive Instr where
  | loadBytes
  | load (v : Atom)
  | save (i : Nat)
  | tee (i : Nat)
  | helperCall (index : Nat)
  | localCall (index : Nat)
  | readBlock (i : Nat) (k : Cell)
  | branch (cmp : Cmp)
  | ifStmt (cmp : Cmp)
  | ret
  | abort (err : Option Nat)
  | unpack
  | arithmetic (op : Op) (i : Nat)
  | call (h : Import)
  | drop
  | checkTag (tag : Nat)
  | checkBool
  | ifTrue
  | checkLength | checkU32 | ifPresent | otherwise | endIf
  | immediateArm | equalWord | requireTrue
  | ifError | isSome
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
  | .sym s => .word (shortSymbol s)

def Cell.arg (k : Cell) : Arg :=
  let key := Atom.word (shortSymbol k.key)
  if k.indexed then .vector [key, .principal] else if k.singleton then .vector [key] else .scalar key

inductive Effect where
  | auth
  | scoped (args : List Value)
  | write (k : Cell) (n : Num)
  | writeI32 (k : Cell) (bits : Fin (2^32))
  | writeAddress (k : Cell)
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
  | .writeI32 k v => .host .write [k.arg, .scalar (.word (v.val * 2^32 + 5)), .scalar (.word k.durability)]
  | .writeAddress k => .host .write [k.arg,.scalar .principal,.scalar (.word k.durability)]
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
    | .write k _ | .writeI32 k _ | .writeAddress k | .remove k | .extend k _ _ => [k.key]
    | .event ts v => names (v::ts)
    | .scoped xs => names xs
    | _ => []

def decodeSymbol (dict : List String) (word : Nat) :=
  dict.find? fun s => shortSymbol s == word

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
  | .scalar (.word w) => (fun s => ⟨s,d,false,false⟩) <$> decodeSymbol dict w
  | .vector [.word w] => (fun s => ⟨s,d,false,true⟩) <$> decodeSymbol dict w
  | .vector [.word w,.principal] => (fun s => ⟨s,d,true,false⟩) <$> decodeSymbol dict w
  | _ => none

def decodeWrite (hash : Bool) (k : Cell) (v : Atom) : Option Effect :=
  match v with
  | .principal => some (.writeAddress k)
  | .word w =>
    if h : w / 2^32 < 2^32 ∧ w % 2^32 = 5 then some (.writeI32 k ⟨w / 2^32,h.1⟩)
    else Effect.write k <$> decodeNum hash v
  | _ => Effect.write k <$> decodeNum hash v

def decode (hash : Bool) (dict : List String) : Request → Option Effect
  | .host .auth [.scalar .principal] => some .auth
  | .host .scoped [.scalar .principal, .vector vs] =>
    Effect.scoped <$> vs.mapM (decodeValue hash dict)
  | .host .write [k, .scalar v, .scalar (.word d)] => do
    decodeWrite hash (← decodeCell dict d k) v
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

inductive Term where
  | byteAt (index : Term)
  | byteLength
  | num (n : Num)
  | readOr (k : Cell) (fallback : Term)
  | abort (err : Option Nat)
  | branch (cmp : Cmp) (a b yes no : Term)
  | reader (index : Nat) (k : Cell) (fallback : U)
  | unary (index : Nat) (arg body : Term)
  | bin (op : Op) (a b : Term)
  deriving DecidableEq

inductive Scheme where
  | ed25519 | mlDsa65
  deriving DecidableEq

def Scheme.keySize : Scheme → Nat
  | .ed25519 => 32
  | .mlDsa65 => 1952

inductive Exit where
  | forward (owner : Cell) (err : Option Nat) (method : String) (migration : Option String)
  | concatSum (lo hi x y : Nat)
  | verify (scheme : Scheme) (key : Cell)
  | deploy (hash salt : Nat)
  | boolRead (k : Cell) (fallback : Bool)
  | result (t : Term)
  | child (method : String) (args : List Num)
  | optionalChild (method : String) (args : List Num)
  | childSucceeded (method : String) (args : List Num)
  | unreachableTail
  | unit
  deriving DecidableEq

def validateU32 : Bytes := [167,65,4,71,4,64,0,11]

-- Unboxed address handles are related to the same logical principal
-- through the host object table. Length checking for Bytes32 is a host call.
inductive Param where
  | u32 | address | bytes | boolean | values | fixed (size : Nat)
  deriving DecidableEq

def guards (params : List (Bytes × Param)) : List Instr :=
  params.zipIdx.flatMap fun ((_,ty),i) =>
    .load (.slot i) :: match ty with
      | .address => [.checkTag 77]
      | .bytes => [.checkTag 72]
      | .boolean => [.checkBool]
      | .values => [.checkTag 75]
      | .fixed n => [.call .length, .load (.word (pack n)), .checkLength]
      | .u32 => [.checkU32]

-- Fixed return blocks: has/get with a lazy fallback, or an ordinary
-- child call. The success arm checks the returned u32 tag in both cases.
def readBlock (i : Nat) (k : Cell) (check : Instr := .checkU32) : List Instr :=
    argument k.arg ++ [.tee i, .load (.word k.durability), .call .has,
      .ifPresent, .load (.slot i), .load (.word k.durability), .call .get,
      .tee (i+1), check, .load (.slot (i+1)), .otherwise]

inductive Flow where
  | done
  | check (cmp : Cmp) (err : Option Nat) (a b : Term) (rest : Flow)
  | word (dest lo hi : Nat) (rest : Flow)
  | rejectChild (k : Cell) (method : String) (failure : Option Nat) (rest : Flow)
  | storeBytes (key : Cell) (fresh : Bool) (rest : Flow)
  | authStored (k : Cell) (err : Option Nat) (migration : Option Cell) (rest : Flow)
  | boolWrite (k : Cell) (rest : Flow)
  | actions (es : List Effect) (rest : Flow)
  | save (dest : Nat) (t : Term) (rest : Flow)
  | branch (cmp : Cmp) (a b : Term) (hasElse : Bool) (yes no rest : Flow)
  | early (t : Term)
  deriving DecidableEq

def effectCode (es : List Effect) := (es.map request).flatMap emitRequest

-- Allocate scratch space in evaluation order, then reserve the result
-- local. Later terms can only reference previously saved results.
def lowerTerm (hs : List Op) (i : Nat) : Term → Nat × List Instr
  | .byteLength => (i, [.loadBytes,.call .length])
  | .byteAt index =>
    let (j,c) := lowerTerm hs i index
    (j,.loadBytes :: c ++ [.call .byteAt])
  | .num n => (i, [.load n.atom])
  | .readOr k fallback =>
    let (j,c) := lowerTerm hs (i+2) fallback
    (j, .readBlock i k :: c ++ [.endIf])
  | .abort err => (i, [.abort err])
  | .branch cmp a b yes no =>
    let (j,l) := lowerTerm hs i a
    let (k,r) := lowerTerm hs j b
    let (u,t) := lowerTerm hs k yes
    let (v,f) := lowerTerm hs u no
    (v, l ++ r ++ [.branch cmp] ++ t ++ [.otherwise] ++ f ++ [.endIf])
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
  | bytes
  | tagged (t : Term)
  | payload (t : Term)
  | fallback (k : Cell)
  | yes (cmp : Cmp) (a b : Term)
  | no (cmp : Cmp) (a b t : Term)

-- Reconstruct the expression from the stack, checking the calling convention
-- and allocating scratch locals monotonically above all saved values.
abbrev Readers := Nat → Option (Bool × Term)

def recover (readers : Readers) (hash : Bool) (hs : List Op) (live : List Nat) :
    List Instr → Nat → List Operand → Option (Nat × Term)
  | [], i, [.tagged t] => some (i,t)
  | .loadBytes :: rest, i, s =>
    recover readers hash hs live rest i (.bytes :: s)
  | .call .length :: rest, i, .bytes :: s =>
    recover readers hash hs live rest i (.tagged .byteLength :: s)
  | .call .byteAt :: rest, i, .tagged index :: .bytes :: s =>
    recover readers hash hs live rest i (.tagged (.byteAt index) :: s)
  | .load .principal :: .localCall j :: rest, i, s => do
    let (true,.readOr k (.num (.lit n))) ← readers j | none
    recover readers hash hs live rest i (.tagged (.reader j k n) :: s)
  | .localCall j :: rest, i, .tagged a :: s => do
    let (false,body) ← readers j | none
    recover readers hash hs live rest i (.tagged (.unary j a body) :: s)
  | .load a :: rest, i, s => do
    let n ← decodeNum hash a
    if let .slot j := n then guard (live.contains j)
    recover readers hash hs live rest i (.tagged (.num n) :: s)
  | .readBlock j k :: rest, i, s => do
    guard (i == j)
    recover readers hash hs live rest (i+2) (.fallback k :: s)
  | .abort err :: rest, i, s =>
    recover readers hash hs live rest i (.tagged (.abort err) :: s)
  | .endIf :: rest, i, .tagged t :: .fallback k :: s =>
    recover readers hash hs live rest i (.tagged (.readOr k t) :: s)
  | .branch cmp :: rest, i, .tagged b :: .tagged a :: s =>
    recover readers hash hs live rest i (.yes cmp a b :: s)
  | .otherwise :: rest, i, .tagged t :: .yes cmp a b :: s =>
    recover readers hash hs live rest i (.no cmp a b t :: s)
  | .endIf :: rest, i, .tagged f :: .no cmp a b t :: s =>
    recover readers hash hs live rest i (.tagged (.branch cmp a b t f) :: s)
  | .unpack :: rest, i, .tagged t :: s =>
    recover readers hash hs live rest i (.payload t :: s)
  | .arithmetic op j :: rest, i, .payload b :: .payload a :: s => do
    guard (i == j)
    recover readers hash hs live rest (i+1) (.tagged (.bin op a b) :: s)
  | .helperCall j :: rest, i, .tagged b :: .tagged a :: s => do
    let op ← hs[j]?
    recover readers hash hs live rest i (.tagged (.bin op a b) :: s)
  | _, _, _ => none

def recoverTerm (readers : Readers) (hash : Bool) (hs : List Op) (live : List Nat)
    (i : Nat) (t : Term) : Option (Nat × Term) := do
  let (j,c) := lowerTerm hs i t
  let (dest,v) ← recover readers hash hs live c i []
  guard (dest == j)
  return (dest,v)

def storedAuth (i : Nat) (k : Cell) (err : Option Nat) (migration : Option Cell) :=
  readBlock i k (.checkTag 77) ++ [.abort err,.endIf,.save (i+2),.load (.slot (i+2)),.call .auth,.drop] ++
  match migration with
  | none => []
  | some dest =>
    argument dest.arg ++ readBlock (i+3) dest (.checkTag 77) ++
      [.load (.slot (i+2)),.endIf,.load (.word dest.durability),.call .write,.drop]

def storeBytes (i : Nat) (k : Cell) (fresh : Bool) : List Instr :=
  let key := argument k.arg
  let d := Instr.load (.word k.durability)
  (if fresh then key ++ [.tee i,d,.call .has,.ifTrue,.abort none,.endIf] else []) ++
    key ++ [.load (.slot 0),d,.call .write,.drop]

def inputSlice (lo hi : Nat) : List Instr :=
  [.loadBytes,.load (.word (pack lo)),.load (.word (pack hi)),.call .slice]

def bindings (hs : List Op) : Nat → Flow → Nat × List Instr
  | i, .done => (i, [])
  | i, .check cmp err a b rest =>
    let (j,x) := lowerTerm hs i a
    let (k,y) := lowerTerm hs j b
    let (w,r) := bindings hs k rest
    (w,x ++ y ++ [.guard cmp err] ++ r)
  | i, .word d lo hi rest =>
    let (j,c) := bindings hs (i+1) rest
    (j,inputSlice lo hi ++ [.call .fromBE,.save d] ++ c)
  | i, .rejectChild k method err rest =>
    let (j,c) := bindings hs (i+3) rest
    (j,readBlock i k (.checkTag 77) ++ [.abort none,.endIf,.load (.word (shortSymbol method)),
      .call .empty,.call .invoke,.tee (i+2),.checkBool,.load (.slot (i+2)),.ifTrue,.abort err,.endIf] ++ c)
  | i, .storeBytes k fresh rest =>
    let (j,c) := bindings hs (i+fresh.toNat) rest
    (j,storeBytes i k fresh ++ c)
  | i, .authStored k err dest rest =>
    let (j,c) := bindings hs (i + if dest.isSome then 5 else 3) rest
    (j,storedAuth i k err dest ++ c)
  | i, .boolWrite k rest =>
    let (j,c) := bindings hs i rest
    (j, argument k.arg ++ [.load (.slot 0),.load (.word k.durability),.call .write,.drop] ++ c)
  | i, .actions es rest =>
    let (j,c) := bindings hs i rest
    (j,effectCode es ++ c)
  | i, .save dest t rest =>
    let (j,c) := lowerTerm hs i t
    let (k,d) := bindings hs (j+1) rest
    (k, c ++ [.save dest] ++ d)
  | i, .early t =>
    let (j,c) := lowerTerm hs i t
    (j,c ++ [.ret])
  | i, .branch cmp a b hasElse yes no rest =>
    let (j,x) := lowerTerm hs i a
    let (k,y) := lowerTerm hs j b
    let (u,t) := bindings hs k yes
    let (v,f) := bindings hs u no
    let (w,r) := bindings hs v rest
    (w,x ++ y ++ [.ifStmt cmp] ++ t ++ (if hasElse then .otherwise::f else []) ++ [.endIf] ++ r)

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
  | .loadBytes => [32,0]
  | .load .principal => [32,0]
  | .load .argument => [32,1]
  | .load (.slot i) => 32 :: leb i
  | .save i => 33 :: leb i
  | .tee i => 34 :: leb i
  | .helperCall j => 16 :: leb (imports.length + functions + j)
  | .localCall j => 16 :: leb (imports.length + j)
  | .unpack => [66,32,136]
  | .arithmetic op i => WasmExpr.finish op i
  | .readBlock _ _ => [] -- expanded before import resolution
  | .branch c => [comparison c,4,126]
  | .ifStmt c => [comparison c,4,64]
  | .ret => [15]
  | .abort none => [0]
  | .abort (some n) => const64 (n * 2^32 + 3) ++ [16] ++ leb (imports.idxOf .fail) ++ [0]
  | .load (.word n) => const64 n
  | .call h => 16 :: leb (imports.idxOf h)
  | .drop => [26]
  | .checkTag tag => [66,255,1,131] ++ const64 tag ++ [82,4,64,0,11]
  | .checkLength => [82,4,64,0,11]
  | .immediateArm => [66,192,0,131,80,4,127]
  | .equalWord => [81]
  | .requireTrue => [69,4,64,0,11]
  | .ifError => [66,255,1,131,66,3,81,4,126]
  | .isSome => [66,2,82,173]
  | .checkU32 => validateU32
  | .checkBool => [66,1,86,4,64,0,11]
  | .ifTrue => [80,69,4,64]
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
  doc : Bytes
  exported : Bool
  params : List (Bytes × Param)
  flow : Flow
  ret : Exit

def Entry.first (e : Entry) (t : Param) := e.params.head?.map Prod.snd == some t
def Entry.hashSlot (e : Entry) := e.params.findIdx fun p => p.2 == .fixed 32

-- A local call runs the body without resetting the current invocation.
-- Recover a summary only from the body at the actual function index.
def readers (entries : List Entry) : Readers := fun j => do
  let e ← entries[j]?
  guard (e.params.length == 1 && e.flow == .done)
  let .result t := e.ret | none
  return (e.first .address,t)

def Flow.returns : Flow → Bool
  | .done => false
  | .early _ => true
  | .save _ _ r | .actions _ r | .boolWrite _ r | .authStored _ _ _ r
  | .rejectChild _ _ _ r | .storeBytes _ _ r | .check _ _ _ _ r | .word _ _ _ r => r.returns
  | .branch _ _ _ _ t f r => (t.returns && f.returns) || r.returns

def docBytes (doc : Bytes) : Bytes :=
  be32 doc.length ++ doc ++ List.replicate ((4 - doc.length % 4) % 4) 0

-- EventV0 with symbol prefixes, no indexed fields and a single u32 datum.
structure SingleEvent where
  name : Bytes
  prefixes : List Bytes
  field : Bytes
  doc : Bytes
  fieldDoc : Bytes

def SingleEvent.spec (e : SingleEvent) : Bytes :=
  be32 5 ++ docBytes e.doc ++ be32 0 ++ xdrName e.name ++
    be32 e.prefixes.length ++ e.prefixes.flatMap xdrName ++
    be32 1 ++ docBytes e.fieldDoc ++ xdrName e.field ++
    be32 4 ++ be32 0 ++ be32 0

def Entry.spec (e : Entry) : Bytes :=
  let result : Bytes := match e.ret with
    | .concatSum .. => [0,0,0,1,0,0,0,14]
    | .deploy .. => [0,0,0,1,0,0,0,19]
    | .unit | .verify .. | .forward .. => [0,0,0,0]
    | .optionalChild .. => [0,0,0,1,0,0,3,232,0,0,0,4]
    | .childSucceeded .. | .boolRead .. => [0,0,0,1,0,0,0,1]
    | _ => [0,0,0,1,0,0,0,4]
  be32 0 ++ docBytes e.doc ++ xdrName e.name ++ be32 e.params.length ++
    (e.params.flatMap fun (p,t) =>
      [0,0,0,0] ++ xdrName p ++ match t with
        | .address => [0,0,0,19]
        | .bytes => [0,0,0,14]
        | .boolean => [0,0,0,1]
        | .fixed n => [0,0,3,238] ++ be32 n
        | .values => [0,0,3,234,0,0,0,0]
        | .u32 => [0,0,0,4]) ++ result

def metadata (spec : Bytes) : Bytes :=
  [0,30,17,99,111,110,116,114,97,99,116,101,110,118,109,101,116,97,118,48,
   0,0,0,0,0,0,0,30,0,0,0,0,0] ++
  sized ([14,99,111,110,116,114,97,99,116,115,112,101,99,118,48] ++ spec)

def contractMeta (entries : List Entry) (es : List (Bytes × Nat)) (events : List SingleEvent) : Bytes :=
  metadata (errors es ++
    events.flatMap SingleEvent.spec ++ (entries.filter (·.exported)).flatMap Entry.spec)

def childArgs (method : String) (args : List Num) : List Instr :=
  [.load .principal, .load (.word (shortSymbol method))] ++ vector (args.map Num.atom)

def attemptedChild (i : Nat) (method : String) (args : List Num) : List Instr :=
  childArgs method args ++ [.call .tryInvoke, .tee i, .ifError, .load (.word 2),
    .otherwise, .load (.slot i), .checkU32, .load (.slot i), .endIf]

def verificationKey (i : Nat) (k : Cell) (size : Nat) : List Instr :=
  argument k.arg ++ [.tee i,.load (.word k.durability),.call .has,.ifPresent,
    .load (.slot i),.load (.word k.durability),.call .get,.tee (i+1),.call .length,
    .load (.word (pack size)),.checkLength,.load (.slot (i+1)),.otherwise,.abort none,.endIf]

-- A void result from try_add selects y - (MAX - x) - 1.
def sumTail (i : Nat) : List Instr :=
  [.call .tryAdd,.tee (i+2),.load (.word 2),.branch .eq,.load (.slot (i+1))] ++
  List.replicate 4 (.load (.word (2^64-1))) ++
  [.call .limbs,.load (.slot i),.call .sub256,.call .sub256,.load (.word 268),
   .call .sub256,.otherwise,.load (.slot (i+2)),.endIf,.call .toBE,.call .concat]

def wrapSum (a b : Int) : Int :=
  let x := a % 2^256
  let y := b % 2^256
  if x+y < 2^256 then x+y else y - (2^256 - 1 - x) - 1

-- Every prefix of a big-endian read fits in the number of bytes consumed.
theorem word_bound (bs : Bytes) (n : Int) (w : Nat) (hn : 0 ≤ n) (hw : n < 256^w) :
    let v := bs.foldl (fun acc b => 256*acc + Int.ofNat b.toNat) n
    0 ≤ v ∧ v < 256^(w + bs.length) := by
  induction bs generalizing n w with
  | nil => exact ⟨hn, hw⟩
  | cons b bs ih =>
    have hb := b.toNat_lt
    simp only [List.foldl_cons, List.length_cons]
    rw [show w + (bs.length + 1) = (w+1) + bs.length by omega]
    rw [show Int.ofNat b.toNat = (b.toNat : Int) by rfl]
    apply ih
    · omega
    · rw [Int.pow_succ]; omega

def WordSafety : Prop :=
  (∀ bs : Bytes, bs.length = 32 →
    let v := bs.foldl (fun acc b => 256*acc + Int.ofNat b.toNat) (0 : Int)
    0 ≤ v ∧ v < 2^256) ∧
  (∀ x y : Int, 0 ≤ x → 0 ≤ y → x < 2^256 → y < 2^256 → 2^256 ≤ x+y →
    let a := 2^256 - 1 - x
    let b := y - a
    0 ≤ a ∧ a < 2^256 ∧ 1 ≤ b ∧ b < 2^256 ∧ 0 ≤ b-1 ∧ b-1 < 2^256)

theorem word_safe : WordSafety := by
  constructor
  · intro bs h
    have bound := word_bound bs 0 0 (by decide) (by decide)
    rw [h] at bound
    exact bound
  · intros; dsimp; omega

theorem wrapSum_correct (a b : Int) : wrapSum a b = (a+b) % 2^256 := by
  rw [Int.add_emod]
  have ha := Int.emod_nonneg a (show (2:Int)^256 ≠ 0 by decide)
  have hb := Int.emod_nonneg b (show (2:Int)^256 ≠ 0 by decide)
  have ua := Int.emod_lt_of_pos a (show (0:Int) < 2^256 by decide)
  have ub := Int.emod_lt_of_pos b (show (0:Int) < 2^256 by decide)
  suffices ∀ x y : Int, 0 ≤ x → 0 ≤ y → x < 2^256 → y < 2^256 →
      (if x+y < 2^256 then x+y else y - (2^256 - 1 - x) - 1) = (x+y) % 2^256 from
    this _ _ ha hb ua ub
  intro x y hx hy ux uy
  split
  · exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  · rw [← Int.sub_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
    omega

def voidCheck (j : Nat) : List Instr :=
  [.tee j,.tee (j+1),.immediateArm,.load (.slot (j+1)),.load (.word 2),.equalWord,
    .otherwise,.load (.slot (j+1)),.load (.word 2),.call .objCmp,.load (.word 0),.equalWord,
    .endIf,.requireTrue]

-- The immediate branch compares the receipt to Void directly. The object
-- branch compares the host's ordering result to zero. Neither may commit
-- a non-void return. The two implications are the host representation law.
def VoidAgreement : Prop :=
  ∀ (w cmp : Nat) (isVoid : Prop) [Decidable isVoid] (l : WasmDecode.Locals),
    (w &&& 64 = 0 → (w = 2 ↔ isVoid)) →
    (w &&& 64 ≠ 0 → (cmp = 0 ↔ isVoid)) →
    (if w &&& 64 = 0 then
      WasmDecode.block [(66,2),(81,0),(69,0),(4,64),(0,0),(11,0)] [w] l
    else
      WasmDecode.block [(66,0),(81,0),(69,0),(4,64),(0,0),(11,0)] [cmp] l) =
        if isVoid then .ok [] l else .trap

theorem void_agreement : VoidAgreement := by
  intro w cmp isVoid inst l imm obj
  have check (x y : Nat) (h : x = y ↔ isVoid) :
      WasmDecode.block [(66,y),(81,0),(69,0),(4,64),(0,0),(11,0)] [x] l =
        if isVoid then .ok [] l else .trap := by
    by_cases e : x = y
    · rw [ite_eq_left (h.mp e),e]; simp [WasmDecode.block,WasmDecode.next]
    · rw [ite_eq_right (mt h.mpr e)]; simp [WasmDecode.block,WasmDecode.next,e]
  split
  · exact check w 2 (imm ‹_›)
  · exact check cmp 0 (obj ‹_›)

def finish (hs : List Op) (i : Nat) : Exit → Nat × List Instr
  | .forward owner err method migration =>
    let first := readBlock i owner (.checkTag 77) ++ [.abort err,.endIf,.call .auth,.drop,
      .load (.slot 0),.load (.word (shortSymbol method)),.call .empty,
      .load (.slot 2),.call .append,.load (.slot 1),.call .append,.call .invoke,
      .tee (i+2),.load (.word 2),.checkLength,.load (.slot (i+2)),.drop]
    let second := match migration with
      | none => []
      | some name => [.load (.slot 0),.load (.word (shortSymbol name)),.load (.slot 3),.call .invoke]
          ++ voidCheck (i+3)
    (i+3+2*migration.isSome.toNat,first ++ second ++ [.load (.word 2)])
  | .concatSum lo hi x y =>
    (i+3,inputSlice lo hi ++ [.load (.slot x),.tee i,.load (.slot y),.tee (i+1)] ++ sumTail i)
  | .verify scheme key =>
    let calls : List Instr := match scheme with
      | .ed25519 => [.call .verifyEd]
      | .mlDsa65 => [.call .emptyBytes,.call .verifyMl]
    (i+2,verificationKey i key scheme.keySize ++ [.load (.slot 0),.load (.slot 1)] ++
      calls ++ [.drop,.load (.word 2)])
  | .deploy h s => (i,[.call .current,.load (.slot h),.load (.slot s),.load (.slot 2),.call .deploy])
  | .boolRead k d => (i+2,readBlock i k .checkBool ++ [.load (.word d.toNat),.endIf])
  | .unit | .unreachableTail => (i, [.load (.word 2)])
  | .result t => lowerTerm hs i t
  | .child method args =>
    (i+1, childArgs method args ++ [.call .invoke, .tee i, .checkU32, .load (.slot i)])
  | .optionalChild method args => (i+1, attemptedChild i method args)
  | .childSucceeded method args => (i+1, attemptedChild i method args ++ [.isSome])

def Entry.body (hs : List Op) (e : Entry) : Nat × List Instr :=
  let count := e.params.length
  let (i, init) := bindings hs count e.flow
  let (endSlot, tail) := finish hs i e.ret
  let start := if e.exported then guards e.params else []
  let program := (init ++ tail).flatMap fun instr => match instr with
    | .readBlock j k => readBlock j k
    | .load .argument => [.load (.slot e.hashSlot)]
    | _ => [instr]
  (endSlot - count, fuse (start ++ program))

def importTable (bodies : List (Nat × List Instr)) : List Import :=
  ((bodies.flatMap Prod.snd).filterMap fun i => match i with
    | .call h => some h
    | .guard _ (some _) | .abort (some _) => some .fail
    | _ => none).eraseDups

def assemble (bodies : List (Nat × List Instr)) (params : List Nat)
    (publicFns : List (Bytes × Nat)) (hs : List Op) (custom : Bytes) : Bytes :=
  let imports := importTable bodies
  let arities := params ++ List.replicate hs.length 2
  let types := (imports.map arity ++ arities).eraseDups
  let code := bodies.flatMap fun (n,program) =>
    let decl : Bytes := if n = 0 then [0] else [1] ++ leb n ++ [126]
    sized (decl ++ program.flatMap (encode imports params.length) ++ [11])
  let exports := publicFns.flatMap fun (name,i) => sized name ++ [0] ++ leb (imports.length+i)
  [0,97,115,109,1,0,0,0,1] ++ sized (leb types.length ++ types.flatMap funcType) ++
    [2] ++ sized (leb imports.length ++ imports.flatMap (binding types)) ++
    [3] ++ sized (leb arities.length ++ arities.flatMap fun a => leb (types.idxOf a)) ++
    [7] ++ sized (leb publicFns.length ++ exports) ++
    [10] ++ sized (leb arities.length ++ code ++ hs.flatMap helper) ++ custom

def binary (entries : List Entry) (es : List (Bytes × Nat)) (events : List SingleEvent)
    (hs : List Op) : Bytes :=
  let exports := (entries.zipIdx.filter (·.1.exported)).map fun (e,i) => (e.name,i)
  assemble (entries.map (Entry.body hs)) (entries.map (·.params.length)) exports hs
    (contractMeta entries es events)

def ops (imports : List Import) (count : Nat) : Instr → Ops
  | .loadBytes => [(32,0)]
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
  | .readBlock _ _ => [(255,0)] -- impossible in a decoded body
  | .branch c => [(comparison c,0),(4,126)]
  | .ifStmt c => [(comparison c,0),(4,64)]
  | .ret => [(15,0)]
  | .abort none => [(0,0)]
  | .abort (some n) => [(66,n * 2^32 + 3),(16,imports.idxOf .fail),(0,0)]
  | .checkTag tag => [(66,255),(131,0),(66,tag),(82,0),(4,64),(0,0),(11,0)]
  | .checkLength => [(82,0),(4,64),(0,0),(11,0)]
  | .immediateArm => [(66,64),(131,0),(80,0),(4,127)]
  | .equalWord => [(81,0)]
  | .requireTrue => [(69,0),(4,64),(0,0),(11,0)]
  | .ifError => [(66,255),(131,0),(66,3),(81,0),(4,126)]
  | .isSome => [(66,2),(82,0),(173,0)]
  | .checkU32 => [(167,0),(65,4),(71,0),(4,64),(0,0),(11,0)]
  | .checkBool => [(66,1),(86,0),(4,64),(0,0),(11,0)]
  | .ifTrue => [(80,0),(69,0),(4,64)]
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

-- Resolve call immediates against the names and arities in the input file.
def resolveImport (binding : WasmDecode.Import) : Option Import := do
  let ([m],[f],a) := binding | none
  [.auth,.scoped,.write,.remove,.extend,.instanceTTL,.event,.upgrade,.empty,
    .append,.has,.get,.invoke,.tryInvoke,.length,.byteAt,.fail,.current,.deploy,
    .verifyEd,.verifyMl,.emptyBytes,.slice,.fromBE,.toBE,.concat,.tryAdd,.limbs,.sub256,
    .emptyMap,.mapPut,.mapGet,.objCmp].find? fun h =>
      signature h == (m,f,a)

def comparisonAt : UInt8 → Option Cmp
  | 81 => some .eq | 82 => some .ne | 84 => some .lt
  | 86 => some .gt | 88 => some .le | 90 => some .ge
  | _ => none

structure Context where
  imports : List Import
  entries : List Entry
  hs : List Op
  address : Bool
  hash : Bool
  bytes : Bool
  boolean : Bool
  hashIndex : Nat

def guardTail (imports : List Import) : Ops → Option (Option Nat × Ops)
  | (0,0)::(11,0)::rest => some (none,rest)
  | (66,w)::(16,j)::(0,0)::(11,0)::rest => do
    guard (imports[j]? == some .fail && w % 2^32 == 3)
    some (some (w / 2^32),rest)
  | _ => none

-- The instruction count is a decreasing bound, not a host budget.
-- Dispatch on decoded opcodes, consume exactly the import's arguments
-- and require the result of an effectful call to be dropped.
def requests (ctx : Context) (live : List Nat) :
    Nat → Ops → List Arg → Option (List Request)
  | _, [], [] => some []
  | fuel+1, (32,i)::c, s => do
    let a ← if ctx.address && i == 0 then some Atom.principal
      else if ctx.hash && i == ctx.hashIndex then some .argument
      else if live.contains i then some (.slot i) else none
    requests ctx live fuel c (.scalar a :: s)
  | fuel+1, (66,w)::c, s => requests ctx live fuel c (.scalar (.word w)::s)
  | fuel+1, (16,i)::c, s => do
    let h ← ctx.imports[i]?
    match h with
    | .empty => requests ctx live fuel c (.vector []::s)
    | .append =>
      let .scalar v :: .vector vs :: tail := s | none
      requests ctx live fuel c (.vector (vs ++ [v])::tail)
    | _ =>
      let (26,0)::rest := c | none
      guard (arity h ≤ s.length)
      return .host h (s.take (arity h)).reverse :: (← requests ctx live fuel rest (s.drop (arity h)))
  | fuel+1, (op,0)::(69,0)::(4,64)::c, .scalar b::.scalar a::s => do
    let cmp ← comparisonAt op
    let (err,c) ← guardTail ctx.imports c
    return .guard cmp err a b :: (← requests ctx live fuel c s)
  | _, _, _ => none

def expandTee : WasmDecode.Instruction → Ops
  | (34,i) => [(33,i),(32,i)]
  | op => [op]

def Context.project (ctx : Context) (xs : List Instr) : Ops :=
  ((xs.flatMap fun instr => match instr with
    | .readBlock j k => readBlock j k
    | _ => [instr]).flatMap (ops ctx.imports ctx.entries.length)).flatMap expandTee

def consume (expected code : Ops) : Option Ops := do
  guard (code.take expected.length == expected)
  return code.drop expected.length

-- Decode byte expressions from the actual instructions. The caller
-- supplies a boundary but no expression tree or import positions.
def byteProgram (ctx : Context) : Nat → Ops → Option (List Instr)
  | _, [] => some []
  | n+1, (32,i)::c => do
    let load := if i == 0 then Instr.loadBytes else .load (.slot i)
    return load :: (← byteProgram ctx n c)
  | n+1, (66,32)::(136,0)::c => do
    return .unpack :: (← byteProgram ctx n c)
  | n+1, (66,w)::c => do
    return .load (.word w) :: (← byteProgram ctx n c)
  | n+1, (16,j)::c => do
    let call ← if j < ctx.imports.length then do
        match ← ctx.imports[j]? with
        | .byteAt => some (Instr.call .byteAt)
        | .length => some (.call .length)
        | _ => none
      else do
        let base := ctx.imports.length + ctx.entries.length
        guard (base ≤ j && j - base < ctx.hs.length)
        some (.helperCall (j - base))
    return call :: (← byteProgram ctx n c)
  | n+1, (op,0)::(33,i)::c => do
    let a ← [Op.add,.sub,.mul,.div,.rem].find? fun a => opcode a == op
    let tail := ((arithmeticOps a i).flatMap expandTee).drop 2
    let rest ← consume tail c
    return .arithmetic a i :: (← byteProgram ctx n rest)
  | _, _ => none

def Term.usesBytes : Term → Bool
  | .byteAt _ | .byteLength => true
  | .bin _ a b => a.usesBytes || b.usesBytes
  | .readOr _ t | .unary _ t _ => t.usesBytes
  | .branch _ a b t f => a.usesBytes || b.usesBytes || t.usesBytes || f.usesBytes
  | _ => false

-- A typed expression and a separate, untyped logical stack after
-- checking tag conversions, scratch slots and helper conventions.
inductive ByteExpr where
  | num (n : Num)
  | length
  | get (index : ByteExpr)
  | bin (op : Op) (a b : ByteExpr)

def ByteExpr.term : ByteExpr → Term
  | .num n => .num n
  | .length => .byteLength
  | .get i => .byteAt i.term
  | .bin op a b => .bin op a.term b.term

def byteExpr : Term → Option ByteExpr
  | .num n => some (.num n)
  | .byteLength => some .length
  | .byteAt i => do return .get (← byteExpr i)
  | .bin op a b => do return .bin op (← byteExpr a) (← byteExpr b)
  | _ => none

inductive ByteStep where
  | num (n : Num)
  | length | get
  | bin (op : Op)
  deriving DecidableEq

def ByteExpr.steps : ByteExpr → List ByteStep
  | .num n => [.num n]
  | .length => [.length]
  | .get i => i.steps ++ [.get]
  | .bin op a b => a.steps ++ b.steps ++ [.bin op]

def byteSteps (hs : List Op) : List Instr → Option (List ByteStep)
  | [] => some []
  | .loadBytes :: c | .unpack :: c => byteSteps hs c
  | .load a :: c => do return .num (← decodeNum false a) :: (← byteSteps hs c)
  | .call .length :: c => do return .length :: (← byteSteps hs c)
  | .call .byteAt :: c => do return .get :: (← byteSteps hs c)
  | .helperCall j :: c => do return .bin (← hs[j]?) :: (← byteSteps hs c)
  | .arithmetic op _ :: c => do return .bin op :: (← byteSteps hs c)
  | _ => none

def readBytes (ctx : Context) (live : List Nat) (i : Nat) (code : Ops) :
    Option (Nat × ByteExpr) := do
  guard ctx.bytes
  let program ← byteProgram ctx code.length code
  let (j,v) ← recover (readers ctx.entries) ctx.hash ctx.hs live program i []
  let expr ← byteExpr v
  guard (byteSteps ctx.hs program == some expr.steps)
  return (j,expr)

theorem readBytes_steps (h : readBytes ctx live i code = some (j,e)) :
    (byteProgram ctx code.length code).bind (byteSteps ctx.hs) = some e.steps := by
  simp [readBytes, Option.bind_eq_some_iff] at h
  obtain ⟨_,program,hp,_,_,_,_,_,⟨_,hg⟩,_,rfl⟩ := h
  rw [hp]
  unfold guard at hg
  split at hg
  · assumption
  · contradiction

def readTerm (ctx : Context) (live : List Nat) (i : Nat) (t : Term) (code : Ops) :
    Option (Nat × Term × Ops) := do
  if t.usesBytes then
    let size := (ctx.project (lowerTerm ctx.hs i t).2).length
    guard (size ≤ code.length)
    let (j,expr) ← readBytes ctx live i (code.take size)
    return (j,expr.term,code.drop size)
  let (j,v) ← recoverTerm (readers ctx.entries) ctx.hash ctx.hs live i t
  let rest ← consume (ctx.project (lowerTerm ctx.hs i t).2) code
  return (j,v,rest)

def readSlice (ctx : Context) : Ops → Option (Nat × Nat × Ops)
  | (32,0)::(66,a)::(66,b)::(16,h)::rest => do
    guard (ctx.bytes && ctx.imports[h]? == some .slice && a % 2^32 == 4 && b % 2^32 == 4)
    return (a / 2^32,b / 2^32,rest)
  | _ => none

-- Both arms allocate disjoint scratch ranges. Only locals saved before
-- the branch are in scope at the join.
def decodeFlow (ctx : Context) :
    Nat → List Nat → Flow → Ops → Option (Nat × List Nat × Flow × Ops)
  | i, live, .done, c => some (i,live,.done,c)
  | i, live, .check _ _ a b rest, c => do
    let (j,x,c) ← readTerm ctx live i a c
    let (k,y,(op,0)::(69,0)::(4,64)::c) ← readTerm ctx live j b c | none
    let cmp ← comparisonAt op
    let (err,c) ← guardTail ctx.imports c
    let (w,ls,r,c) ← decodeFlow ctx k live rest c
    return (w,ls,.check cmp err x y r,c)
  | i, live, .word _ _ _ rest, c => do
    let (lo,hi,(16,h)::(33,d)::c) ← readSlice ctx c | none
    guard (ctx.imports[h]? == some .fromBE && d == i)
    let (j,ls,r,c) ← decodeFlow ctx (i+1) live rest c
    return (j,ls,.word d lo hi r,c)
  | i, live, .rejectChild k method _ rest, c => do
    let c ← consume (ctx.project (readBlock i k (.checkTag 77) ++ [.abort none,.endIf])) c
    let (66,w)::(16,empty)::(16,call)::(33,j)::(32,x)::c := c | none
    guard (w == shortSymbol method && ctx.imports[empty]? == some .empty &&
      ctx.imports[call]? == some .invoke && j == i+2 && x == j)
    let c ← consume (ctx.project [.checkBool,.load (.slot j),.ifTrue]) c
    let (err,c) ← guardTail ctx.imports c
    let (endSlot,ls,r,c) ← decodeFlow ctx (i+3) live rest c
    return (endSlot,ls,.rejectChild k method err r,c)
  | i, live, .storeBytes k fresh rest, c => do
    let c ← consume (ctx.project (storeBytes i k fresh)) c
    let (j,ls,r,c) ← decodeFlow ctx (i+fresh.toNat) live rest c
    return (j,ls,.storeBytes k fresh r,c)
  | i, live, .authStored k err dest rest, c => do
    let c ← consume (ctx.project (storedAuth i k err dest)) c
    let (j,ls,r,c) ← decodeFlow ctx (i + if dest.isSome then 5 else 3) live rest c
    return (j,ls,.authStored k err dest r,c)
  | i, live, .boolWrite k rest, (66,key)::(32,0)::(66,d)::(16,h)::(26,0)::c => do
    guard (ctx.boolean && ctx.imports[h]? == some .write && shortSymbol k.key == key)
    let (j,ls,r,c) ← decodeFlow ctx i live rest c
    return (j,ls,.boolWrite ⟨k.key,d,false,false⟩ r,c)
  | _, _, .boolWrite .., _ => none
  | i, live, .actions es rest, c => do
    let len := (ctx.project (effectCode es)).length
    let calls ← requests ctx live len (c.take len) []
    let actions ← calls.mapM (decode ctx.hash (symbols es))
    let (j,ls,r,c) ← decodeFlow ctx i live rest (c.drop len)
    return (j,ls,.actions actions r,c)
  | i, live, .save dest t rest, c => do
    let (j,v,(33,d)::c) ← readTerm ctx live i t c | none
    guard (j == dest && d == j)
    let (k,ls,r,c) ← decodeFlow ctx (j+1) (j::live) rest c
    return (k,ls,.save d v r,c)
  | i, live, .early t, c => do
    let (j,v,(15,0)::c) ← readTerm ctx live i t c | none
    return (j,live,.early v,c)
  | i, live, .branch _ a b hasElse yes no rest, c => do
    let (j,x,c) ← readTerm ctx live i a c
    let (k,y,(op,0)::(4,64)::c) ← readTerm ctx live j b c | none
    let cmp ← comparisonAt op
    let (u,_,t,c) ← decodeFlow ctx k live yes c
    let c ← if hasElse then consume [(5,0)] c else some c
    let (v,_,f,(11,0)::c) ← decodeFlow ctx u live no c | none
    guard (hasElse || f == .done)
    let (w,ls,r,c) ← decodeFlow ctx v live rest c
    return (w,ls,.branch cmp x y hasElse t f r,c)

def readChildArgs (ctx : Context) (live : List Nat) :
    Ops → Option (List Num × Import × Ops)
  | (32,i)::(16,j)::rest => do
    guard (live.contains i && ctx.imports[j]? == some .append)
    let (args,h,c) ← readChildArgs ctx live rest
    return (.slot i::args,h,c)
  | (66,w)::(16,j)::rest => do
    guard (ctx.imports[j]? == some .append)
    let v ← decodeNum ctx.hash (.word w)
    let (args,h,c) ← readChildArgs ctx live rest
    return (v::args,h,c)
  | (16,j)::rest => do return ([],← ctx.imports[j]?,rest)
  | _ => none

def readChild (ctx : Context) (live : List Nat) (method : String) (i : Nat)
    (code : Ops) : Option Exit := do
  let (32,0)::(66,w)::(16,j)::rest := code | none
  guard (ctx.address && shortSymbol method == w && ctx.imports[j]? == some .empty)
  let (args,h,c) ← readChildArgs ctx live rest
  let (33,d)::(32,v)::c := c | none
  guard (d == i && v == i)
  let check : Ops := [(167,0),(65,4),(71,0),(4,64),(0,0),(11,0),(32,i)]
  match h with
  | .invoke =>
    guard (c == check ++ [(11,0)])
    return .child method args
  | .tryInvoke =>
    let rest ← consume ([(66,255),(131,0),(66,3),(81,0),(4,126),(66,2),(5,0),(32,i)]
      ++ check ++ [(11,0)]) c
    match rest with
    | [(11,0)] => some (.optionalChild method args)
    | [(66,2),(82,0),(173,0),(11,0)] => some (.childSucceeded method args)
    | _ => none
  | _ => none

def Flow.wordSlots : Flow → List Nat
  | .word d _ _ rest => d :: rest.wordSlots
  | .check _ _ _ _ rest | .save _ _ rest | .actions _ rest | .storeBytes _ _ rest
  | .boolWrite _ rest | .authStored _ _ _ rest | .rejectChild _ _ _ rest
  | .branch _ _ _ _ _ _ rest => rest.wordSlots
  | _ => []

def decodeBody (m : WasmDecode.Module) (entries : List Entry) (hs : List Op)
    (index : Nat) : Option (Flow × Exit) := do
  let e ← entries[index]?
  let imports ← m.imports.mapM resolveImport
  let ctx : Context := ⟨imports,entries,hs,e.first .address,decide (e.hashSlot < e.params.length),
    e.first .bytes,e.first .boolean,e.hashSlot⟩
  let (locals,raw) ← m.bodies[index]?
  let n := e.params.length
  guard (m.arities[index]? == some n)
  if e.exported then guard (m.exports.contains (e.name,imports.length + index))
  let start := if e.exported then guards e.params else []
  let c ← consume (ctx.project start) (raw.flatMap expandTee)
  let numeric := e.params.zipIdx.filterMap fun ((_,t),i) => if t == .u32 then some i else none
  let (i,live,flow,c) ← decodeFlow ctx n numeric e.flow c
  match e.ret with
  | .forward owner _ method migration =>
    let c ← consume (ctx.project (readBlock i owner (.checkTag 77))) c
    let (err,c) ← guardTail imports c
    let (16,a)::(26,0)::(32,0)::(66,w)::(16,v)::(32,2)::(16,p)::(32,1)::(16,q)::(16,h)::c := c | none
    guard (imports[a]? == some .auth && w == shortSymbol method && imports[v]? == some .empty &&
      imports[p]? == some .append && p == q && imports[h]? == some .invoke)
    let c ← consume (ctx.project [.tee (i+2),.load (.word 2),.checkLength,.load (.slot (i+2)),.drop]) c
    let types := e.params.map Prod.snd
    if c == [(66,2),(11,0)] then
      guard (types == [.address,.address,.fixed 32] && n+locals == i+3)
      return (flow,.forward owner err method none)
    let name ← migration
    let (32,0)::(66,m)::(32,3)::(16,h')::c := c | none
    guard (types == [.address,.address,.fixed 32,.values] && n+locals == i+5 &&
      m == shortSymbol name && h == h' && c == ctx.project (voidCheck (i+3)) ++ [(66,2),(11,0)])
    return (flow,.forward owner err method (some name))
  | .concatSum .. =>
    let (lo,hi,(32,x)::(33,a)::(32,b)::(32,y)::(33,d)::(32,f)::c) ← readSlice ctx c | none
    guard (n + locals == i+3 && flow.wordSlots.contains x && flow.wordSlots.contains y &&
      a == i && b == i && d == i+1 &&
      f == d && c == ctx.project (sumTail i) ++ [(11,0)])
    return (flow,.concatSum lo hi x y)
  | .verify scheme k =>
    guard (n + locals == i+2)
    let c ← consume (ctx.project (verificationKey i k scheme.keySize)) c
    let (32,0)::(32,1)::c := c | none
    let recovered ← match c with
      | [(16,v),(26,0),(66,2),(11,0)] => do
        guard (imports[v]? == some .verifyEd)
        pure Scheme.ed25519
      | [(16,b),(16,v),(26,0),(66,2),(11,0)] => do
        guard (imports[b]? == some .emptyBytes && imports[v]? == some .verifyMl)
        pure Scheme.mlDsa65
      | _ => none
    let size := if recovered == .ed25519 then 64 else 3309
    guard (e.params.map Prod.snd == [.fixed 32,.fixed size,.values])
    return (flow,.verify recovered k)
  | .deploy .. =>
    let [(16,self),(32,h),(32,s),(32,2),(16,create),(11,0)] := c | none
    guard (n + locals == i && e.params.map Prod.snd == [.fixed 32,.fixed 32,.values] &&
      h < 2 && s < 2 && imports[self]? == some .current && imports[create]? == some .deploy)
    return (flow,.deploy h s)
  | .boolRead k _ =>
    let [(66,key),(33,a),(32,b),(66,d),(16,has),(167,0),(4,126),
         (32,x),(66,d'),(16,get),(33,y),(32,z),(66,1),(86,0),(4,64),(0,0),(11,0),
         (32,r),(5,0),(66,v),(11,0),(11,0)] := c | none
    guard (n + locals == i+2 && a == i && b == i && x == i && y == i+1 &&
      z == y && r == y && d == d' && shortSymbol k.key == key && v ≤ 1 &&
      imports[has]? == some .has && imports[get]? == some .get)
    return (flow,.boolRead ⟨k.key,d,false,false⟩ (v == 1))
  | .child method _ | .optionalChild method _ | .childSucceeded method _ =>
    guard (n + locals == i+1)
    return (flow,← readChild ctx live method i c)
  | .result t =>
    let (k,v,[(11,0)]) ← readTerm ctx live i t c | none
    guard (n + locals == k)
    return (flow,.result v)
  | .unit | .unreachableTail =>
    guard (n + locals == i && c == [(66,2),(11,0)])
    if e.ret == .unreachableTail then guard flow.returns
    return (flow,e.ret)

end WasmHost
