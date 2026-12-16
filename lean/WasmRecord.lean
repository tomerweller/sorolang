import WasmHost

namespace WasmRecord
open WasmHost WasmExpr

-- A record with two short, ordered symbol fields. The baseline values
-- and update operands are recovered separately from the two bodies.
structure Schema where
  record : Bytes
  first : String
  second : String
  cell : Cell
  getter : Bytes
  setter : Bytes
  param : Bytes

structure Plan where
  a : Nat
  b : Nat
  deriving DecidableEq

def spec (s : Schema) : Bytes :=
  let field := fun (n : String) => be32 0 ++ xdrName n.toUTF8.toList ++ be32 4
  let writer : Entry := ⟨s.setter,[],true,[(s.param,.u32)],.done,.result (.num (.slot 0))⟩
  metadata (be32 1 ++ be32 0 ++ be32 0 ++ xdrName s.record ++ be32 2 ++
    field s.first ++ field s.second ++ be32 0 ++ be32 0 ++ xdrName s.getter ++
    be32 0 ++ be32 1 ++ be32 2000 ++ xdrName s.record ++ writer.spec)

def construct (s : Schema) (a b : Atom) : List Instr :=
  [.call .emptyMap,.load (.word (shortSymbol s.first)),.load a,.call .mapPut,
    .load (.word (shortSymbol s.second)),.load b,.call .mapPut]

def binary (s : Schema) (p : Plan) : Bytes :=
  let get := readBlock 0 s.cell (.checkTag 76) ++
    construct s (.word (pack p.a)) (.word (pack p.b)) ++ [.endIf]
  let write := guards [(s.param,.u32)] ++
    [.localCall 0,.load (.word (shortSymbol s.first)),.call .mapGet,.tee 1,.checkU32,
      .load (.slot 1),.unpack,.load (.slot 0),.unpack,.arithmetic .add 2,.save 3] ++
    argument s.cell.arg ++ construct s (.slot 3) (.slot 0) ++
    [.load (.word s.cell.durability),.call .write,.drop,.load (.slot 3)]
  assemble [(2,get),(3,write)] [0,1] [(s.getter,0),(s.setter,1)] [] (spec s)

def read (s : Schema) (bs : Bytes) : Option Plan := do
  let m ← WasmDecode.parse bs
  let hs ← m.imports.mapM resolveImport
  guard (m.arities == [0,1] && m.exports == [(s.getter,hs.length),(s.setter,hs.length+1)])
  let [(2,get),(3,write)] := m.bodies | none
  let code := fun (xs : List Instr) => xs.flatMap (ops hs 2)
  let [(16,m0),(66,k),(66,x),(16,p),(66,l),(66,y),(16,q),(11,0),(11,0)] ←
    consume (code (readBlock 0 s.cell (.checkTag 76))) get | none
  guard (hs[m0]? == some .emptyMap && hs[p]? == some .mapPut && p == q &&
    k == shortSymbol s.first && l == shortSymbol s.second && x % 2^32 == 4 && y % 2^32 == 4)
  let (16,g)::(66,key)::(16,field)::tail ← consume (u32Guard 0) write | none
  guard (g == hs.length && key == k && hs[field]? == some .mapGet)
  let tail ← consume (code [.tee 1,.checkU32,.load (.slot 1),.unpack,.load (.slot 0),.unpack]) tail
  let tail ← consume (arithmeticOps .add 2 ++ [(33,3)]) tail
  let [(16,m1),(66,k'),(32,3),(16,p'),(66,l'),(32,0),(16,q'),(66,d),(16,w),(26,0),(32,3),(11,0)] ←
    consume (code (argument s.cell.arg)) tail | none
  guard (m1 == m0 && k' == k && l' == l && p' == p && q' == q &&
    d == s.cell.durability && hs[w]? == some .write)
  return ⟨x / 2^32,y / 2^32⟩

end WasmRecord
