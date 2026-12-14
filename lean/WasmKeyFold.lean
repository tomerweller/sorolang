import WasmHost

namespace WasmKeyFold
open WasmExpr WasmHost

structure Names where
  verify : Bytes
  canonical : Bytes
  batch : Bytes
  payload : Bytes
  key : Bytes
  sig : Bytes
  single : Bytes
  keys : Bytes

def spec (n : Names) : Bytes :=
  let fn := fun (name : Bytes) (params : List (Bytes × Bytes)) (result : Bytes) =>
    be32 0 ++ be32 0 ++ xdrName name ++ be32 params.length ++
    params.flatMap (fun (p,t) => be32 0 ++ xdrName p ++ t) ++ be32 1 ++ result
  let fixed := fun size => be32 1006 ++ be32 size
  WasmHost.metadata (
    fn n.verify [(n.payload,be32 14),(n.key,fixed 32),(n.sig,fixed 64)] (be32 1) ++
    fn n.canonical [(n.single,fixed 32)] (be32 14) ++
    fn n.batch [(n.keys,be32 1002 ++ fixed 32)] (be32 1002 ++ be32 14))

structure Plan where
  key : Nat
  payload : Nat
  sig : Nat
  width : Nat
  deriving DecidableEq

def tag (i t : Nat) : Ops :=
  [(32,i),(66,255),(131,0),(66,t),(82,0),(4,64),(0,0),(11,0)]

def sizeGuard (size : Nat) : Ops :=
  [(16,0),(66,pack size),(82,0),(4,64),(0,0),(11,0)]

def read (n : Names) (bs : Bytes) : Option Plan := do
  let m ← WasmDecode.parse bs
  guard (bs.drop (bs.length - (spec n).length) == spec n)
  guard (m.imports == [([98],[56],1),([99],[48],3),([118],[54],2),
    ([118],[95],0),([118],[51],1),([118],[49],2)])
  guard (m.arities == [3,1,3,1] && m.exports == [(n.verify,6),(n.canonical,7),(n.batch,9)])
  let [(0,verify),(0,single),(0,callback),(5,batch)] := m.bodies | none
  let [(32,k),(32,p),(32,s),(16,1),(26,0),(66,1),(11,0)] ← consume
    (tag 0 72 ++ [(32,1)] ++ sizeGuard 32 ++ [(32,2)] ++ sizeGuard 64) verify | none
  let (32,0)::(16,0)::(66,w)::_ := single | none
  let width := w / 2^32
  guard (single == [(32,0)] ++ sizeGuard width ++ [(32,0),(11,0)])
  guard (callback == [(32,0),(32,1),(16,7),(16,2),(11,0)])
  -- locals 1..5 are input, accumulator, tagged index, bound and element.
  guard (batch == tag 0 75 ++
    [(32,0),(33,1),(16,3),(33,2),(32,1),(16,4),(33,4),(66,4),(33,3),
     (2,64),(3,64),(32,3),(32,4),(90,0),(13,1),
     (32,2),(32,1),(32,3),(16,5),(34,5)] ++ sizeGuard width ++
    [(32,5),(32,3),(16,8),(33,2),(32,3),(66,2^32),(124,0),(33,3),
     (12,0),(11,0),(11,0),(32,2),(11,0)])
  return ⟨k,p,s,width⟩

-- The unconsumed suffix represents the input starting at the tagged
-- cursor. A premature exit, out-of-range read or failed width guard traps.
def loop (width bound : Nat) : List Bytes → Nat → List Bytes → Option (List Bytes)
  | [],i,acc => if i ≥ bound then some acc else none
  | x::xs,i,acc =>
    if i ≥ bound then some acc else if x.length != width then none else
      loop width bound xs ((i+2^32) % 2^64) (acc ++ [x])

theorem loop_correct (xs : List Bytes) (i n : Nat) (acc : List Bytes)
    (len : i + xs.length = n) (bound : n < 2^32) :
    loop 32 (pack n) xs (pack i) acc =
      if xs.all (fun x => x.length == 32) then some (acc ++ xs) else none := by
  induction xs generalizing i acc with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    simp [loop,len]
  | cons x xs ih =>
    simp only [List.length_cons] at len
    have lt : ¬pack i ≥ pack n := by unfold pack; omega
    have step : (pack i + 2^32) % 2^64 = pack (i+1) := by
      unfold pack
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [loop,ite_eq_right lt,step]
    by_cases h : x.length = 32
    · simp [h,ih (i+1) (acc ++ [x]) (by omega)]
    · simp [h]

end WasmKeyFold
