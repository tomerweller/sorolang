import LookupFrames
import CountryRead
namespace LookupFrames
open WasmDecode WasmExecution
open RankFrames (Ends)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
structure Image where
  slots : Slots
  imports : List Import
  body : Body
def decode (r : Bool) (index step : Nat) (qs : Nat × Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let is := d.imports
  let n := is.length
  let f ← d.lookup (n+step)
  let q ← d.exports.lookup (CountryRead.name r).toUTF8.toList
  guard (f.arity == 3 && q == n+(if r then qs.2 else qs.1) && is.all (fun fn => !fn.1.isEmpty))
  let p := Slots.mk (is.idxOf RenounceFrames.lookup) (is.idxOf MemberFrames.newMap)
    (is.idxOf MemberFrames.insert) (n+index) (n+qs.1) (n+qs.2)
  let names := [(p.decode,code),(p.allow,allowed),(p.restrict,restricted)]
  let slots := is ++ d.arities.zipIdx.map fun (arity,j) =>
    let key := (names.lookup (n+j)).getD ([],[255],0)
    (key.1,key.2.1,arity)
  return ⟨p,slots,f.code⟩
def accepts (i : Image) :=
  let is := i.imports
  let p := i.slots
  is[p.get]? == some RenounceFrames.lookup && is[p.empty]? == some MemberFrames.newMap &&
    is[p.add]? == some MemberFrames.insert && is[p.decode]? == some code &&
    is[p.allow]? == some allowed && is[p.restrict]? == some restricted &&
    i.body == (9,ops p ++ [(11,0)])
def execute (i : Image) (a x j : Nat) :=
  run i.imports 72 i.body.2.dropLast [] (CheckedRole.localArgs [a,x,j])
theorem sound {i : Image} (ok : accepts i = true) (a x j : Nat) :
    execute i a x j = requests a x := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨get,empty⟩,add⟩,dec⟩,allow⟩,restrict⟩,body⟩ := ok
  simp only [execute,body,List.dropLast_concat]
  exact runs ⟨get,empty,add,dec,allow,restrict⟩ (CheckedRole.localArgs [a,x,j])
theorem rebuildEnds (a b : Nat) : Ends (rebuilt a b) := by
  refine .request fun _ _ => .request fun _ _ => ?_
  split
  · refine .request fun _ _ => .request fun _ _ => ?_
    split
    · exact .trap
    · exact .request fun _ _ => .request fun _ _ => .result
  · exact .trap
theorem finishes {i : Image} (ok : accepts i = true) (a x j : Nat) : Ends (execute i a x j) := by
  rw [sound ok]
  refine .request fun _ _ => ?_
  split
  · refine .request fun _ _ => .request fun _ _ => ?_
    split
    · exact .trap
    split
    · refine .request fun _ _ => ?_
      split
      · exact .trap
      refine .request fun _ _ => ?_
      split
      · exact .request fun _ _ => rebuildEnds _ _
      · exact .trap
    · exact rebuildEnds _ _
  · exact .trap
end LookupFrames
