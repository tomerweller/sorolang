import RegistryLoop
import RegistrySource
namespace RegistryFold
open WasmDecode WasmExecution
open SingletonSeeds (module call)
open EmptySeeds (lengthFn itemFn)
open MemberFrames (newMap insert)
open LookupFrames (token mode found)
open WasmExpr (pack)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
structure Image where
  imports : List Import
  slots : Slots
  suffix : Ops
def seed (p : Slots) : Ops :=
  [(16,p.empty),(66,token),(32,0),(16,p.add),(66,mode),(32,2),(16,p.add),
   (66,found),(66,0),(16,p.add),(33,9),(32,8),(16,p.len)] ++ loop p
def decode (idx cb : Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let is := d.imports
  let n := is.length
  let f ← d.lookup (n+idx)
  let g ← d.lookup (n+cb)
  guard (f.arity == 3 && g.arity == 3 && f.code.1 == 13 && is.all (fun fn => !fn.1.isEmpty))
  let slots := Slots.mk (is.idxOf lengthFn) (is.idxOf itemFn) (n+cb)
    (is.idxOf RenounceFrames.lookup) (is.idxOf MemberFrames.fail)
    (is.idxOf newMap) (is.idxOf insert)
  return ⟨is ++ List.replicate cb ([],[255],0) ++ [step],slots,f.code.2.drop 53⟩
def accepts (i : Image) :=
  let p := i.slots
  let is := i.imports
  is[p.len]? == some lengthFn && is[p.get]? == some itemFn && is[p.cb]? == some step &&
    is[p.field]? == some RenounceFrames.lookup && is[p.fail]? == some MemberFrames.fail &&
    is[p.empty]? == some newMap && is[p.add]? == some insert && i.suffix == seed p ++ [(11,0)]
def execute (i : Image) (n : Nat) (l : Locals) :=
  frames (module i.imports) (n*23+62) [] i.suffix.dropLast [] l
def requests (a : Nat) (r : Bool) (v : Nat) (k : Nat → Nat → Trace) :=
  Trace.request newMap [] fun m => .request insert [m,token,a] fun u =>
    .request insert [u,mode,r.toNat] fun t => .request insert [t,found,0] fun s =>
      .request lengthFn [v] (k s)
theorem args (m : Module) (f k j a : Nat) (rest : Ops) (l : Locals) :
    frames m (f+2) [] ((66,k)::(32,j)::rest) [a] l = frames m f [] rest [l j,k,a] l := rfl
theorem initBit (m : Module) (f a : Nat) (rest : Ops) (l : Locals) :
    frames m (f+2) [] ((66,found)::(66,0)::rest) [a] l = frames m f [] rest [0,found,a] l := rfl
theorem store (m : Module) (f a : Nat) (rest : Ops) (l : Locals) :
    frames m (f+2) [] ((33,9)::(32,8)::rest) [a] l = frames m f [] rest [l 8] (update l 9 a) := rfl
theorem sound {i : Image} (ok : accepts i = true) (n : Nat) (bound : n < 2^32)
    (l : Locals) (r : Bool) (hr : l 2 = r.toNat) :
    ∃ k, execute i n l = requests (l 0) r (l 8) k ∧
      ∀ s, k s (pack n) = walk r (l 8) n 0 s := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨len,get⟩,cb⟩,field⟩,fail⟩,empty⟩,add⟩,body⟩ := ok
  have h : Links i.imports i.slots := ⟨len,get,cb,field,fail,empty,add⟩
  let p := i.slots
  let f := n*23
  refine ⟨fun s w => frames (module i.imports) (f+49) [] (loop p) [w] (update l 9 s),?_,?_⟩
  · simp only [execute,body,List.dropLast_concat,requests]
    refine (call empty (f+61) [] ((seed p).drop 1) [] [] l rfl).trans ?_
    apply congrArg (Trace.request _ _)
    funext m
    refine (args _ (f+59) token 0 m ((seed p).drop 3) l).trans ?_
    refine (call add (f+58) [] ((seed p).drop 4) [l 0,token,m] [] l rfl).trans ?_
    apply congrArg (Trace.request _ _)
    funext u
    refine (args _ (f+56) mode 2 u ((seed p).drop 6) l).trans ?_
    refine (call add (f+55) [] ((seed p).drop 7) [l 2,mode,u] [] l rfl).trans ?_
    rw [hr]
    apply congrArg (Trace.request _ _)
    funext t
    refine (initBit _ (f+53) t ((seed p).drop 9) l).trans ?_
    refine (call add (f+52) [] ((seed p).drop 10) [0,found,t] [] l rfl).trans ?_
    apply congrArg (Trace.request _ _)
    funext s
    refine (store _ (f+50) s ((16,p.len)::loop p) l).trans ?_
    exact call len (f+49) [] (loop p) [l 8] [] (update l 9 s) rfl
  · intro s
    exact (start _ p (f+44) n (update l 9 s)).trans
      (loop_run r (exec i.imports p) (done h r) (more h) (l 8) (walk r (l 8))
        (fun _ _ => by rw [walk]) (fun _ _ _ => by rw [walk])
        n 0 n s _ (Nat.zero_add _) bound rfl rfl rfl rfl hr)
theorem ends (r : Bool) (v n j a : Nat) : RankFrames.Ends (walk r v n j a) := by
  induction n generalizing j a with
  | zero =>
    refine .request fun _ _ => ?_
    split
    · exact .trap
    split
    · exact .request fun _ _ => .trap
    · exact .result
  | succ n ih =>
    refine .request fun _ _ => ?_
    split
    · exact .request fun _ _ => ih _ _
    · exact .trap
end RegistryFold
