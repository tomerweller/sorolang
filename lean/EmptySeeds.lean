import WasmFrames
import ScoreRead
namespace EmptySeeds
open WasmDecode WasmExecution WasmStorage
open WasmExpr (pack shortSymbol)
open CheckedView (vector push)
open CheckedAdmin (key)
open MemberFrames (fail errorWord)
open SetterFrames (write)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def lengthFn : Import := ([118],[51],1)
def itemFn : Import := ([118],[49],2)

-- Both discarded folds start at packed index zero. The only length
-- reply admitted for each freshly allocated input vector is packed zero.
def iteration (vec acc idx limit tmp step : Nat) : Ops :=
  [(32,idx),(32,limit),(90,0),(13,1),(32,acc),(32,vec),(32,idx),(16,13),
   (34,tmp),(66,255),(131,0),(66,77),(82,0),(4,64),(0,0),(11,0),(32,tmp),
   (32,idx),(16,step),(33,acc),(32,idx),(66,2^32),(124,0),(33,idx),(12,0)]
def loop (vec acc idx limit tmp step : Nat) (tail : Ops) :=
  [(33,limit),(66,pack 0),(33,idx),(2,64),(3,64)] ++
    iteration vec acc idx limit tmp step ++ [(11,0),(11,0),(32,acc),(26,0)] ++ tail
def last (j : Nat) : Ops :=
  [(32,3),(33,10),(66,shortSymbol "executor"),(33,11),(32,10),(16,12)] ++
    loop 10 11 12 13 14 j [(66,2)]
def folds (j k : Nat) : Ops :=
  [(32,1),(33,5),(32,2),(33,6),(32,5),(16,12)] ++ loop 5 6 7 8 9 j (last k)

def imports : List Import :=
  [vector,MemberFrames.newMap,MemberFrames.insert,write,hasKey,fetch,ScoreRead.lookup,
   ManagerUpgrade.len,fail,CheckedAdmin.auth,ManagerUpgrade.install,push,lengthFn,itemFn]
def module (rest : List Import) : Module := ⟨imports ++ rest,[],[],[]⟩

theorem exit (m : Module) (f vec acc idx limit tmp step : Nat) (tail : Ops)
    (l : Locals) (ne : idx ≠ limit) :
    frames m (f+11) [] (loop vec acc idx limit tmp step tail) [pack 0] l =
      frames m f [] tail [] (update (update l limit (pack 0)) idx (pack 0)) := by
  let t := update (update l limit (pack 0)) idx (pack 0)
  let body := iteration vec acc idx limit tmp step
  let after := (32,acc)::(26,0)::tail
  let labels : List Label := [⟨true,body,[]⟩,⟨false,(3,64)::(body ++ [(11,0)]),after⟩]
  refine Eq.trans (b := if (if t idx ≥ t limit then 1 else 0 : Nat) = 0 then
    frames m (f+2) labels (body.drop 4) [] t else frames m (f+2) [] after [] t) ?_ ?_
  · rfl
  have ge : t idx ≥ t limit := by simp [t,update,Ne.symm ne]
  rw [ite_eq_left ge]
  rfl

def Valid := Terminates (fun fn _ w => fn = lengthFn → w = pack 0)

theorem empty (rest : List Import) (j k : Nat) (l : Locals) :
    ∃ resume, frames (module rest) 37 [] (folds j k) [] l =
      .request lengthFn [l 1] resume ∧
      ∃ done, resume (pack 0) = .request lengthFn [l 3] done ∧ done (pack 0) = .result 2 := by
  let m := module rest
  let a := update (update l 5 (l 1)) 6 (l 2)
  let b := update (update a 8 (pack 0)) 7 (pack 0)
  let c := update (update b 10 (l 3)) 11 (shortSymbol "executor")
  refine ⟨fun w => frames m 31 [] (loop 5 6 7 8 9 j (last k)) [w] a,?_,
    fun w => frames m 14 [] (loop 10 11 12 13 14 k [(66,2)]) [w] c,?_,?_⟩
  · rfl
  · refine Eq.trans (exit m 20 5 6 7 8 9 j (last k) a (by decide)) ?_
    rfl
  · refine Eq.trans (exit m 3 10 11 12 13 14 k [(66,2)] c (by decide)) ?_
    rfl

def save (j k : Nat) : Ops := [(16,0),(66,key),(16,11),(32,0),(66,2),(16,3),(26,0)] ++ folds j k
def init (j k : Nat) : Ops :=
  [(16,0),(66,key),(16,11),(34,4),(66,2),(16,4),(80,0),(69,0),(4,64),
   (66,errorWord 2006),(16,8),(0,0),(11,0)] ++ save j k

def store (a : Nat) (tail : Trace) := AcceptFrames.chief fun x =>
  .request write [x,a,2] fun _ => tail
theorem save_step (rest : List Import) (tail : Ops) (l : Locals) (f : Nat) :
    frames (module rest) (f+7) [] ([(16,0),(66,key),(16,11),(32,0),(66,2),(16,3),(26,0)]
      ++ tail) [] l = store (l 0) (frames (module rest) f [] tail [] l) := by rfl

theorem saved (rest : List Import) (j k : Nat) (l : Locals) :
    frames (module rest) 44 [] (save j k) [] l =
      store (l 0) (frames (module rest) 37 [] (folds j k) [] l) := save_step rest _ l 37

theorem checked (rest : List Import) (j k : Nat) (l : Locals) (b : Nat) :
    frames (module rest) 47 [] ([(80,0),(69,0),(4,64),(66,errorWord 2006),(16,8),
      (0,0),(11,0)] ++ save j k) [b] l =
      if b = 0 then frames (module rest) 44 [] (save j k) [] l else TransferBranches.abort 2006 := by
  refine Eq.trans (b := if (if (if b = 0 then 1 else 0 : Nat) = 0 then 1 else 0 : Nat) = 0
    then frames (module rest) 44 [] (save j k) [] l else TransferBranches.abort 2006) ?_ ?_
  · rfl
  by_cases eq : b = 0 <;> simp [eq]

theorem prefix_run (rest : List Import) (j k : Nat) (l : Locals) :
    frames (module rest) 53 [] (init j k) [] l =
      AcceptFrames.chief fun x => .request hasKey [x,2] fun b =>
        if b = 0 then store (l 0) (frames (module rest) 37 [] (folds j k) [] (update l 4 x))
        else TransferBranches.abort 2006 := by
  refine Eq.trans (b := AcceptFrames.chief fun x => .request hasKey [x,2] fun b =>
    frames (module rest) 47 [] ([(80,0),(69,0),(4,64),(66,errorWord 2006),(16,8),
      (0,0),(11,0)] ++ save j k) [b] (update l 4 x)) ?_ ?_
  · rfl
  simp only [checked,saved]
  rfl
end EmptySeeds
