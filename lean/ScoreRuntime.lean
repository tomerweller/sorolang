import ScoreRead
namespace ScoreRead
open WasmExecution WasmDecode WasmStorage
open WasmExpr (pack U)
open RemovalRuntime (Host Calls Local layer privateCall host)
open MemberFrames (newMap insert)
open ScoreWrite (Words key points level)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {m : Type → Type} [Monad m] [LawfulMonad m]

def inner (i : Image) (h : Host m) (g : Calls m) : Local m
  | ([],[1],3), [a,p,l] => ScoreWrite.execute i.writer h g a p l
  | _,_ => h.invalid
def outer (i : Image) (h : Host m) (g : Calls m) : Local m
  | ([],[2],2), [a,p] => play (layer h (inner i h g)) (frame i i.helper 13 [a,p]) .ready
  | fn,args => ScoreWrite.dispatch i.writer h g fn args
def execute (i : Image) (h : Host m) (g : Calls m) (a : Nat) :=
  play (layer h (outer i h g)) (frame i i.main 59 [a]) .ready

variable {i : Image} {h : Host m} {g : Calls m} {o : Words} {v s : m Unit}
theorem install (ok : accepts i = true) (p : U)
    (c : ScoreWrite.Laws h g o i.writer.ptr (pack p.val) (pack 0) v s) :
    outer i h g migrate [o.user,pack p.val] = (do v; s; pure o.full) := by
  obtain ⟨writer,_,run⟩ := sound ok
  let f := inner i h g
  change play (layer h f) (frame i i.helper 13 [o.user,pack p.val]) .ready = _
  rw [run,migrating,privateCall _ _ _ rfl]
  have eq : f setter [o.user,pack p.val,pack 0] = (do v; s; pure 2) :=
    ScoreWrite.agreement writer c (by unfold pack; omega) (by decide)
  simp only [eq,bind_assoc,pure_bind,ScoreWrite.record,play,host h f newMap (by decide),
    host h f insert (by decide),c.blank,c.points,c.level]

theorem pair (valid : CheckedRole.Valid i.writer.helper)
    (vector : ∀ xs, g.vector xs = pure (o.vec xs))
    (user : o.user < 2^64) (x : Nat) (hx : x < 2^64) (k : Nat → Trace) :
    play (layer h (outer i h g)) (.request IndexedFrames.pair [x,o.user] k) .ready =
      play (layer h (outer i h g)) (k (o.vec [x,o.user])) .ready := by
  have bound : ∀ j, j < 2 → CheckedRole.localArgs [x,o.user] j < 2^64 := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact hx
    · exact user
  obtain ⟨out,exec,words,_⟩ := WasmKeyMemory.checked valid _ (fun _ => 0) bound
  rw [privateCall _ _ _ rfl]
  have eq : outer i h g IndexedFrames.pair [x,o.user] = pure (o.vec [x,o.user]) := by
    simp only [outer,IndexedFrames.pair,ScoreWrite.dispatch,↓reduceIte,RemovalRuntime.keyCall,
      exec,List.length_cons,List.length_nil,true_and,words,vector]
    rfl
  rw [eq,pure_bind]
end ScoreRead
