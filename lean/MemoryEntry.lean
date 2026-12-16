import WasmMemory

namespace MemoryEntry
open WasmMemory WasmDecode

-- Use the actual guard result to initialize the scratch local on the
-- symbol path. The logical argument represents the original tagged word.
def initial (word : Nat) : Locals := fun i => if i = 0 then word else 0
def frame (arg : Value) (l : Locals) : Frame :=
  {locals := fun i => if i = 0 then some arg else some (.word (l i))}

def start (m : Image) (logging : Bool) (word : Nat) (arg : Value) :
    Option (Value × List (Bytes × String)) := do
  let n := (tagGuard logging).length
  guard (m.code.take n == tagGuard logging && (!logging || m.locals ≥ 1))
  let .ok [] l := block (m.code.take n) [] (initial word) | none
  run m (m.code.drop n) (frame arg l)

theorem guard_ok (m : Image) (logging : Bool) (word : Nat) (arg : Value)
    (code : m.code.take (tagGuard logging).length = tagGuard logging)
    (slots : !logging || m.locals ≥ 1)
    (tag : accepts logging word) :
    start m logging word arg =
      run m (m.code.drop (tagGuard logging).length) (frame arg
        (if logging then update (initial word) 1 (word % 256) else initial word)) := by
  unfold start
  dsimp only
  rw [code,guard_correct]
  simp only [show initial word 0 = word by rfl,tag,↓reduceIte,beq_self_eq_true,slots,Bool.and_self]
  rfl
end MemoryEntry
