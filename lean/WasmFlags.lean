import WasmIncrement

namespace WasmFlags
open WasmExecution WasmDecode WasmStorage
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def imports := WasmIncrement.links []
def getter (k : Nat) (d : Bool) : Ops :=
  [(66,k),(34,0),(66,2),(16,0),(167,0),(4,126),(32,0),(66,2),(16,1),
   (34,1),(66,1),(86,0),(4,64),(0,0),(11,0),(32,1),(5,0),(66,d.toNat),(11,0),(11,0)]
def setter (k : Nat) : Ops :=
  [(32,0),(66,1),(86,0),(4,64),(0,0),(11,0),(66,k),(32,0),(66,2),(16,2),(26,0),(66,2),(11,0)]
def image (getName setName : Bytes) (k : Nat) (d : Bool) : Module :=
  ⟨imports,[0,1],[(getName,3),(setName,4)],[(2,getter k d),(0,setter k)]⟩

def read (k : Nat) (d : Bool) : Trace :=
  .request hasKey [k,2] fun present =>
    if present % 2^32 = 0 then .result d.toNat else
      .request fetch [k,2] fun w =>
        if (if w > 1 then 1 else 0 : Nat) = 0 then .result w else .trap

def write (k w : Nat) : Trace :=
  if (if w > 1 then 1 else 0 : Nat) = 0 then .request put [k,w,2] fun _ => .result 2
  else .trap

theorem get_run (a b : Bytes) (k : Nat) (d : Bool) :
    invoke (image a b k d) a [] = read k d := by
  have lookup : ([(a,3),(b,4)] : List Export).lookup a = some 3 := by simp
  unfold invoke image
  rw [lookup]
  rfl

theorem set_run (a b : Bytes) (ne : a ≠ b) (k w : Nat) (d : Bool) :
    invoke (image a b k d) b [w] = write k w := by
  have lookup : ([(a,3),(b,4)] : List Export).lookup b = some 4 := by
    simp [List.lookup,show (b == a) = false by simp [Ne.symm ne]]
  unfold invoke image
  rw [lookup]
  rfl

theorem finishes (k w : Nat) (d : Bool) :
    Terminates (fun _ _ _ => True) (read k d) ∧ Terminates (fun _ _ _ => True) (write k w) := by
  unfold read write
  constructor <;> repeat' first | exact .trap | exact .result | apply Terminates.request; intro v _ | split

variable {m : Type → Type} [Monad m]
structure Access (m : Type → Type) where
  load : Nat → m (Option Bool)
  save : Nat → Bool → m Unit
  invalid : {α : Type} → m α

def runtime (h : Access m) : Runtime m (Option (Nat × Bool)) where
  call fn args old := match fn,args with
    | ([108],[48],2),[k,2] => do
      let value ← h.load k
      pure (value.isSome.toNat,value.map (k,·))
    | ([108],[49],2),[k,2] => do
      let some (key,v) := old | h.invalid
      if key = k then pure (v.toNat,none) else h.invalid
    | ([108],[95],3),[k,w,2] => do
      if w > 1 then h.invalid
      h.save k (w == 1)
      pure (2,none)
    | _,_ => h.invalid
  invalid := h.invalid
  trap := h.invalid

variable [LawfulMonad m]
theorem load_ok (h : Access m) (k : Nat) (d : Bool) :
    play (runtime h) (read k d) none = (do let x ← h.load k; pure (x.getD d).toNat) := by
  simp only [read,play,runtime,hasKey,fetch,bind_assoc,pure_bind]
  apply congrArg (fun f => h.load k >>= f)
  funext x
  cases x with
  | none => rfl
  | some v => cases v <;> simp [play]

theorem save_ok (h : Access m) (k : Nat) (v : Bool) :
    play (runtime h) (write k v.toNat) none = (do h.save k v; pure 2) := by
  cases v <;> simp [write,play,runtime,put]
end WasmFlags
