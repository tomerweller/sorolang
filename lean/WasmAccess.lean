import WasmStorage

namespace WasmAccess
open WasmExecution WasmDecode WasmStorage
open WasmExpr (pack U)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def links := [put,hasKey,fetch]
def setter (k : Nat) : Ops := WasmExpr.u32Guard 0 ++
  [(66,k),(32,0),(66,2),(16,0),(26,0),(66,2),(11,0)]
def getter (k : Nat) : Ops := [
  (66,k),(34,0),(66,2),(16,1),(167,0),(4,126),
  (32,0),(66,2),(16,2),(34,1),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0),
  (32,1),(5,0),(0,0),(11,0),(11,0)]

def writeTrace (k w : Nat) : Trace :=
  .request put [k,w,2] fun _ => .result 2

def readTrace (k : Nat) : Trace :=
  .request hasKey [k,2] fun b =>
    if b % 2^32 = 0 then .trap else
      .request fetch [k,2] fun w =>
        if (if w % 2^32 = 4 then 0 else 1 : Nat) = 0 then .result w else .trap

theorem write_run (k w : Nat) :
    run links (setter k).length (setter k).dropLast [] (fun i => [w][i]?.getD 0) =
      if (if w % 2^32 = 4 then 0 else 1 : Nat) = 0 then writeTrace k w else .trap := by rfl

theorem read_run (k : Nat) :
    run links (getter k).length (getter k).dropLast [] (fun _ => 0) = readTrace k := by rfl

theorem tag (x : Nat) : pack x % 2^32 = 4 := by unfold pack; omega

variable {m : Type → Type} [Monad m]

theorem handle_write (h : Host m) (k x : Nat) :
    handle h (writeTrace k (pack x)) none = (do h.write k x; pure 2) := by
  have payload : pack x / 2^32 = x := by unfold pack; omega
  simp only [writeTrace,handle,respond,put,tag,payload,↓reduceIte]

def required (h : Host m) : Option U → m Nat
  | none => h.overflow
  | some x => pure (pack x.val)

theorem handle_read (h : Host m) (k : Nat) :
    handle h (readTrace k) none = (h.read k >>= required h) := by
  rw [readTrace,handle]
  unfold respond hasKey
  apply congrArg (fun f => h.read k >>= f)
  funext old
  cases old with
  | none => rfl
  | some x =>
    simp [handle,respond,fetch,required]
    rw [tag,ite_eq_left rfl,handle]

theorem finishes (k w : Nat) :
    Terminates (fun _ _ _ => True) (writeTrace k w) ∧
    Terminates (fun _ _ _ => True) (readTrace k) := by
  unfold writeTrace readTrace
  constructor <;> repeat' first
    | exact .trap
    | exact .result
    | apply Terminates.request; intro v _
    | split
end WasmAccess
