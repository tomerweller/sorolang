import WasmExecution
import WasmExpr

namespace WasmKeyMemory
open WasmDecode WasmExecution

-- A one-page memory. Out-of-bounds writes trap before any byte changes.
abbrev Memory := Nat → UInt8

def write (mem : Memory) (ptr word : Nat) : Memory := fun i =>
  if ptr ≤ i ∧ i < ptr + 8 then ((word / 256^(i-ptr)) % 256).toUInt8 else mem i

def load (mem : Memory) (ptr : Nat) : Nat :=
  (List.range 8).foldr (fun i acc => (mem (ptr+i)).toNat + 256 * acc) 0

theorem outside (mem : Memory) (ptr word i : Nat) (h : i < ptr ∨ ptr+8 ≤ i) :
    write mem ptr word i = mem i := by
  rw [write,ite_eq_right (by omega)]

theorem before (mem : Memory) (ptr word i : Nat) (h : i+8 ≤ ptr) :
    load (write mem ptr word) i = load mem i := by
  unfold load
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.foldr_cons,List.foldr_nil]
  repeat' rw [outside mem ptr word _ (by omega)]

theorem readback (mem : Memory) (ptr word : Nat) (valid : word < 2^64) :
    load (write mem ptr word) ptr = word := by
  have byte (i : Nat) (hi : i < 8) :
      (write mem ptr word (ptr+i)).toNat = word / 256^i % 256 := by
    rw [write,ite_eq_left (by omega),Nat.add_sub_cancel_left]
    simp
  unfold load
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.foldr_cons,List.foldr_nil,byte 0 (by decide),byte 1 (by decide),
    byte 2 (by decide),byte 3 (by decide),byte 4 (by decide),byte 5 (by decide),
    byte 6 (by decide),byte 7 (by decide)]
  omega

def fromMemory : Import := ([118],[103],2)

-- The helpers end with an import call. Expose the updated memory to the
-- host at that request, before any subsequent helper can reuse the buffer.
inductive Result where
  | trap
  | invalid
  | request (fn : Import) (args : List Nat) (mem : Memory)

def execute (imports : List Import) (l : Locals) : Ops → List Nat → Memory → Result
  | (55,0)::tail, w::ptr::stack, mem =>
    if ptr+8 ≤ 65536 then execute imports l tail stack (write mem ptr w) else .trap
  | [(16,i),(11,0)], [n,p], mem =>
    match imports[i]? with
    | some fn => if fn.2.2 = 2 then .request fn [p,n] mem else .invalid
    | none => .invalid
  | op::tail, stack, mem =>
    match next Outcome.ok op stack l with
    | .ok s l' => execute imports l' tail s mem
    | .trap => .trap
    | .invalid => .invalid
  | [], _, _ => .invalid

def store (ptr i : Nat) : Ops := [(65,ptr),(32,i),(55,0)]
def invoke (ptr n idx : Nat) : Ops :=
  [(66,WasmExpr.pack ptr),(66,WasmExpr.pack n),(16,idx),(11,0)]

theorem store_step (imports : List Import) (l : Locals) (mem : Memory)
    (ptr i : Nat) (tail : Ops) :
    execute imports l (store ptr i ++ tail) [] mem =
      if ptr+8 ≤ 65536 then execute imports l tail [] (write mem ptr (l i)) else .trap := by
  rfl

theorem call_step {imports : List Import} {idx : Nat} (link : imports[idx]? = some fromMemory)
    (l : Locals) (mem : Memory) (ptr n : Nat) :
    execute imports l (invoke ptr n idx) [] mem =
      .request fromMemory [WasmExpr.pack ptr,WasmExpr.pack n] mem := by
  simp only [invoke,execute,next,link,fromMemory,↓reduceIte]

def slice (mem : Memory) : Nat → Nat → List Nat
  | _, 0 => []
  | ptr, n+1 => load mem ptr :: slice mem (ptr+8) n

def stores : Nat → List Nat → Ops → Ops
  | _, [], tail => tail
  | ptr, i::is, tail => store ptr i ++ stores (ptr+8) is tail

theorem stores_run (imports : List Import) (l : Locals) (mem : Memory) (tail : Ops)
    (ptr : Nat) (is : List Nat) (ok : ptr + 8 * is.length ≤ 65536)
    (valid : ∀ i ∈ is, l i < 2^64) :
    ∃ out, execute imports l (stores ptr is tail) [] mem = execute imports l tail [] out ∧
      slice out ptr is.length = is.map l ∧
      ∀ j, j < ptr → out j = mem j := by
  induction is generalizing ptr mem with
  | nil => exact ⟨mem,rfl,rfl,fun _ _ => rfl⟩
  | cons i is ih =>
    rw [List.length_cons] at ok
    rw [stores,store_step,ite_eq_left (by omega)]
    obtain ⟨out,eq,read,unchanged⟩ := ih (write mem ptr (l i)) (ptr+8) (by omega)
      (fun j hj => valid j (by simp [hj]))
    refine ⟨out,eq,?_,?_⟩
    · have keep : load out ptr = load (write mem ptr (l i)) ptr := by
        unfold load
        rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
        simp only [List.foldr_cons,List.foldr_nil]
        repeat' rw [unchanged _ (by omega)]
      rw [List.length_cons,slice,keep,readback _ _ _ (valid i (by simp)),read]
      rfl
    · intro j hj
      rw [unchanged j (by omega),outside _ _ _ _ (.inl hj)]

theorem helper {imports : List Import} {idx : Nat} (link : imports[idx]? = some fromMemory)
    (l : Locals) (mem : Memory) (ptr n : Nat) (ok : ptr+8*n ≤ 65536)
    (valid : ∀ i, i < n → l i < 2^64) :
    ∃ out, execute imports l (stores ptr (List.range n) (invoke ptr n idx)) [] mem =
      .request fromMemory [WasmExpr.pack ptr,WasmExpr.pack n] out ∧
      slice out ptr n = (List.range n).map l ∧
      ∀ j, j < ptr → out j = mem j := by
  obtain ⟨out,eq,read,unchanged⟩ := stores_run imports l mem (invoke ptr n idx) ptr (List.range n)
    (by simpa using ok) (fun i hi => valid i (List.mem_range.mp hi))
  rw [call_step link] at eq
  rw [List.length_range] at read
  exact ⟨out,eq,read,unchanged⟩

-- Check a helper from the module's function table. Resolve the actual call
-- index rather than assuming a fixed position for v.g in the import table.
def check (imports : List Import) (arity : Nat) (body : Body) : Option Nat := do
  let (0,(65,ptr)::_) := body | none
  let idx := imports.idxOf fromMemory
  if imports[idx]? = some fromMemory ∧ ptr+8*arity ≤ 65536 ∧
      body.2 = stores ptr (List.range arity) (invoke ptr arity idx) then
    return ptr
  else none

theorem checked {imports : List Import} {n ptr : Nat} {body : Body}
    (accepted : check imports n body = some ptr)
    (l : Locals) (mem : Memory) (valid : ∀ i, i < n → l i < 2^64) :
    ∃ out, execute imports l body.2 [] mem =
      .request fromMemory [WasmExpr.pack ptr,WasmExpr.pack n] out ∧
      slice out ptr n = (List.range n).map l ∧
      ∀ j, j < ptr → out j = mem j := by
  unfold check at accepted
  split at accepted
  · dsimp only at accepted
    split at accepted
    · rename_i good
      obtain ⟨link,ok,code⟩ := good
      cases accepted
      rw [code]
      exact helper link l mem _ _ ok valid
    · contradiction
  · contradiction
end WasmKeyMemory
