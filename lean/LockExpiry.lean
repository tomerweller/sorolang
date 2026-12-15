import LockFold
namespace LockExpiry
open WasmDecode WasmExecution
open WasmExpr (pack)
open CountFrames (fromBytes)
open RenounceFrames (ledger)
open LockSum (field)
open LockFold (sumFn)
set_option maxRecDepth 16384
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
structure Entry where
  main : CheckedRemoval.Function
  callback : Nat × CheckedRemoval.Function
  deriving DecidableEq
def reviewed (j : Nat) : Entry :=
  let d := ("value","details","LockedDetails",0)
  let n := ("value","total","i128",0)
  let x := ("value","lock","LockedTokens",0)
  ⟨("get_locked_amount",[("token","Address"),("wallet","Address")],
    [("stmt","let","details",1),("call","@get_locked_details","LockedDetails",2),
     ("value","token","Address",0),("value","wallet","Address",0),("stmt","return","",1),
     ("checked","-","i128",2),("field",".total_locked","i128",1),d,("builtin","@fold","i128",3),
     ("field",".locks","Vec<LockedTokens>",1),d,("value","0i128","i128",0),("call","expired","i128",0)]),
    (j,"expired",[("total","i128"),("lock","LockedTokens"),("i","u32")],
     [("stmt","return","",1),("branch","if:","i128",3),("compare","<=","bool",2),
      ("field",".release_ledger","u32",1),x,("builtin","ledger_sequence","u32",0),
      ("call","@sum","i128",3),n,x,("value","i","u32",0),n])⟩
def decode (j : Nat) (bs md : Bytes) : Option Body := do
  let d ← ExportSlice.directory md bs
  let f ← d.lookup 46
  guard (d.imports == LockMath.imports && d.imports.length+j == 46 && f.arity == 3 &&
    RenounceImage.literal d.data 127 14 "release_ledger")
  return f.code
def branch : Ops := [(88,0),(4,126),(32,0),(32,1),(32,2),(16,41),(5,0),(32,0),(11,0)]
def guardOps : Ops := [(34,3),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0),(32,3),(16,19)] ++ branch
def ops : Ops := [(32,1),(66,pack 127),(66,pack 14),(16,3),(16,13)] ++ guardOps
def accepts (b : Body) := b == (1,ops ++ [(11,0)])
def trace (b : Body) (n w j : Nat) :=
  run LockFold.slots 20 b.2.dropLast [] (CheckedRole.localArgs [n,w,j])
def choose (n w j t : Nat) := Trace.request ledger [] fun now =>
  if t ≤ now then .request sumFn [n,w,j] Trace.result else .result n
def requests (n w j : Nat) := Trace.request fromBytes [pack 127,pack 14] fun key =>
  .request field [w,key] fun t => if t % 2^32 = 4 then choose n w j t else .trap
theorem branch_run (l : Locals) (now t : Nat) :
    run LockFold.slots 8 branch [now,t] l =
      if t ≤ now then .request sumFn [l 0,l 1,l 2] Trace.result else .result (l 0) := by
  change (if (if t ≤ now then 1 else 0 : Nat) = 0 then Trace.result (l 0)
    else .request sumFn [l 0,l 1,l 2] Trace.result) = _
  by_cases h : t ≤ now <;> simp [h]
theorem guard_run (l : Locals) (t : Nat) :
    run LockFold.slots 15 guardOps [t] l =
      if t % 2^32 = 4 then choose (l 0) (l 1) (l 2) t else .trap := by
  change (if (if t % 2^32 = 4 then 0 else 1 : Nat) = 0 then
    Trace.request ledger [] (fun now => run LockFold.slots 8 branch [now,t] (update l 3 t))
    else .trap) = _
  by_cases h : t % 2^32 = 4 <;> simp [h,choose,branch_run]
  rfl
theorem sound {b : Body} (ok : accepts b = true) (n w j : Nat) :
    trace b n w j = requests n w j := by
  rw [accepts,beq_iff_eq] at ok
  simp only [trace,ok,List.dropLast_concat]
  change (Trace.request fromBytes [pack 127,pack 14] fun key =>
    .request field [w,key] fun t => run LockFold.slots 15 guardOps [t] (CheckedRole.localArgs [n,w,j])) = _
  simp only [guard_run,requests]
  rfl
end LockExpiry
