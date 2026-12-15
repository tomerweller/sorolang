import CheckedAdmin
namespace AdminFrames
open WasmDecode WasmExecution CheckedAdmin
open IndexedFrames (guardOps symbol)
open WasmExpr (pack U u32Guard)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

inductive Caller where
  | setRole | transfer | renounce
  deriving DecidableEq

def expected (c : Caller) : Prefix :=
  let mk := fun n args dest => Prefix.mk n false args dest "$roles_only_admin" reviewed
  match c with
  | .setRole => mk "set_role_admin" [("role","Symbol"),("admin_role","Symbol")] "current"
  | .transfer => mk "transfer_admin_role" [("new_admin","Address"),("live_until_ledger","u32")] "old"
  | .renounce => mk "renounce_admin" [] "old"

def dest : Caller → Nat
  | .setRole => 4
  | .transfer => 2
  | .renounce => 0

def guards : Caller → Ops
  | .setRole => (32,0)::(guardOps 2 ++ ((32,1)::guardOps 3))
  | .transfer => [(32,0),(66,255),(131,0),(66,77),(82,0),(4,64),(0,0),(11,0)] ++ u32Guard 1
  | .renounce => []

def valid (c : Caller) (l : Locals) : Prop :=
  match c with
  | .setRole => symbol (l 0) ∧ symbol (l 1)
  | .transfer => l 0 &&& 255 = 77 ∧ l 1 % 2^32 = 4
  | .renounce => True

def locals (c : Caller) (l : Locals) : Locals :=
  match c with
  | .setRole => update (update l 2 (l 0 &&& 255)) 3 (l 1 &&& 255)
  | _ => l

def steps : Caller → Nat
  | .setRole => 22
  | .transfer => 11
  | .renounce => 0

theorem sym_run (is : List Import) (f i j : Nat) (l : Locals) (tail : Ops) (ok : symbol (l i)) :
    run is (f+12) ((32,i)::(guardOps j ++ tail)) [] l =
      run is (f+1) tail [] (update l j (l i &&& 255)) := by
  have tag : ((if l i &&& 255 = 14 then 0 else 1 : Nat) &&&
      (if l i &&& 255 = 74 then 0 else 1 : Nat)) = 0 := by
    rcases ok with a|a <;> rw [a] <;> rfl
  rw [RankFrames.load is (f+11),IndexedFrames.guard_run is f,ite_eq_left tag]

theorem transfer_run (is : List Import) (f : Nat) (l : Locals) (tail : Ops)
    (a : l 0 &&& 255 = 77) (b : l 1 % 2^32 = 4) :
    run is (f+12) (guards .transfer ++ tail) [] l = run is (f+1) tail [] l := by
  refine Eq.trans (b := if (if l 0 &&& 255 = 77 then 0 else 1 : Nat) = 0 then
    (if (if l 1 % 2^32 = 4 then 0 else 1 : Nat) = 0 then run is (f+1) tail [] l else .trap)
    else .trap) ?_ ?_
  · rfl
  rw [a,b]; rfl

theorem guards_run (is : List Import) (c : Caller) (f : Nat) (l : Locals) (tail : Ops)
    (ok : valid c l) : run is (f+1+steps c) (guards c ++ tail) [] l =
      run is (f+1) tail [] (locals c l) := by
  cases c with
  | renounce => rfl
  | transfer => exact transfer_run is _ _ _ ok.1 ok.2
  | setRole =>
    simp only [guards,steps,List.cons_append,List.append_assoc]
    rw [sym_run is (f+11) 0 2 _ _ ok.1,
      sym_run is f 1 3 (update l 2 (l 0 &&& 255)) _ ok.2]
    rfl

-- A zero-argument private call, resolved by AdminImage before execution.
def marker : Import := ([],[],0)
def callerOps (c : Caller) (j : Nat) (tail : Ops) :=
  guards c ++ ((16,j)::(33,dest c)::tail)

theorem caller_run {is : List Import} {j : Nat} (link : is[j]? = some marker)
    (c : Caller) (f : Nat) (l : Locals) (tail : Ops) (ok : valid c l) :
    run is (f+2+steps c) (callerOps c j tail) [] l =
      .request marker [] fun a => run is f tail [] (update (locals c l) (dest c) a) := by
  rw [callerOps,guards_run is c (f+1) _ _ ok,CheckedView.call link (f+1) _ _ _ rfl]
  rfl
end AdminFrames
