import WasmAddressRead

namespace WasmMigration
open WasmDecode WasmExecution WasmByteRequests WasmAddressRead
open WasmOwner (ctor version upgrade keyOps withKey store install)
open WasmAuthRequests (authFn)
open WasmExpr (pack)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def extra : Bytes := [110,101,119,95,118,50,95,102,110]
def migrate : Bytes := [104,97,110,100,108,101,95,117,112,103,114,97,100,101]
def writeOps (k : Nat) := keyOps k ++ [(32,0),(66,2),(16,2),(26,0)]
def finish : Ops := [(66,2),(16,2),(26,0),(66,2)]
def copyOps (k : Nat) := lookup k 3 4 (some 2) ++ finish
def authOps (i : Nat) : Ops := [(34,i),(16,5),(26,0)]
def carryOps (k : Nat) := authOps 2 ++ keyOps k ++ copyOps k
def sizeOps : Ops := [(32,0),(16,6),(66,pack 32),(82,0),(4,64),(0,0),(11,0)]
def installOps := authOps 3 ++ [(32,0),(16,7),(26,0),(66,2)]

def image (old new : Nat) : Module :=
  ⟨imports,[1,0,0,0,1],[(ctor,8),(version,9),(extra,10),(migrate,11),(upgrade,12)],
    [(0,tagOps 0 77 ++ writeOps old ++ WasmOwner.storeOps new ++ [(11,0)]),
     (0,[(66,pack 2),(11,0)]),(0,[(66,pack 1010101),(11,0)]),
     (5,lookup old 0 1 none ++ carryOps new ++ [(11,0)]),
     (3,sizeOps ++ lookup new 1 2 none ++ installOps ++ [(11,0)])]⟩

def both (old new a : Nat) := withKey old fun k =>
  .request putFn [k,a,2] fun _ => store new a
def put (k a : Nat) : Trace := .request putFn [k,a,2] fun _ => .result 2
def carry (new a : Nat) : Trace := .request authFn [a] fun _ =>
  withKey new fun k => read new (put k a) (put k)
def change (new hash : Nat) := sized hash 32 (read new .trap fun a => install a hash)

theorem init_run (old new a : Nat) : invoke (image old new) ctor [a] =
    if a &&& 255 = 77 then both old new a else .trap := by
  refine Eq.trans (b := run imports 24 (tagOps 0 77 ++ (writeOps old ++ WasmOwner.storeOps new))
    [] (fun i => [a][i]?.getD 0)) ?_ ?_
  · rfl
  rw [tag_run 17]
  rfl

theorem constants (old new : Nat) :
    invoke (image old new) version [] = .result (pack 2) ∧
    invoke (image old new) extra [] = .result (pack 1010101) := by exact ⟨rfl,rfl⟩

theorem copy_run (fuel new k : Nat) (l : Locals) :
    run imports (fuel+23) (copyOps new) [k] l = read new (put k (l 2)) (put k) := by
  apply lookup_run (fuel+5)
  · intro p; rfl
  · intro p a; rfl

theorem carry_run (fuel new a : Nat) (l : Locals) :
    run imports (fuel+29) (carryOps new) [a] l = carry new a := by
  refine Eq.trans (b := Trace.request authFn [a] fun _ =>
    withKey new fun k => run imports (fuel+23) (copyOps new) [k] (update l 2 a)) ?_ ?_
  · rfl
  simp only [copy_run]
  rfl

theorem migrate_run (old new : Nat) : invoke (image old new) migrate [] =
    read old .trap (carry new) := by
  refine Eq.trans (b := run imports 57 (lookup old 0 1 none ++ carryOps new)
    [] (fun _ => 0)) ?_ ?_
  · rfl
  apply lookup_run 39
  · intro k; rfl
  · intro k a; exact carry_run 10 new a _

theorem upgrade_run (old new hash : Nat) :
    invoke (image old new) upgrade [hash] = change new hash := by
  let l : Locals := fun i => [hash][i]?.getD 0
  refine Eq.trans (b := Trace.request lengthFn [hash] fun w =>
    if (if w = pack 32 then 0 else 1 : Nat) = 0 then
      run imports 33 (lookup new 1 2 none ++ installOps) [] l else .trap) ?_ ?_
  · rfl
  unfold change sized
  apply congrArg (Trace.request lengthFn [hash])
  funext w
  by_cases hw : w = pack 32
  · simp only [hw,↓reduceIte]
    apply lookup_run 15
    · intro k; rfl
    · intro k a; rfl
  · simp [hw]

theorem finishes (old new a hash : Nat) :
    Terminates (fun _ _ _ => True) (invoke (image old new) ctor [a]) ∧
    Terminates (fun _ _ _ => True) (invoke (image old new) version []) ∧
    Terminates (fun _ _ _ => True) (invoke (image old new) extra []) ∧
    Terminates (fun _ _ _ => True) (invoke (image old new) migrate []) ∧
    Terminates (fun _ _ _ => True) (invoke (image old new) upgrade [hash]) := by
  rw [init_run,(constants old new).1,(constants old new).2,migrate_run,upgrade_run]
  unfold both store carry change WasmAddressRead.read WasmAddressRead.direct withKey put install sized
  repeat' first | constructor <;> try intro w _ | split
end WasmMigration
