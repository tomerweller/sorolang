import AddressFold
import ScopedRuntime
namespace ScopedBatch
open WasmExecution WasmDecode
open WasmExpr (pack)
open SingletonSeeds (module call)
open EmptySeeds (lengthFn itemFn)
open ScopedChange (Image verb step)
open ListedWrite (gate)
open RemovalRuntime (Host Calls layer privateCall host)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def reviewed (add : Bool) : CheckedRemoval.Function :=
  ("batch_" ++ verb add ++ "_users",[("token","Address"),("users","Vec<Address>"),("operator","Address")],
   [("stmt","do","",1),("call","@authorize","void",1),("value","operator","Address",0),
    ("stmt","discard","",1),("builtin","@fold","Address",3),("value","users","Vec<Address>",0),
    ScopedRead.token,("call",verb add,"Address",0)])
structure Batch where
  main : Body
  len : Nat
  get : Nat
def decode (add : Bool) (bs md : Bytes) : Option Batch := do
  let d ← ExportSlice.directory md bs
  let b ← d.lookup (← d.exports.lookup (reviewed add).1.toUTF8.toList)
  guard (b.arity == 3)
  return ⟨b.code,d.imports.idxOf lengthFn,d.imports.idxOf itemFn⟩
def tag (j t : Nat) : Ops := [(32,j),(66,255),(131,0),(66,t),(82,0),(4,64),(0,0),(11,0)]
def ops (i : Image) (b : Batch) := tag 0 77 ++ (tag 1 75 ++ (tag 2 77 ++
  (32,2)::(16,i.g)::(26,0)::AddressFold.setup b.len b.get i.j))
def accepts (i : Image) (b : Batch) :=
  i.shared.slots[b.len]? == some lengthFn && i.shared.slots[b.get]? == some itemFn &&
  i.shared.slots[i.g]? == some gate && i.shared.slots[i.j]? == some step &&
  b.main == (5,ops i b ++ [(11,0)])
def trace (i : Image) (b : Batch) (a v x n : Nat) :=
  frames (module i.shared.slots) (n*23+40) [] b.main.2.dropLast [] (CheckedRole.localArgs [a,v,x])
theorem guard_run (m : Module) (f j t : Nat) (rest : Ops) (l : Locals) (ok : l j &&& 255 = t) :
    frames m (f+7) [] (tag j t ++ rest) [] l = frames m (f+1) [] rest [] l := by
  refine Eq.trans (b := if (if l j &&& 255 = t then 0 else 1 : Nat) = 0 then
    frames m (f+1) [] rest [] l else .trap) ?_ ?_
  · rfl
  rw [ite_eq_left ok,ite_eq_left rfl]
variable {i : Image} {b : Batch} {a v x n : Nat}
theorem load (m : Module) (f : Nat) (rest : Ops) (l : Locals) :
    frames m (f+1) [] ((32,2)::rest) [] l = frames m f [] rest [l 2] l := rfl
theorem drop (m : Module) (f w : Nat) (rest : Ops) (l : Locals) :
    frames m (f+1) [] ((26,0)::rest) [w] l = frames m f [] rest [] l := rfl
theorem sound (ok : accepts i b = true) (ha : a &&& 255 = 77)
    (hv : v &&& 255 = 75) (hx : x &&& 255 = 77) (bound : n < 2^32) :
    ∃ k, trace i b a v x n = .request gate [x] (fun _ => .request lengthFn [v] k) ∧
      k (pack n) = AddressFold.walk step v n 0 a := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨hl,hg⟩,auth⟩,cb⟩,main⟩ := ok
  let l := CheckedRole.localArgs [a,v,x]
  let rest := AddressFold.setup b.len b.get i.j
  obtain ⟨k,init,endEq⟩ := AddressFold.runs hl hg cb rfl n bound l
  refine ⟨k,?_,endEq⟩
  simp only [trace,main,List.dropLast_concat]
  rw [ops,guard_run _ (n*23+33) 0 77 _ l ha,
    guard_run _ (n*23+27) 1 75 _ l hv,guard_run _ (n*23+21) 2 77 _ l hx]
  rw [load _ (n*23+21)]
  refine Eq.trans (call auth (n*23+20) [] ((26,0)::rest) [x] [] l rfl) ?_
  apply congrArg (Trace.request _ _)
  funext w
  exact (drop _ (n*23+19) w rest l).trans init

variable {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
def changes (change : α → m Unit) : List α → m Unit
  | [] => pure ()
  | y::ys => do change y; changes change ys
theorem fold_eq (change : α → m Unit) (f : α → α → Int → m α) (token : α)
    (cb : ∀ y j, f token y j = (do change y; pure token)) (ys : List α) (j : Nat) :
    (ys.zipIdx j).foldlM (fun a p => f a p.1 p.2) token =
      (do changes change ys; pure token) := by
  induction ys generalizing j with
  | nil => simp [changes]
  | cons y ys ih =>
    rw [List.zipIdx_cons,List.foldlM_cons,cb,changes]
    simp only [bind_assoc,pure_bind,ih]

variable {h : Host m} {g : Calls m} {word : α → Nat} {change : α → m Unit}
theorem walk_eq (ys : List α) (j : Nat)
    (get : ∀ k y, ys[k]? = some y → h.call itemFn [v,pack (j+k)] .ready = pure (word y,.ready))
    (cb : ∀ y ∈ ys, word y &&& 255 = 77 ∧ ∀ k,
      ScopedChange.outer i h g step [a,word y,k] = (do change y; pure a)) :
    play (layer h (ScopedChange.outer i h g)) (AddressFold.walk step v ys.length j a) .ready =
      (do changes change ys; pure 2) := by
  induction ys generalizing j with
  | nil => simp [AddressFold.walk,changes,play]
  | cons y ys ih =>
    obtain ⟨tag,eq⟩ := cb y (by simp)
    have next := ih (j+1) (fun k z hz => by
      rw [show j+1+k = j+(k+1) by omega]
      exact get (k+1) z hz) (fun z hz => cb z (by simp [hz]))
    have first := get 0 y rfl
    rw [Nat.add_zero] at first
    rw [List.length_cons,AddressFold.walk,play,host _ _ itemFn (by decide),first]
    simp only [pure_bind,tag,↓reduceIte,privateCall _ _ step rfl,eq,bind_assoc,next,changes]

theorem agreement (ok : accepts i b = true) (ha : a &&& 255 = 77)
    (hv : v &&& 255 = 75) (hx : x &&& 255 = 77) (ys : List α) (bound : ys.length < 2^32)
    (auth : m Unit) (gateEq : ScopedChange.outer i h g gate [x] = (do auth; pure 2))
    (len : h.call lengthFn [v] .ready = pure (pack ys.length,.ready))
    (get : ∀ k y, ys[k]? = some y → h.call itemFn [v,pack k] .ready = pure (word y,.ready))
    (cb : ∀ y ∈ ys, word y &&& 255 = 77 ∧ ∀ k,
      ScopedChange.outer i h g step [a,word y,k] = (do change y; pure a)) :
    play (layer h (ScopedChange.outer i h g)) (trace i b a v x ys.length) .ready =
      (do auth; changes change ys; pure 2) := by
  obtain ⟨k,run,rest⟩ := sound ok ha hv hx bound
  have eq := walk_eq ys 0 (by simpa using get) cb
  rw [run,privateCall _ _ _ rfl,gateEq]
  simp only [bind_assoc,pure_bind,play,host _ _ lengthFn (by decide),len,rest,eq]
end ScopedBatch
