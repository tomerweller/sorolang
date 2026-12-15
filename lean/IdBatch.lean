import IdPresetRuntime
import ScopedBatch
import RegistryImage
namespace IdBatch
open WasmDecode WasmExecution
open WasmExpr (pack shortSymbol)
open EmptySeeds (lengthFn itemFn)
open SingletonSeeds (module call)
open MemberFrames (newMap insert fail errorWord)
open ScopedBatch (tag guard_run)
open ListedWrite (gate)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 512
structure Entry where
  main : CheckedRemoval.Function
  callback : Nat × CheckedRemoval.Function
  fields : List (String × String)
  mismatch : Nat
  deriving DecidableEq
def reviewed (j : Nat) : Entry :=
  let ids := ("value","identities","Vec<Address>",0)
  let ns := ("value","balances","Vec<i128>",0)
  let batch := ("value","batch","Batch",0)
  ⟨("batch_preset_id_balances",[("token","Address"),("identities","Vec<Address>"),
      ("balances","Vec<i128>"),("operator","Address")],
    [("stmt","do","",1),("call","@authorize","void",1),("value","operator","Address",0),
     ("stmt","check","BatchSizeMismatch",1),("compare","==","bool",2),
     ("builtin","@len","u32",1),ids,("builtin","@len","u32",1),ns,
     ("stmt","discard","",1),("builtin","@fold","Batch",3),ids,("construct","@Batch","Batch",2),
     ("value","token","Address",0),ns,("call","apply_one","Batch",0)]),
    (j,"apply_one",[("batch","Batch"),("identity","Address"),("index","u32")],
      [("stmt","do","",1),("call","@preset","void",3),("field",".token","Address",1),batch,
       ("value","identity","Address",0),("builtin","@get","i128",2),("field",".balances","Vec<i128>",1),
       batch,("value","index","u32",0),("stmt","return","",1),batch]),
    [("token","Address"),("balances","Vec<i128>")],397⟩
def token := shortSymbol "token"
def balances := shortSymbol "balances"
def step : Import := ([],[81],3)
structure Image where
  single : IdPreset.Image
  slots : List Import
  main : Body
  callback : Body
  cb : Nat
  len : Nat
  get : Nat
def decode (g u j : Nat) (bs md : Bytes) : Option Image := do
  let i ← IdPreset.decode g u bs md
  let d ← ExportSlice.directory md bs
  let k := d.imports.length+j
  let f ← d.lookup (← d.exports.lookup "batch_preset_id_balances".toUTF8.toList)
  let c ← d.lookup k
  guard (f.arity == 4 && c.arity == 3)
  return ⟨i,i.setter.shared.slots.set k step,f.code,c.code,k,
    d.imports.idxOf lengthFn,d.imports.idxOf itemFn⟩
def loop (i : Image) := SingletonSeeds.loop 5 6 7 (AddressFold.iter 4 i.get i.cb) [(66,2)]
def seed (i : Image) : Ops :=
  let p := i.single.setter.shared.p
  [(32,1),(33,4),(16,p.map),(66,token),(32,0),(16,p.add),(66,balances),(32,2),
   (16,p.add),(33,5),(32,4),(16,i.len)] ++ loop i
def check (i : Image) := (81,0)::(Nonnegative.guardOps i.single.setter.shared.p.abort 397 ++ seed i)
def args (i : Image) := (32,1)::(16,i.len)::(32,2)::(16,i.len)::check i
def ops (i : Image) := tag 0 77 ++ (tag 1 75 ++ (tag 2 75 ++ (tag 3 77 ++
  (32,3)::(16,i.single.setter.g)::(26,0)::args i)))
def project (i : Image) := LookupFrames.project i.single.setter.shared.p.field 0
def amount : Ops := [(34,5),(66,255),(131,0),(34,6),(66,11),(82,0),(32,6),
  (66,69),(82,0),(113,0),(4,64),(0,0),(11,0),(32,5)]
def callbackOps (i : Image) := project i token 3 77 ++ (32,1)::(project i balances 4 75 ++
  (32,2)::(16,i.get)::(amount ++ [(16,i.single.updateIndex),(26,0),(32,0)]))
def accepts (i : Image) :=
  let p := i.single.setter.shared.p
  IdPreset.accepts i.single && i.slots[i.single.setter.g]? == some gate &&
    i.slots[i.single.updateIndex]? == some IdPreset.preset && i.slots[i.cb]? == some step &&
    i.slots[i.len]? == some lengthFn && i.slots[i.get]? == some itemFn &&
    i.slots[p.map]? == some newMap && i.slots[p.add]? == some insert &&
    i.slots[p.abort]? == some fail && i.slots[p.field]? == some RenounceFrames.lookup &&
    i.main == (5,ops i ++ [(11,0)]) && i.callback == (4,callbackOps i ++ [(11,0)])
structure Links (i : Image) : Prop where
  single : IdPreset.Links i.single
  auth : i.slots[i.single.setter.g]? = some gate
  preset : i.slots[i.single.updateIndex]? = some IdPreset.preset
  cb : i.slots[i.cb]? = some step
  len : i.slots[i.len]? = some lengthFn
  get : i.slots[i.get]? = some itemFn
  map : i.slots[i.single.setter.shared.p.map]? = some newMap
  add : i.slots[i.single.setter.shared.p.add]? = some insert
  abort : i.slots[i.single.setter.shared.p.abort]? = some fail
  field : i.slots[i.single.setter.shared.p.field]? = some RenounceFrames.lookup
  main : i.main = (5,ops i ++ [(11,0)])
  callback : i.callback = (4,callbackOps i ++ [(11,0)])
variable {i : Image}
theorem links (ok : accepts i = true) : Links i := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨s,g⟩,u⟩,c⟩,l⟩,r⟩,m⟩,a⟩,f⟩,p⟩,b⟩,t⟩ := ok
  exact ⟨IdPreset.links s,g,u,c,l,r,m,a,f,p,b,t⟩
def seeded (a v ns : Nat) (k : Nat → Nat → Trace) :=
  Trace.request newMap [] fun m => .request insert [m,token,a] fun t =>
    .request insert [t,balances,ns] fun b => .request lengthFn [v] (k b)
def requests (a v ns x : Nat) (k : Nat → Nat → Trace) :=
  Trace.request gate [x] fun _ => .request lengthFn [v] fun s => .request lengthFn [ns] fun t =>
    if s = t then seeded a v ns k else Nonnegative.denied 397
def trace (i : Image) (a v ns x n : Nat) :=
  frames (module i.slots) (n*23+59) [] i.main.2.dropLast [] (CheckedRole.localArgs [a,v,ns,x])
theorem prep (m : Module) (f : Nat) (tail : Ops) (l : Locals) :
    frames m (f+2) [] ((32,1)::(33,4)::tail) [] l = frames m f [] tail [] (update l 4 (l 1)) := rfl
theorem store (m : Module) (f b : Nat) (tail : Ops) (l : Locals) :
    frames m (f+2) [] ((33,5)::(32,4)::tail) [b] l = frames m f [] tail [l 4] (update l 5 b) := rfl
theorem seed_run (h : Links i) (l : Locals) (n : Nat) (bound : n < 2^32) :
    ∃ k, frames (module i.slots) (n*23+25) [] (seed i) [] l = seeded (l 0) (l 1) (l 2) k ∧
      ∀ b, k b (pack n) = AddressFold.walk step (l 1) n 0 b := by
  let f := n*23
  let u := update l 4 (l 1)
  refine ⟨fun b w => frames (module i.slots) (f+13) [] (loop i) [w] (update u 5 b),?_,?_⟩
  · refine (prep _ (f+23) ((seed i).drop 2) l).trans ?_
    refine (call h.map (f+22) [] ((seed i).drop 3) [] [] u rfl).trans ?_
    apply congrArg (Trace.request _ _)
    funext m
    refine (RegistryFold.args _ (f+20) token 0 m ((seed i).drop 5) u).trans ?_
    refine (call h.add (f+19) [] ((seed i).drop 6) [l 0,token,m] [] u rfl).trans ?_
    apply congrArg (Trace.request _ _)
    funext t
    refine (RegistryFold.args _ (f+17) balances 2 t ((seed i).drop 8) u).trans ?_
    refine (call h.add (f+16) [] ((seed i).drop 9) [l 2,balances,t] [] u rfl).trans ?_
    apply congrArg (Trace.request _ _)
    funext b
    refine (store _ (f+14) b ((16,i.len)::loop i) u).trans ?_
    exact call h.len (f+13) [] (loop i) [l 1] [] (update u 5 b) rfl
  · intro b
    exact (AddressFold.start i.slots 4 i.get i.cb (f+8) n (update u 5 b)).trans
      (AddressFold.loop_run (v := l 1) (fn := step) 4 (AddressFold.exec i.slots 4 i.get i.cb)
        (AddressFold.walk step (l 1)) (fun _ _ => rfl) (fun _ _ _ => rfl)
        (AddressFold.stop i.slots 4 i.get i.cb) (AddressFold.more h.get h.cb rfl 4)
        n 0 n b _ (Nat.zero_add _) bound rfl rfl rfl rfl)
theorem check_run (h : Links i) (f s t : Nat) (l : Locals) :
    frames (module i.slots) (f+6) [] (check i) [t,s] l =
      if s = t then frames (module i.slots) (f+3) [] (seed i) [] l else Nonnegative.denied 397 := by
  refine Eq.trans (b := frames (module i.slots) (f+5) []
    (Nonnegative.guardOps i.single.setter.shared.p.abort 397 ++ seed i) [if s = t then 1 else 0] l) rfl ?_
  split
  · rfl
  exact call h.abort (f+1) [] ((0,0)::seed i) [errorWord 397] [] l rfl
theorem load (m : Module) (f j : Nat) (tail : Ops) (s : List Nat) (l : Locals) :
    frames m (f+1) [] ((32,j)::tail) s l = frames m f [] tail (l j::s) l := rfl
theorem sound (h : Links i) (a v ns x n : Nat)
    (ha : a &&& 255 = 77) (hv : v &&& 255 = 75) (hn : ns &&& 255 = 75)
    (hx : x &&& 255 = 77) (bound : n < 2^32) :
    ∃ k, trace i a v ns x n = requests a v ns x k ∧
      ∀ b, k b (pack n) = AddressFold.walk step v n 0 b := by
  let l := CheckedRole.localArgs [a,v,ns,x]
  let f := n*23
  obtain ⟨k,init,finish⟩ := seed_run h l n bound
  refine ⟨k,?_,finish⟩
  simp only [trace,h.main,List.dropLast_concat]
  rw [ops,guard_run _ (f+52) 0 77 _ l ha,guard_run _ (f+46) 1 75 _ l hv,
    guard_run _ (f+40) 2 75 _ l hn,guard_run _ (f+34) 3 77 _ l hx,load _ (f+34),requests]
  refine (call h.auth (f+33) [] ((26,0)::args i) [x] [] l rfl).trans ?_
  apply congrArg (Trace.request _ _)
  funext _
  rw [ScopedBatch.drop _ (f+32),args,load _ (f+31)]
  refine (call h.len (f+30) [] ((32,2)::(16,i.len)::check i) [v] [] l rfl).trans ?_
  apply congrArg (Trace.request _ _)
  funext s
  rw [load _ (f+29)]
  refine (call h.len (f+28) [] (check i) [ns] [s] l rfl).trans ?_
  apply congrArg (Trace.request _ _)
  funext t
  rw [check_run h (f+22),init]
  rfl
def callback (i : Image) (b y j : Nat) :=
  run i.slots 39 i.callback.2.dropLast [] (CheckedRole.localArgs [b,y,j])
def applied (b y j : Nat) := Trace.request RenounceFrames.lookup [b,token] fun a =>
  if a &&& 255 = 77 then .request RenounceFrames.lookup [b,balances] fun ns =>
    if ns &&& 255 = 75 then .request itemFn [ns,j] fun w =>
      if w &&& 255 = 11 ∨ w &&& 255 = 69 then .request IdPreset.preset [a,y,w] fun _ => .result b else .trap
    else .trap
  else .trap
theorem amount_run (is : List Import) (f w : Nat) (rest : Ops) (s : List Nat) (l : Locals) :
    run is (f+13) (amount ++ rest) (w::s) l =
    if w &&& 255 = 11 ∨ w &&& 255 = 69 then run is (f+1) rest (w::s) (update (update l 5 w) 6 (w &&& 255))
    else .trap := by
  refine Eq.trans (b := if ((if w &&& 255 = 11 then 0 else 1 : Nat) &&&
    (if w &&& 255 = 69 then 0 else 1 : Nat)) = 0 then
      run is (f+1) rest (w::s) (update (update l 5 w) 6 (w &&& 255)) else .trap) ?_ ?_
  · rfl
  by_cases a : w &&& 255 = 11 <;> by_cases b : w &&& 255 = 69 <;> simp [a,b]
theorem callback_run (h : Links i) (b y j : Nat) : callback i b y j = applied b y j := by
  simp only [callback,h.callback,List.dropLast_concat]
  rw [callbackOps,project,LookupFrames.project_run h.field _ _ _ _ 29,applied]
  apply congrArg (Trace.request _ _)
  funext a
  split
  · rw [RankFrames.load _ 28,LookupFrames.project_run h.field _ _ _ _ 18]
    apply congrArg (Trace.request _ _)
    funext ns
    split
    · rw [RankFrames.load _ 17]
      refine (SetterFrames.keep h.get 16 _ [j,ns] [y,a] _ rfl).trans ?_
      apply congrArg (Trace.request _ _)
      funext w
      rw [amount_run _ 3]
      split
      · rw [CheckedView.call h.preset 3 _ _ _ rfl]
        rfl
      · rfl
    · rfl
  · rfl
end IdBatch
