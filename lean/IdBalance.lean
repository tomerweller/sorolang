import SupplyRead
namespace IdBalance
open WasmDecode WasmExecution WasmStorage
open WasmExpr (pack shortSymbol)
open IndexedFrames (Links ttl)
open RankFrames (load triple Ends)
open CheckedRole (localArgs Helper dispatch)
open CheckedView (call const_run)
open SupplyRead (checked Amount Host Source result validate eval)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def reviewed : SupplyRead.Entry :=
  let a := ("value","token","Address",0)
  let b := ("value","identity","Address",0)
  let read := ("read","#holdings","Option<i128>",2)
  ⟨("get_id_balance",[("token","Address"),("identity","Address")],
    [("stmt","$if","",1),("builtin","@present","bool",1),read,a,b,
     ("stmt","extend","holdings",4),a,b,("value","501120","u32",0),("value","518400","u32",0),
     ("stmt","$end","",0),("stmt","return","",1),("default","@read_or","i128",2),
     read,a,b,("value","0i128","i128",0)]),1,"IdBalance"⟩
def key := shortSymbol "IdBalance"
structure Image where
  code : Body
  helper : Helper
  links : Links
def decode (bs md : Bytes) : Option Image := do
  let dir ← ExportSlice.directory md bs
  let main ← dir.lookup (← dir.exports.lookup "get_id_balance".toUTF8.toList)
  let j ← RemovalImage.atCall main.code 19
  let is := dir.imports
  guard (main.arity == 2 && is.length ≤ j && !(is.contains triple))
  return ⟨main.code,← RemovalImage.helper dir j 3,⟨j,is.idxOf hasKey,is.idxOf fetch,is.idxOf ttl⟩⟩
def slots (i : Image) :=
  let is := i.helper.imports
  is ++ (List.replicate (i.links.helper-is.length) ([],[],0) ++ [triple])
def make (p : Links) : Ops := [(66,key),(32,0),(32,1),(16,p.helper)]
def probe (p : Links) (j : Nat) := make p ++ [(34,j),(66,1),(16,p.has),(167,0)]
def renew (p : Links) := make p ++ [(66,1),(66,pack 501120),(66,pack 518400),(16,p.extend),(26,0)]
def word : Ops := [(34,4),(66,255),(131,0),(34,5),(66,11),(82,0),(32,5),
  (66,69),(82,0),(113,0),(4,64),(0,0),(11,0),(32,4)]
def lastOps (p : Links) := probe p 3 ++
  ([(4,126),(32,3),(66,1),(16,p.get)] ++ word ++ [(5,0),(66,11),(11,0)])
def ops (p : Links) := RemovalCallers.addr 0 ++ (RemovalCallers.addr 1 ++
  (probe p 2 ++ ((4,64)::(renew p ++ ((11,0)::lastOps p)))))
def accepts (i : Image) :=
  let is := slots i
  is[i.links.helper]? == some triple && is[i.links.has]? == some hasKey &&
  is[i.links.get]? == some fetch && is[i.links.extend]? == some ttl &&
  WasmKeyMemory.check i.helper.imports 3 i.helper.body == some i.helper.ptr &&
  decide (i.helper.ptr+24 ≤ 65536) && i.code == (4,ops i.links ++ [(11,0)])
def trace (i : Image) (a b : Nat) := run (slots i) 58 i.code.2.dropLast [] (localArgs [a,b])
def finish (a b : Nat) := Trace.request triple [key,a,b] fun k =>
  .request hasKey [k,1] fun t => if t%2^32 = 0 then .result 11 else .request fetch [k,1] checked
def requests (a b : Nat) := Trace.request triple [key,a,b] fun k =>
  .request hasKey [k,1] fun t => if t%2^32 = 0 then finish a b else
    .request triple [key,a,b] fun v =>
      .request ttl [v,1,pack 501120,pack 518400] fun _ => finish a b
structure Linked (is : List Import) (p : Links) : Prop where
  build : is[p.helper]? = some triple
  has : is[p.has]? = some hasKey
  get : is[p.get]? = some fetch
  extend : is[p.extend]? = some ttl
variable {is : List Import} {p : Links}
theorem make_run (h : Linked is p) (f : Nat) (tail : Ops) (l : Locals) :
    run is (f+4) (make p ++ tail) [] l =
      .request triple [key,l 0,l 1] fun k => run is f tail [k] l := by
  simp only [make,List.cons_append,List.nil_append]
  rw [const_run _ (f+3),load _ (f+2),load _ (f+1),call h.build f _ _ _ rfl]
  rfl
theorem probe_run (h : Linked is p) (f j : Nat) (tail : Ops) (l : Locals) :
    run is (f+8) (probe p j ++ tail) [] l =
      .request triple [key,l 0,l 1] fun k => .request hasKey [k,1] fun t =>
        run is f tail [t%2^32] (update l j k) := by
  rw [probe,List.append_assoc,make_run h (f+4)]
  apply congrArg (Trace.request _ _)
  funext k
  exact call h.has (f+1) ((167,0)::tail) [1,k] (update l j k) rfl
theorem renew_run (h : Linked is p) (f : Nat) (tail : Ops) (l : Locals) :
    run is (f+9) (renew p ++ tail) [] l =
      .request triple [key,l 0,l 1] fun k => .request ttl [k,1,pack 501120,pack 518400] fun _ =>
        run is f tail [] l := by
  rw [renew,List.append_assoc,make_run h (f+5)]
  apply congrArg (Trace.request _ _)
  funext k
  exact call h.extend (f+1) ((26,0)::tail) [pack 518400,pack 501120,1,k] l rfl
theorem guard_run (is : List Import) (f w : Nat) (l : Locals) :
    run is (f+16) word [w] l = checked w := by
  refine Eq.trans (b := if ((if w &&& 255 = 11 then 0 else 1 : Nat) &&&
    (if w &&& 255 = 69 then 0 else 1 : Nat)) = 0 then Trace.result w else .trap) ?_ ?_
  · rfl
  unfold checked
  by_cases a : w &&& 255 = 11 <;> by_cases b : w &&& 255 = 69 <;> simp [a,b]
theorem choose (is : List Import) (f i b : Nat) (l : Locals) :
    run is (f+3) ([(4,126),(32,3),(66,1),(16,i)] ++ word ++ [(5,0),(66,11),(11,0)]) [b] l =
      if b = 0 then Trace.result 11 else run is f ((16,i)::word) [1,l 3] l := rfl
theorem last_run (h : Linked is p) (f : Nat) (l : Locals) :
    run is (f+28) (lastOps p) [] l = finish (l 0) (l 1) := by
  rw [lastOps,probe_run h (f+20),finish]
  iterate 2 (apply congrArg (Trace.request _ _); funext b)
  rw [choose is (f+17),call h.get (f+16) _ _ _ rfl]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext w
  exact guard_run is f w _
theorem branch (is : List Import) (p : Links) (t : Nat) (l : Locals) :
    run is 38 ((4,64)::(renew p ++ ((11,0)::lastOps p))) [t] l =
      if t = 0 then run is 37 (lastOps p) [] l
      else run is 37 (renew p ++ lastOps p) [] l := rfl
def Ready (d : Helper) := WasmKeyMemory.check d.imports 3 d.body = some d.ptr ∧ d.ptr+24 ≤ 65536
theorem sound {i : Image} (ok : accepts i = true) (a b : Nat)
    (ha : a &&& 255 = 77) (hb : b &&& 255 = 77) :
    Ready i.helper ∧ trace i a b = requests a b := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨build,has⟩,get⟩,ext⟩,valid⟩,bound⟩,code⟩ := ok
  have h : Linked (slots i) i.links := ⟨build,has,get,ext⟩
  refine ⟨⟨valid,bound⟩,?_⟩
  let l := localArgs [a,b]
  simp only [trace,code,List.dropLast_concat]
  rw [ops,RemovalCallers.addr_run _ 51 0 l _ ha,RemovalCallers.addr_run _ 45 1 l _ hb,
    probe_run h 38,requests]
  iterate 2 (apply congrArg (Trace.request _ _); funext b)
  rw [branch,last_run h 9,renew_run h 28]
  simp only [last_run h 0]
  rfl
theorem ends (a b : Nat) : Ends (requests a b) := by
  have last : Ends (finish a b) := by
    refine .request fun _ _ => .request fun _ _ => ?_
    split
    · exact .result
    refine .request fun _ _ => ?_
    unfold checked
    split
    · exact .result
    · exact .trap
  refine .request fun _ _ => .request fun _ _ => ?_
  split
  · exact last
  · exact .request fun _ _ => .request fun _ _ => last
open WasmKeyMemory (Memory)
variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure Laws (s : Source m) (h : Host m) (a b vec : Nat)
    (enc : Int → Nat) (bad : m Amount) : Prop where
  token : a &&& 255 = 77 ∧ a < 2^64
  identity : b &&& 255 = 77 ∧ b < 2^64
  immediate : ∀ n, SignedLimbs.small n → enc n = SignedLimbs.immediate n 11
  boxed : ∀ n : Amount, ¬ SignedLimbs.small n.val → enc n.val &&& 255 = 69
  vector : ∀ st mem p, p+24 ≤ 65536 → WasmKeyMemory.slice mem p 3 = [key,a,b] →
    h.call WasmKeyMemory.fromMemory [pack p,pack 3] (st,mem) = pure (vec,st,mem)
  probe : ∀ mem, h.call hasKey [vec,1] (.probe,mem) =
    (do let t ← s.present; pure (t.toNat,.read,mem))
  renew : ∀ mem, h.call ttl [vec,1,pack 501120,pack 518400] (.read,mem) =
    (do s.renew; pure (2,.read,mem))
  read : ∀ mem, h.call hasKey [vec,1] (.read,mem) =
    (do match ← s.read with
        | none => pure (0,.read,mem)
        | some n => pure (1,.cached (← validate bad n),mem))
  fetch : ∀ v mem, h.call WasmStorage.fetch [vec,1] (.cached v,mem) =
    pure (enc v.val,.read,mem)
variable {s : Source m} {h : Host m} {a b vec : Nat}
  {enc : Int → Nat} {bad : m Amount} {d : Helper}
omit [LawfulMonad m] in
theorem build (c : Laws s h a b vec enc bad) (ok : Ready d)
    (st : CheckedRole.ReadStage Amount) (mem : Memory) :
    ∃ out, (dispatch triple h d).call triple [key,a,b] (st,mem) = pure (vec,st,out) := by
  have fits : ∀ i, i < 3 → localArgs [key,a,b] i < 2^64 := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · change key < 2^64
      decide +kernel
    · exact c.token.2
    · exact c.identity.2
  obtain ⟨out,exec,words,_⟩ := WasmKeyMemory.checked ok.1 _ mem fits
  refine ⟨out,?_⟩
  simp only [dispatch,↓reduceIte,exec]
  exact c.vector st out _ ok.2 words
theorem final_ok (c : Laws s h a b vec enc bad) (ok : Ready d) (mem : Memory) :
    play (dispatch triple h d) (finish a b) (.read,mem) =
      (do let v ← s.read; result bad enc (v.getD 0)) := by
  have tag (v : Amount) : checked (enc v.val) = .result (enc v.val) := by
    unfold checked
    apply ite_eq_left
    by_cases small : SignedLimbs.small v.val
    · left
      rw [c.immediate _ small,SignedLimbs.immediate,show (255 : Nat) = 2^8-1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    · exact .inr (c.boxed v small)
  obtain ⟨_,eq⟩ := build c ok .read mem
  have probeEq : (dispatch triple h d).call hasKey = h.call hasKey := rfl
  have fetchEq : (dispatch triple h d).call fetch = h.call fetch := rfl
  simp only [finish,play,eq,pure_bind,probeEq,c.read,bind_assoc]
  apply congrArg (Bind.bind _)
  funext v
  cases v with
  | none =>
    simp [play,result,validate,c.immediate 0 (by unfold SignedLimbs.small; decide),
      SignedLimbs.immediate]
  | some n => simp [play,result,fetchEq,c.fetch,tag]
theorem agreement (c : Laws s h a b vec enc bad) (ok : Ready d) (mem : Memory) :
    play (dispatch triple h d) (requests a b) (.probe,mem) =
      (do result bad enc (← eval s)) := by
  obtain ⟨out,eq⟩ := build c ok .probe mem
  have probeEq : (dispatch triple h d).call hasKey = h.call hasKey := rfl
  have extendEq : (dispatch triple h d).call ttl = h.call ttl := rfl
  simp only [requests,play,eq,pure_bind,probeEq,c.probe,eval,bind_assoc]
  apply congrArg (Bind.bind _)
  funext hit
  cases hit
  · simp [final_ok c ok]
  · obtain ⟨_,again⟩ := build c ok .read out
    simp [again,play,extendEq,c.renew,final_ok c ok]
end IdBalance
