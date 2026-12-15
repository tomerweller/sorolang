import CountryHook
import TransferHook
namespace CountryTransfer
open WasmExecution WasmDecode
open WasmExpr (pack shortSymbol)
open EmptySeeds (itemFn lengthFn)
open RankFrames (load Ends)
open CheckedView (call const_run)
open CountryHook (receiveFn transferFn project project_run suffix)
open TransferKind (sized choose tag tag_run number number_run fieldFn)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
structure Entry where
  main : CheckedRemoval.Function
  index : Nat
  helper : CheckedRemoval.Function
  fields : CheckedTransfer.Fields
  cases : RelationSource.Union
  deriving DecidableEq
def reviewed (r : Bool) (j : Nat) : Entry :=
  let token := ("value","token","Address",0)
  let kind := ("value","kind","TransferKind",0)
  let no := ("value","false","bool",0)
  let yes := ("value","true","bool",0)
  ⟨("on_transfer",[("_from","AccountSnapshot"),("to","AccountSnapshot"),("_amount","i128"),
     ("kind","TransferKind"),("token","Address")],
    [("stmt","do","",1),("call","@$countries_transfer","void",4),token,("field",".address","Address",1),
     ("value","to","AccountSnapshot",0),kind,if r then yes else no]),j,
    ("$countries_transfer",[("token","Address"),("recipient","Address"),("kind","TransferKind"),("restrict","bool")],
     [("stmt","let","exempt",1),("match","match:","bool",5),kind,
      ("branch","Standard","bool",1),no,("branch","Delegated","bool",1),no,
      ("branch","Forced","bool",1),yes,("branch","Recovery","bool",1),yes,
      ("stmt","$if","",1),("logic","!","bool",1),("value","exempt","bool",0),
      ("stmt","do","",1),("call","@$countries_receive","void",3),token,
      ("value","recipient","Address",0),("value","restrict","bool",0),("stmt","$end","",0)]),
    (EmptyHook.reviewed "").fields,(TransferKind.reviewed 0).cases⟩
structure Image where
  main : CountryHook.Image
  slots : List Import
  len : Nat
  get : Nat
  cmp : Nat
  target : Nat
  aux : Body
def decode (idx recv : Nat) (bs md : Bytes) : Option Image := do
  let main ← CountryHook.decode true idx bs md
  let d ← ExportSlice.directory md bs
  let is := d.imports
  let aux ← d.lookup (is.length+idx)
  let leaf ← d.lookup (is.length+recv)
  guard (leaf.arity == 3)
  return ⟨main,is ++ List.replicate recv ([],[255],0) ++ [receiveFn],
    is.idxOf lengthFn,is.idxOf itemFn,is.idxOf WideCompare.cmp,is.length+recv,aux.code⟩
def wrapper (i : CountryHook.Image) (r : Bool) := tag 0 76 ++ (tag 1 76 ++ (number ++
  (tag 3 75 ++ (tag 4 77 ++ (32,4)::(project i 1 6 ++ (32,3)::suffix i r)))))
def finish (i : Image) : Ops :=
  [(34,10),(80,0),(4,64),(32,0),(32,1),(32,3),(16,i.target),(26,0),(11,0),(66,2)]
def payload (i : Image) : Ops :=
  [(32,5),(66,pack 1),(16,i.get),(66,255),(131,0),(66,77),(82,0),(4,64),(0,0),(11,0)]
def hit (i : Image) (del : Bool) (z : Nat) : Ops :=
  [(32,5),(16,i.len),(66,pack (if del then 2 else 1)),(82,0),(4,64),(0,0),(11,0)] ++
    (if del then payload i else []) ++ [(66,z)]
def rest (i : Image) (del : Bool) (z : Nat) (miss : Ops) :=
  hit i del z ++ (5,0)::(miss ++ [(11,0)])
def arm (i : Image) (j : Nat) (name : String) (del : Bool) (z : Nat) (miss : Ops) :=
  UnionTag.ops j (shortSymbol name) i.cmp ++ (4,126)::rest i del z miss
def recovery (i : Image) := (32,4)::arm i 9 "Recovery" false 1 [(0,0)]
def forced (i : Image) := (32,4)::arm i 8 "Forced" false 1 (recovery i)
def delegated (i : Image) := (32,4)::arm i 7 "Delegated" true 0 (forced i)
def standard (i : Image) := arm i 6 "Standard" false 0 (delegated i)
def ops (i : Image) := [(32,2),(34,5),(66,pack 0),(16,i.get),(34,4)] ++ standard i ++ finish i
def accepts (r : Bool) (i : Image) :=
  i.main.slots[i.main.field]? == some fieldFn && i.main.slots[i.main.target]? == some transferFn &&
    i.slots[i.len]? == some lengthFn && i.slots[i.get]? == some itemFn &&
    i.slots[i.cmp]? == some WideCompare.cmp && i.slots[i.target]? == some receiveFn &&
    i.main.body == (2,wrapper i.main r ++ [(11,0)]) && i.aux == (7,ops i ++ [(11,0)])
def invoke (a b m : Nat) := Trace.request receiveFn [a,b,m] fun _ => .result 2
def outcome (l : Locals) (z : Nat) := if z = 0 then invoke (l 0) (l 1) (l 3) else Trace.result 2
structure Links (i : Image) : Prop where
  len : i.slots[i.len]? = some lengthFn
  get : i.slots[i.get]? = some itemFn
  cmp : i.slots[i.cmp]? = some WideCompare.cmp
  recv : i.slots[i.target]? = some receiveFn
variable {i : Image}
theorem finish_run (h : Links i) (f z : Nat) (l : Locals) :
    run i.slots (f+10) (finish i) [z] l = outcome l z := by
  refine Eq.trans (b := if (if z = 0 then 1 else 0 : Nat) = 0 then Trace.result 2 else
    run i.slots (f+4) [(16,i.target),(26,0),(66,2)] [l 3,l 1,l 0] (update l 10 z)) ?_ ?_
  · rfl
  rw [call h.recv (f+3) _ _ _ rfl,outcome]
  by_cases eq : z = 0 <;> simp only [eq,↓reduceIte] <;> rfl
theorem payload_run (h : Links i) (f : Nat) (tail : Ops) (l : Locals) :
    run i.slots (f+9) (payload i ++ tail) [] l = .request itemFn [l 5,pack 1] fun w =>
      if w &&& 255 = 77 then run i.slots (f+1) tail [] l else .trap := by
  simp only [payload,List.cons_append,List.nil_append]
  rw [load _ (f+8),const_run _ (f+7),call h.get (f+6) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  refine Eq.trans (b := if (if w &&& 255 = 77 then 0 else 1 : Nat) = 0 then
    run i.slots (f+1) tail [] l else .trap) ?_ ?_
  · rfl
  by_cases tag : w &&& 255 = 77 <;> simp [tag]
theorem length_run (h : Links i) (f n : Nat) (tail : Ops) (l : Locals) :
    run i.slots (f+6) ([(32,5),(16,i.len),(66,n),(82,0),(4,64),(0,0),(11,0)] ++ tail) [] l =
    .request lengthFn [l 5] fun w => if w = n then run i.slots (f+1) tail [] l else .trap := by
  simp only [List.cons_append,List.nil_append]
  rw [load _ (f+5),call h.len (f+4) _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  refine Eq.trans (b := if (if w = n then 0 else 1 : Nat) = 0 then
    run i.slots (f+1) tail [] l else .trap) ?_ ?_
  · rfl
  by_cases eq : w = n <;> simp [eq]
theorem hit_run (h : Links i) (f w : Nat) (del : Bool) (l : Locals) :
    run i.slots (f+24) (hit i del w ++ finish i) [] l = sized (l 5) del (outcome l w) := by
  rw [hit,List.append_assoc,List.append_assoc,length_run h (f+18),sized]
  apply congrArg (Trace.request _ _)
  funext n
  cases del <;> simp only [Bool.false_eq_true,↓reduceIte,List.nil_append,List.cons_append]
  · rw [const_run _ (f+18),finish_run h (f+8)]
  · rw [payload_run h (f+10)]
    simp only [const_run _ (f+10),finish_run h f]
theorem arm_run (h : Links i) (f j w z : Nat) (name : String) (del : Bool)
    (miss : Ops) (l : Locals) (next : Trace)
    (splitEq : arms 0 [] none (rest i del z miss ++ finish i) = some (hit i del z,miss,finish i))
    (cont : ∀ k, run i.slots (f+24+k) (miss ++ finish i) [] (update l j w) = next) :
    run i.slots (f+35) (arm i j name del z miss ++ finish i) [w] l =
    UnionTag.test w (shortSymbol name) (sized (update l j w 5) del (outcome (update l j w) z)) next := by
  rw [arm,List.append_assoc,List.cons_append]
  apply UnionTag.cases_run h.cmp (f+24) _ _ _ _ _ _ _ _ splitEq
  · intro k
    rw [show f+24+k = f+k+24 by omega]
    exact hit_run h _ _ _ _
  · exact cont
open TransferKind (lastTrace forcedTrace delegateTrace)
theorem recovery_run (h : Links i) (f : Nat) (l : Locals) :
    run i.slots (f+36) (recovery i ++ finish i) [] l = lastTrace (l 5) (l 4) := by
  rw [recovery,List.cons_append,load _ (f+35)]
  exact arm_run h f 9 (l 4) 1 "Recovery" false [(0,0)] l .trap rfl (fun k => by
    rw [show f+24+k = f+k+23+1 by omega]
    rfl)
theorem forced_run (h : Links i) (f : Nat) (l : Locals) :
    run i.slots (f+48) (forced i ++ finish i) [] l = forcedTrace (l 5) (l 4) := by
  rw [forced,List.cons_append,load _ (f+47)]
  exact arm_run h (f+12) 8 (l 4) 1 "Forced" false (recovery i) l (lastTrace (l 5) (l 4))
    rfl (fun k => by
      rw [show f+12+24+k = f+k+36 by omega]
      exact recovery_run h (f+k) (update l 8 (l 4)))
theorem delegated_run (h : Links i) (f : Nat) (l : Locals) :
    run i.slots (f+60) (delegated i ++ finish i) [] l =
      delegateTrace (l 5) (l 4) (invoke (l 0) (l 1) (l 3)) := by
  rw [delegated,List.cons_append,load _ (f+59)]
  exact arm_run h (f+24) 7 (l 4) 0 "Delegated" true (forced i) l (forcedTrace (l 5) (l 4))
    rfl (fun k => by
      rw [show f+24+24+k = f+k+48 by omega]
      exact forced_run h (f+k) (update l 7 (l 4)))
theorem standard_run (h : Links i) (f : Nat) (l : Locals) :
    run i.slots (f+71) (standard i ++ finish i) [l 4] l =
      choose (l 5) (l 4) (invoke (l 0) (l 1) (l 3)) := by
  exact arm_run h (f+36) 6 (l 4) 0 "Standard" false (delegated i) l
    (delegateTrace (l 5) (l 4) (invoke (l 0) (l 1) (l 3))) rfl (fun k => by
      rw [show f+36+24+k = f+k+60 by omega]
      exact delegated_run h (f+k) (update l 6 (l 4)))
def inner (i : Image) (a b v m : Nat) :=
  run i.slots 76 i.aux.2.dropLast [] (CheckedRole.localArgs [a,b,v,m])
def outer (i : Image) (x y n v a : Nat) :=
  run i.main.slots 52 i.main.body.2.dropLast [] (CheckedRole.localArgs [x,y,n,v,a])
def requests (y v a m : Nat) := Trace.request fieldFn [y,shortSymbol "address"] fun b =>
  if b &&& 255 = 77 then .request transferFn [a,b,v,m] fun _ => .result 2 else .trap
variable {r : Bool}
theorem inner_run (ok : accepts r i = true) (a b v m : Nat) :
    inner i a b v m = .request itemFn [v,pack 0] fun w => choose v w (invoke a b m) := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,len⟩,get⟩,cmp⟩,recv⟩,_⟩,aux⟩ := ok
  let l := CheckedRole.localArgs [a,b,v,m]
  simp only [inner,aux,List.dropLast_concat]
  simp only [ops,List.cons_append,List.nil_append]
  rw [load _ 75,SetterFrames.tee _ 74,const_run _ 73,call get 72 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext w
  rw [SetterFrames.tee _ 71]
  exact standard_run (i := i) ⟨len,get,cmp,recv⟩ 0 (update (update l 5 (l 2)) 4 w)
theorem outer_run (ok : accepts r i = true) {x y n v a : Nat}
    (hx : x &&& 255 = 76) (hy : y &&& 255 = 76) (hn : EmptyHook.tagged n)
    (hv : v &&& 255 = 75) (ha : a &&& 255 = 77) :
    outer i x y n v a = requests y v a r.toNat := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨field,target⟩,_⟩,_⟩,_⟩,_⟩,body⟩,_⟩ := ok
  let l := CheckedRole.localArgs [x,y,n,v,a]
  let u := update l 5 (l 2 &&& 255)
  simp only [outer,body,List.dropLast_concat]
  rw [wrapper,tag_run _ 45 0 76 _ l hx,tag_run _ 39 1 76 _ l hy,number_run _ 28 _ l hn,
    tag_run _ 22 3 75 _ u hv,tag_run _ 16 4 77 _ u ha,load _ 16,project_run field 6,requests]
  apply congrArg (Trace.request _ _)
  funext b
  split
  · rw [load _ 5,suffix,const_run _ 4,call target 3 _ _ _ rfl]
    rfl
  · rfl
theorem ends (ok : accepts r i = true) (a b v m : Nat) : Ends (inner i a b v m) := by
  rw [inner_run ok]
  have cb : Ends (invoke a b m) := .request fun _ _ => .result
  exact .request fun _ _ => TransferKind.test_ends _ _ (TransferKind.sized_ends _ _ cb)
    (TransferKind.test_ends _ _ (TransferKind.sized_ends _ _ cb)
      (TransferKind.test_ends _ _ (TransferKind.sized_ends _ _ .result)
        (TransferKind.test_ends _ _ (TransferKind.sized_ends _ _ .result) .trap)))
end CountryTransfer
