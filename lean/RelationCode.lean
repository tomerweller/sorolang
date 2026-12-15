import RelationCases
namespace RelationCode
open WasmDecode WasmExecution RelationPayload RelationCases
open WasmExpr (pack)
open EmptySeeds (itemFn lengthFn)
open SetterFrames (tee)
open CheckedView (const_run call)
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def person (b : Nat) : List Arm :=
  [⟨.direct "Residence",8,9,false⟩,⟨.literal (b+10) "Citizenship",10,12,false⟩,
   ⟨.literal (b+21) "SourceOfFunds",13,15,false⟩,⟨.literal (b+34) "TaxResidency",16,18,false⟩,
   ⟨.direct "Custom",19,20,true⟩]
def org (b : Nat) : List Arm :=
  [⟨.literal (b+58) "Incorporation",28,30,false⟩,
   ⟨.literal (b+71) "OperatingJurisdiction",31,33,false⟩,
   ⟨.literal (b+92) "TaxJurisdiction",34,36,false⟩,
   ⟨.literal (b+21) "SourceOfFunds",37,39,false⟩,⟨.direct "Custom",40,41,true⟩]
def select (p : Slots) (v : Nat) (xs : List Arm) :=
  size p 2 2 ++ (fetch p 2 (v-2) 1 ++
    [(66,255),(131,0),(66,75),(82,0),(4,64),(0,0),(11,0),(32,v-2),
     (34,v),(66,pack 0),(16,p.get),(34,v-1)] ++ casesOps p v xs)
def second (p : Slots) (b : Nat) :=
  (32,1)::(LongUnionTag.ops (b+46) 12 p.sym 23 p.cmp ++
    (4,126)::rest (select p 27 (org b)) [(0,0)])
def ops (p : Slots) (b : Nat) :=
  [(32,0),(34,2),(66,pack 0),(16,p.get),(34,1)] ++
    (LongUnionTag.ops b 10 p.sym 3 p.cmp ++
      (4,126)::rest (select p 7 (person b)) (second p b))
def valid (p : Slots) (b : Nat) :=
  RelationCases.valid p 7 (person b) && RelationCases.valid p 27 (org b) &&
    arms 0 [] none (rest (select p 27 (org b)) [(0,0)]) == some (select p 27 (org b),[(0,0)],[]) &&
    arms 0 [] none (rest (select p 7 (person b)) (second p b)) ==
      some (select p 7 (person b),second p b,[])
def nested (x : Nat) (xs : List Arm) :=
  Trace.request lengthFn [x] fun n => if n = pack 2 then
    .request itemFn [x,pack 1] fun v => if v &&& 255 = 75 then
      .request itemFn [v,pack 0] fun tag => trace v tag xs
    else .trap
  else .trap
def requests (b x : Nat) := Trace.request itemFn [x,pack 0] fun tag =>
  LongUnionTag.test b 10 tag (nested x (person b))
    (LongUnionTag.test (b+46) 12 tag (nested x (org b)) .trap)
variable {is : List Import} {p : Slots}
theorem vec_run (is : List Import) (j w f : Nat) (tail : Ops) (l : Locals) :
    run is (f+7) ([(34,j),(66,255),(131,0),(66,75),(82,0),(4,64),(0,0),(11,0),(32,j)] ++ tail) [w] l =
      if w &&& 255 = 75 then run is f tail [w] (update l j w) else .trap := by
  refine Eq.trans (b := if (if w &&& 255 = 75 then 0 else 1 : Nat) = 0 then
    run is f tail [update l j w j] (update l j w) else .trap) ?_ ?_
  · rfl
  by_cases tag : w &&& 255 = 75 <;> simp [tag,update]
theorem select_run (h : Links is p) (v : Nat) (pos : 2 < v) (xs : List Arm)
    (len : xs.length = 5) (ok : RelationCases.valid p v xs = true) (f : Nat) (l : Locals) :
    run is (f+138) (select p v xs) [] l = nested (l 2) xs := by
  rw [select,size_run h (f+132),nested]
  apply congrArg (Trace.request _ _)
  funext n
  split
  · simp only [fetch,List.cons_append,List.nil_append]
    rw [RankFrames.load _ (f+132),const_run _ (f+131),call h.get (f+130) _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext w
    refine (vec_run is (v-2) w (f+123) ((34,v)::(66,pack 0)::(16,p.get)::(34,v-1)::casesOps p v xs) l).trans ?_
    split
    · rw [tee _ (f+122),const_run _ (f+121),call h.get (f+120) _ _ _ rfl]
      apply congrArg (Trace.request _ _)
      funext tag
      rw [tee _ (f+119)]
      let t := update (update (update l (v-2) w) v w) (v-1) tag
      have eq := RelationCases.runs h v xs ok t f
      rw [len,show t (v-1) = tag by simp [t,update],
        show t v = w by simp [t,update,show v ≠ v-1 by omega]] at eq
      exact eq
    · rfl
  · rfl
theorem runs (h : Links is p) (b : Nat) (ok : valid p b = true) (l : Locals) :
    run is 178 (ops p b) [] l = requests b (l 0) := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨hp,ho⟩,orgCut⟩,personCut⟩ := ok
  simp only [ops,List.cons_append,List.nil_append]
  rw [RankFrames.load _ 177,tee _ 176,const_run _ 175,call h.get 174 _ _ _ rfl,requests]
  apply congrArg (Trace.request _ _)
  funext tag
  rw [tee _ 173]
  apply LongUnionTag.cases_run h.cmp h.sym _ _ 156 _ _ _ _ _ _ _ personCut
  · intro label k
    rw [List.append_nil,show 156+k = (18+k)+138 by omega]
    exact select_run h 7 (by decide) _ rfl hp _ _
  · intro label k
    rw [List.append_nil,second,show 156+k = k+155+1 by omega,RankFrames.load _ (k+155)]
    apply LongUnionTag.cases_run h.cmp h.sym _ _ (k+138) _ _ _ _ _ _ _ orgCut
    · intro name j
      rw [List.append_nil,show k+138+j = k+j+138 by omega]
      exact select_run h 27 (by decide) _ rfl ho _ _
    · intro name j
      rw [show k+138+j = k+j+137+1 by omega]
      rfl
end RelationCode
