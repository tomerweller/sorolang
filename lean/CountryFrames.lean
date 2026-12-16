import CountryChange
namespace CountryChange
open WasmDecode WasmExecution
open RankFrames (triple load)
open CheckedView (call const_run vector push)
open RemovalImage (frame frame_run)
open RemovalCallers (addr_run)
open CheckedRole (localArgs)
open SetterFrames (drop_run keep)
open ListedWrite (gate guarded)
open EmptySeeds (lengthFn itemFn)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
variable {m : Mode} {i : Image}
structure Links (m : Mode) (i : Image) : Prop where
  base : RemovalEffects.Linked i.shared.slots i.shared.p
  auth : i.shared.slots[i.shared.q.auth]? = some CheckedAdmin.auth
  gateLink : i.shared.slots[i.g]? = some gate
  probe : i.shared.slots[i.q]? = some query
  fold : i.shared.slots[i.f]? = some batch
  cb : i.shared.slots[i.j]? = some step
  change : i.shared.slots[i.e]? = some effect
  len : i.shared.slots[i.len]? = some lengthFn
  get : i.shared.slots[i.get]? = some itemFn
  key : i.shared.slots[i.triple]? = some triple
  valid : ∃ aux, i.shared.triple = some aux ∧ WasmKeyMemory.check aux.imports 3 aux.body = some aux.ptr
  main : i.main = (0,mainOps m i ++ [(11,0)])
  guardBody : i.auth = (0,ListedWrite.guardOps i.shared ++ [(11,0)])
  loopBody : i.fold = (if discard m then 5 else 6,CountryFold.ops (discard m) i.len i.get i.j ++ [(11,0)])
  callback : i.callback = (0,stepOps m i ++ [(11,0)])
  writeBody : i.change = (0,changeOps m i ++ [(11,0)])
theorem links (ok : accepts m i = true) : Links m i := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨base,g⟩,q⟩,f⟩,j⟩,e⟩,len⟩,get⟩,k⟩,valid⟩,main⟩,auth⟩,fold⟩,cb⟩,write⟩ := ok
  obtain ⟨p,r⟩ := RemovalImage.links base
  refine ⟨p,r.auth,g,q,f,j,e,len,get,k,?_,main,auth,fold,cb,write⟩
  cases eq : i.shared.triple <;> simp [eq,RankImage.helperOK] at valid ⊢
  exact valid
def applied (m : Mode) (i : Image) (a b : Nat) :=
  CountryRead.withKey i.data.key (keyLen m) a b fun k =>
    if m.add then .request SetterFrames.write [k,2,1] fun _ => SupplyEffect.emitted i.data a b
    else .request RenounceFrames.remove [k,1] fun _ => SupplyEffect.emitted i.data a b
theorem change_run (h : Links m i) (a b : Nat) :
    frame i.shared i.change 25 [a,b] = applied m i a b := by
  rw [frame_run _ _ _ _ _ _ h.writeBody,changeOps,CountFrames.literal_run h.base.base.sym 22,
      applied,CountryRead.withKey]
  apply congrArg (Trace.request _ _)
  funext sym
  rw [load _ 21,load _ 20,call h.key 19 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext k
  split
  · simp only [List.cons_append,List.nil_append]
    rw [const_run _ 18,const_run _ 17,call h.base.put 16 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext _
    rw [drop_run _ 15,SupplyEffect.event_run h.base 0]
    rfl
  · simp only [List.cons_append,List.nil_append]
    rw [const_run _ 18,call h.base.base.del 17 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext _
    rw [drop_run _ 16,SupplyEffect.event_run h.base 1]
    rfl
def updateIf (m : Mode) (a b : Nat) :=
  Trace.request query [a,b] fun w =>
    if (if m.add then decide (w = 0) else decide (w % 2^32 ≠ 0)) then
      .request effect [a,b] fun _ => .result a
    else .result a
theorem choose (m : Mode) (i : Image) (w : Nat) (l : Locals) :
    run i.shared.slots 8 [(if m.add then 80 else 167,0),(4,64),
      (32,0),(32,1),(16,i.e),(26,0),(11,0),(32,0)] [w] l =
    if (if m.add then (if w = 0 then 1 else 0) else w%2^32) = 0 then .result (l 0)
    else run i.shared.slots 6 [(32,0),(32,1),(16,i.e),(26,0),(32,0)] [] l := by
  cases h : m.add <;> rfl
theorem step_run (h : Links m i) (a b j : Nat) :
    frame i.shared i.callback 11 [a,b,j] = updateIf m a b := by
  rw [frame_run _ _ _ _ _ _ h.callback,stepOps,load _ 10,load _ 9,call h.probe 8 _ _ _ rfl,updateIf]
  apply congrArg (Trace.request _ _)
  funext w
  rw [choose,load _ 5,load _ 4,call h.change 3 _ _ _ rfl]
  cases m.add
  · by_cases z : w%2^32 = 0 <;> simp [z,localArgs] <;> rfl
  · by_cases z : w = 0 <;> simp [z,localArgs] <;> rfl
theorem auth_run (h : Links m i) (x : Nat) :
    frame i.shared i.auth 22 [x] = guarded x := by
  rw [frame_run _ _ _ _ _ _ h.guardBody]
  exact ListedWrite.guard_run _ h.base h.auth (localArgs [x])
def invokeBatch (a v : Nat) := Trace.request batch [a,v] fun _ => .result 2
def requests (m : Mode) (a b x : Nat) := Trace.request gate [x] fun _ =>
  if m.batch then invokeBatch a b else
    .request vector [] fun v => .request push [v,b] fun t => invokeBatch a t
theorem number_run (is : List Import) (f : Nat) (l : Locals) (tag : l 1 % 2^32 = 4) (tail : Ops) :
    run is (f+5) (CountryRead.number ++ tail) [] l = run is f tail [] l := by
  refine Eq.trans (b := if (if l 1 % 2^32 = 4 then 0 else 1 : Nat) = 0 then
    run is f tail [] l else run is f ((0,0)::tail) [] l) ?_ ?_
  · rfl
  simp only [tag,↓reduceIte]
theorem vector_run (is : List Import) (f : Nat) (l : Locals) (tag : l 1 &&& 255 = 75) (tail : Ops) :
    run is (f+7) (ScopedBatch.tag 1 75 ++ tail) [] l = run is (f+1) tail [] l := by
  refine Eq.trans (b := if (if l 1 &&& 255 = 75 then 0 else 1 : Nat) = 0 then
    run is (f+1) tail [] l else .trap) ?_ ?_
  · rfl
  rw [tag]; rfl
theorem main_run (h : Links m i) (a b x : Nat) (ha : a &&& 255 = 77)
    (hb : if m.batch then b &&& 255 = 75 else b%2^32 = 4) (hx : x &&& 255 = 77) :
    frame i.shared i.main 29 [a,b,x] = requests m a b x := by
  let l := localArgs [a,b,x]
  rw [frame_run _ _ _ _ _ _ h.main,mainOps,addr_run _ 22 0 l _ ha,requests]
  split at hb <;> rename_i mode
  · simp only [mode,↓reduceIte,List.cons_append,List.nil_append]
    rw [vector_run _ 16 l hb,addr_run _ 10 2 l _ hx,load _ 10,call h.gateLink 9 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext _
    rw [drop_run _ 8,load _ 7,load _ 6,call h.fold 5 _ _ _ rfl]
    rfl
  · simp only [mode,Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append]
    rw [number_run _ 18 l hb,addr_run _ 11 2 l _ hx,load _ 11,call h.gateLink 10 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext _
    rw [drop_run _ 9,load _ 8]
    refine Eq.trans (keep h.base.base.base.1 7 _ [] [a] l rfl) ?_
    apply congrArg (Trace.request _ _)
    funext v
    rw [load _ 6]
    refine Eq.trans (keep h.base.base.base.2.1 5 _ [b,v] [a] l rfl) ?_
    apply congrArg (Trace.request _ _)
    funext t
    rw [call h.fold 4 _ _ _ rfl]
    rfl
def loopTrace (i : Image) (n : Nat) (args : List Nat) :=
  frames (SingletonSeeds.module i.shared.slots) (n*22+19) [] i.fold.2.dropLast [] (localArgs args)
theorem ends (h : Links m i) (a b x v n : Nat) (ha : a &&& 255 = 77)
    (hb : if m.batch then b &&& 255 = 75 else b%2^32 = 4) (hx : x &&& 255 = 77)
    (bound : n < 2^32) :
    RankFrames.Ends (frame i.shared i.main 29 [a,b,x]) ∧
    RankFrames.Ends (frame i.shared i.auth 22 [x]) ∧
    (∃ k, loopTrace i n [a,v] = .request lengthFn [v] k ∧ RankFrames.Ends (k (WasmExpr.pack n))) ∧
    ∀ w j, RankFrames.Ends (frame i.shared i.callback 11 [a,w,j]) ∧
      RankFrames.Ends (frame i.shared i.change 25 [a,w]) := by
  rw [main_run h _ _ _ ha hb hx,auth_run h]
  refine ⟨.request fun _ _ => ?_,.request fun _ _ => ?_,?_,?_⟩
  · split
    · exact .request fun _ _ => .result
    · exact .request fun _ _ => .request fun _ _ => .request fun _ _ => .result
  · split
    · exact .request fun _ _ => .trap
    · exact .request fun _ _ => .result
  · obtain ⟨k,init,rest⟩ := CountryFold.runs h.len h.get h.cb rfl (discard m) n bound (localArgs [a,v])
    refine ⟨k,?_,?_⟩
    · simp only [loopTrace,h.loopBody,List.dropLast_concat,init]; rfl
    · rw [rest]; exact CountryFold.ends _ _ _ _ _
  · intro w j
    rw [step_run h,change_run h]
    refine ⟨.request fun _ _ => ?_,.request fun _ _ => .request fun _ _ => ?_⟩
    · split <;> split
      all_goals first | exact .request fun _ _ => .result | exact .result
    · have event : RankFrames.Ends (SupplyEffect.emitted i.data a w) :=
        .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ =>
          .request fun _ _ => .request fun _ _ => .request fun _ _ => .result
      split <;> exact .request fun _ _ => event
end CountryChange
