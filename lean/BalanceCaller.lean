import BalanceMove
namespace BalanceCaller
open WasmExecution WasmDecode
open WasmExpr (pack)
open RankFrames (load Ends)
open CheckedView (call const_run vector push)
open BalanceEntry (registry)
open TransferBranches (address guardOps guard_run)
open TransferKind (tag number tag_run number_run)
open CountFrames (fromBytes)
open AssetCall (invokeFn)
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
def attempt : Import := ([100],[48],3)
def recoverFn : Import := ([],[87],2)
def moveFn : Import := ([],[88],5)
def slots := ((BalanceMath.slots.set 39 registry).set 51 moveFn).set 52 recoverFn
def decode (r h m : Nat) (bs md : Bytes) : Option Body := do
  let d ← ExportSlice.directory md bs
  let main ← d.lookup (← d.exports.lookup "on_transfer".toUTF8.toList)
  let reg ← d.lookup 39
  let move ← d.lookup 51
  let recover ← d.lookup 52
  let s ← RemovalImage.decode bs md
  let some triple := s.triple | none
  guard (d.imports == BalanceMath.imports && main.arity == 5 &&
    d.imports.length+r == 39 && d.imports.length+h == 52 && d.imports.length+m == 51 &&
    reg.arity == 2 && move.arity == 5 && recover.arity == 2 &&
    RenounceImage.literal d.data 105 15 "stored_identity" &&
    120 ≤ s.pair.ptr && 120 ≤ triple.ptr)
  return main.code
def finish : Ops := [(34,14),(32,9),(16,8),(66,0),(82,0),(4,64),(32,4),(32,14),
  (32,9),(32,2),(32,3),(16,51),(26,0),(11,0),(66,2)]
def source : Ops := [(34,12),(66,2),(82,0),(4,126),(32,12),(34,13),(66,2),(81,0),
  (4,64),(0,0),(11,0),(32,13),(5,0),(32,6),(32,10),(16,52),(11,0)] ++ finish
def found : Ops := [(34,11),(66,255),(131,0),(66,3),(81,0),(4,126),(66,2),(5,0),
  (32,11),(66,255),(131,0),(66,77),(82,0),(4,64),(0,0),(11,0),(32,11),(11,0)] ++ source
def send (arg j idx : Nat) (tail : Ops) := (66,pack 105)::(66,pack 15)::(16,3)::(16,9)::
  (LookupFrames.project 14 arg address j 77 ++ (16,10)::(16,idx)::tail)
def second := (33,9)::(32,6)::send 0 10 21 found
def first := (34,6)::send 1 7 20 (guardOps 8 77 ++ second)
def ops := tag 0 76 ++ (tag 1 76 ++ (number ++ (tag 3 75 ++ (tag 4 77 ++
  (32,4)::(32,2)::(16,39)::first))))
def accepts (b : Body) := b == (10,ops ++ [(11,0)])
def trace (b : Body) (x y w v a : Nat) :=
  run slots 118 b.2.dropLast [] (CheckedRole.localArgs [x,y,w,v,a])
def change (a s d w v : Nat) := Trace.request WideCompare.cmp [s,d] fun z =>
  if z = 0 then .result 2 else .request moveFn [a,s,d,w,v] fun _ => .result 2
def selectId (l : Locals) (y : Nat) :=
  if y = 2 then Trace.request recoverFn [l 6,l 10] fun s => change (l 4) s (l 9) (l 2) (l 3)
  else change (l 4) y (l 9) (l 2) (l 3)
def resolve (l : Locals) (y : Nat) :=
  if y &&& 255 = 3 then selectId l 2
  else if y &&& 255 = 77 then selectId l y else .trap
def query (fn : Import) (r x : Nat) (next : Nat → Nat → Trace) :=
  Trace.request fromBytes [pack 105,pack 15] fun name => .request vector [] fun v =>
    .request RenounceFrames.lookup [x,address] fun b =>
      if b &&& 255 = 77 then .request push [v,b] fun args => .request fn [r,name,args] (next b)
      else .trap
def requests (x y w v a : Nat) := Trace.request registry [a,w] fun r =>
  query invokeFn r y fun _ d => if d &&& 255 = 77 then
    query attempt r x fun b s => resolve (CheckedRole.localArgs [x,y,w,v,a,0,r,0,0,d,b]) s
  else .trap
theorem finish_run (f s : Nat) (l : Locals) :
    run slots (f+15) finish [s] l = change (l 4) s (l 9) (l 2) (l 3) := by
  let u := update l 14 s
  rw [finish,SetterFrames.tee _ (f+14),load _ (f+13),
    call (is := slots) (i := 8) (fn := WideCompare.cmp) rfl (f+12) _ _ _ rfl, change]
  apply congrArg (Trace.request _ _)
  funext z
  refine Eq.trans (b := if (if z = 0 then 0 else 1 : Nat) = 0 then Trace.result 2 else
    run slots (f+4) [(16,51),(26,0),(66,2)] [l 3,l 2,l 9,s,l 4] u) ?_ ?_
  · rfl
  rw [call (is := slots) (i := 51) (fn := moveFn) (by decide +kernel) (f+3) _ _ _ rfl]
  by_cases h : z = 0 <;> simp only [h,↓reduceIte] <;> rfl
theorem source_branch (f y : Nat) (l : Locals) :
    run slots (f+10) source [y] l =
      if y = 2 then run slots (f+4) ((16,52)::finish) [l 10,l 6] (update l 12 y)
      else run slots f finish [y] (update (update l 12 y) 13 y) := by
  refine Eq.trans (b := if (if y = 2 then 0 else 1 : Nat) = 0 then
    run slots (f+4) ((16,52)::finish) [l 10,l 6] (update l 12 y)
    else if (if y = 2 then 1 else 0 : Nat) = 0 then
      run slots f finish [y] (update (update l 12 y) 13 y) else .trap) ?_ ?_
  · rfl
  by_cases h : y = 2 <;> simp [h]
theorem source_run (f y : Nat) (l : Locals) :
    run slots (f+25) source [y] l = selectId l y := by
  rw [source_branch (f+15),finish_run f,
    call (is := slots) (i := 52) (fn := recoverFn) (by decide +kernel) (f+18) _ _ _ rfl,selectId]
  split
  · apply congrArg (Trace.request _ _)
    funext s
    rw [finish_run (f+3)]
    rfl
  · rfl
theorem found_branch (f y : Nat) (l : Locals) :
    run slots (f+13) found [y] l =
      if y &&& 255 = 3 then run slots (f+6) source [2] (update l 11 y)
      else if y &&& 255 = 77 then run slots f source [y] (update l 11 y) else .trap := by
  refine Eq.trans (b := if (if y &&& 255 = 3 then 1 else 0 : Nat) = 0 then
    if (if y &&& 255 = 77 then 0 else 1 : Nat) = 0 then
      run slots f source [y] (update l 11 y) else .trap
    else run slots (f+6) source [2] (update l 11 y)) ?_ ?_
  · rfl
  by_cases h : y &&& 255 = 3 <;> by_cases t : y &&& 255 = 77 <;> simp [h,t]
theorem found_run (y : Nat) (l : Locals) : run slots 38 found [y] l = resolve l y := by
  rw [found_branch 25,source_run 6,source_run 0]
  rfl
theorem send_run {idx : Nat} {fn : Import} (link : slots[idx]? = some fn) (arity : fn.2.2 = 3)
    (f arg j r : Nat) (tail : Ops) (l : Locals) :
    run slots (f+16) (send arg j idx tail) [r] l =
      query fn r (l arg) fun b y => run slots f tail [y] (update l j b) := by
  rw [send,const_run _ (f+15),const_run _ (f+14),query]
  refine (SetterFrames.keep (is := slots) (i := 3) (fn := fromBytes) rfl (f+13)
    _ [pack 15,pack 105] [r] l rfl).trans ?_
  apply congrArg (Trace.request _ _)
  funext name
  refine (SetterFrames.keep (is := slots) (i := 9) (fn := vector) rfl (f+12)
    _ [] [name,r] l rfl).trans ?_
  apply congrArg (Trace.request _ _)
  funext v
  rw [LookupFrames.project_run (is := slots) (idx := 14) rfl _ _ _ _ (f+2)]
  apply congrArg (Trace.request _ _)
  funext b
  split
  · refine (SetterFrames.keep (is := slots) (i := 10) (fn := push) rfl (f+1)
      _ [b,v] [name,r] _ rfl).trans ?_
    apply congrArg (Trace.request _ _)
    funext args
    rw [call link f _ [args,name,r] _ arity]
    rfl
  · rfl
theorem second_run (l : Locals) (d : Nat) :
    run slots 56 second [d] l =
      query attempt (l 6) (l 0) fun b s => resolve (update (update l 9 d) 10 b) s := by
  have set (f : Nat) (tail : Ops) : run slots (f+1) ((33,9)::tail) [d] l =
      run slots f tail [] (update l 9 d) := rfl
  rw [second,set 55,load _ 54,send_run (idx := 21) (fn := attempt) rfl rfl 38]
  simp only [found_run]
  rfl
theorem sound {b : Body} (ok : accepts b = true) {x y w v a : Nat}
    (hx : x &&& 255 = 76) (hy : y &&& 255 = 76) (hw : EmptyHook.tagged w)
    (hv : v &&& 255 = 75) (ha : a &&& 255 = 77) :
    trace b x y w v a = requests x y w v a := by
  simp only [accepts,beq_iff_eq] at ok
  let l := CheckedRole.localArgs [x,y,w,v,a]
  let u := update l 5 (l 2 &&& 255)
  simp only [trace,ok,List.dropLast_concat]
  rw [ops,tag_run _ 111 0 76 _ l hx,tag_run _ 105 1 76 _ l hy,number_run _ 94 _ l hw,
    tag_run _ 88 3 75 _ u hv,tag_run _ 82 4 77 _ u ha,load _ 82,load _ 81,
    call (is := slots) (i := 39) (fn := registry) (by decide +kernel) 80 _ _ _ rfl,requests]
  apply congrArg (Trace.request _ _)
  funext r
  rw [first,SetterFrames.tee _ 79,send_run (idx := 20) (fn := invokeFn) rfl rfl 63]
  simp only [guard_run _ 56,second_run]
  rfl
theorem ends {b : Body} (ok : accepts b = true) {x y w v a : Nat}
    (hx : x &&& 255 = 76) (hy : y &&& 255 = 76) (hw : EmptyHook.tagged w)
    (hv : v &&& 255 = 75) (ha : a &&& 255 = 77) : Ends (trace b x y w v a) := by
  have done (s d : Nat) : Ends (change a s d w v) := by
    refine .request fun _ _ => ?_
    split
    · exact .result
    · exact .request fun _ _ => .result
  have complete (fn : Import) (r z : Nat) (next : Nat → Nat → Trace)
      (h : ∀ j n, Ends (next j n)) : Ends (query fn r z next) := by
    refine .request fun _ _ => .request fun _ _ => .request fun j _ => ?_
    split
    · exact .request fun _ _ => .request fun n _ => h j n
    · exact .trap
  rw [sound ok hx hy hw hv ha]
  refine .request fun r _ => complete _ _ _ _ fun _ d => ?_
  split
  · refine complete _ _ _ _ fun z s => ?_
    have sel (n : Nat) : Ends (selectId (CheckedRole.localArgs [x,y,w,v,a,0,r,0,0,d,z]) n) := by
      unfold selectId
      split
      · exact .request fun t _ => done t d
      · exact done n d
    unfold resolve
    split
    · exact sel 2
    split
    · exact sel s
    · exact .trap
  · exact .trap
end BalanceCaller
