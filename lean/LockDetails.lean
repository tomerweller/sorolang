import IdBalance
namespace LockDetails
open WasmDecode WasmExecution WasmStorage
open WasmExpr (pack shortSymbol)
open RankFrames (load triple Ends)
open CheckedRole (localArgs Helper)
open CheckedView (call const_run vector)
open CountFrames (fromBytes literal literal_run)
open MemberFrames (newMap insert)
open IndexedFrames (ttl)
open TransferBranches (guardOps guard_run)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 512
structure Entry where
  getter : SupplyRead.Entry
  empty : Nat × CheckedRemoval.Function
  details : List (String × String)
  tokens : List (String × String)
  deriving DecidableEq
def reviewed (j : Nat) : Entry :=
  let a := ("value","token","Address",0)
  let b := ("value","wallet","Address",0)
  let read := ("read","#schedules","Option<LockedDetails>",2)
  ⟨⟨("get_locked_details",[("token","Address"),("wallet","Address")],
    [("stmt","$if","",1),("builtin","@present","bool",1),read,a,b,
     ("stmt","extend","schedules",4),a,b,("value","501120","u32",0),("value","518400","u32",0),
     ("stmt","$end","",0),("stmt","return","",1),("default","@read_or","LockedDetails",2),
     read,a,b,("call","@empty_details","LockedDetails",0)]),1,"LockedDetails"⟩,
    (j,"empty_details",[],[("stmt","return","",1),("construct","@LockedDetails","LockedDetails",2),
     ("value","0i128","i128",0),("builtin","@empty_vec","Vec<LockedTokens>",0)]),
    [("total_locked","i128"),("locks","Vec<LockedTokens>")],[("amount","i128"),("release_ledger","u32")]⟩
def emptyFn : Import := ([],[89],0)
def locks := shortSymbol "locks"
structure Image where
  main : Body
  aux : Body
  helper : Helper
  data : Bytes
def decode (j : Nat) (bs md : Bytes) : Option Image := do
  let dir ← ExportSlice.directory md bs
  let main ← dir.lookup (← dir.exports.lookup "get_locked_details".toUTF8.toList)
  let aux ← dir.lookup 37
  guard (dir.imports.length == 33 && dir.imports.length+j == 37 && main.arity == 2 && aux.arity == 0)
  return ⟨main.code,aux.code,← RemovalImage.helper dir 86 3,dir.data⟩
def slots (i : Image) :=
  ((i.helper.imports ++ List.replicate 54 ([],[],0)).set 86 triple).set 37 emptyFn
def initial (i : Image) : WasmKeyMemory.Memory := fun j => i.data[j]?.getD 0
def emptyOps : Ops := [(16,8),(66,pack 35),(66,pack 12),(16,3),(66,11),(16,9),(66,locks),(16,10),(16,9)]
def make : Ops := literal 47 13 3 ++ [(32,0),(32,1),(16,86)]
def probe (j : Nat) := make ++ [(34,j),(66,1),(16,5),(167,0)]
def renew := make ++ [(66,1),(66,pack 501120),(66,pack 518400),(16,7),(26,0)]
def lastOps := probe 3 ++
  ([(4,126),(32,3),(66,1),(16,6)] ++ guardOps 4 76 ++ [(5,0),(16,37),(11,0)])
def ops := RemovalCallers.addr 0 ++ (RemovalCallers.addr 1 ++
  (probe 2 ++ ((4,64)::(renew ++ ((11,0)::lastOps)))))
def accepts (i : Image) :=
  let is := slots i
  is[3]? == some fromBytes && is[5]? == some hasKey && is[6]? == some fetch &&
  is[7]? == some ttl && is[8]? == some newMap && is[9]? == some insert && is[10]? == some CheckedView.vector &&
  is[37]? == some emptyFn && is[86]? == some triple &&
  WasmKeyMemory.check i.helper.imports 3 i.helper.body == some i.helper.ptr &&
  decide (i.helper.ptr+24 ≤ 65536) && decide (60 ≤ i.helper.ptr) &&
  CheckedCount.bytes (initial i) 35 12 == "total_locked".toUTF8.toList &&
  CheckedCount.bytes (initial i) 47 13 == "LockedDetails".toUTF8.toList &&
  i.aux == (0,emptyOps ++ [(11,0)]) && i.main == (3,ops ++ [(11,0)])
def empty (i : Image) := run (slots i) 10 i.aux.2.dropLast [] (localArgs [])
def trace (i : Image) (a b : Nat) := run (slots i) 56 i.main.2.dropLast [] (localArgs [a,b])
def construct := Trace.request newMap [] fun m => .request fromBytes [pack 35,pack 12] fun field =>
  .request insert [m,field,11] fun t => .request vector [] fun v =>
    .request insert [t,locks,v] fun obj => .result obj
def withKey (a b : Nat) (next : Nat → Trace) :=
  Trace.request fromBytes [pack 47,pack 13] fun sym => .request triple [sym,a,b] next
def finish (a b : Nat) := withKey a b fun k =>
  .request hasKey [k,1] fun t => if t%2^32 = 0 then .request emptyFn [] Trace.result else
    .request fetch [k,1] fun v => if v &&& 255 = 76 then .result v else .trap
def requests (a b : Nat) := withKey a b fun k =>
  .request hasKey [k,1] fun t => if t%2^32 = 0 then finish a b else
    withKey a b fun v => .request ttl [v,1,pack 501120,pack 518400] fun _ => finish a b
structure Links (is : List Import) : Prop where
  sym : is[3]? = some fromBytes
  has : is[5]? = some hasKey
  get : is[6]? = some fetch
  extend : is[7]? = some ttl
  map : is[8]? = some newMap
  add : is[9]? = some insert
  vec : is[10]? = some CheckedView.vector
  aux : is[37]? = some emptyFn
  build : is[86]? = some triple
variable {is : List Import} {i : Image}
theorem empty_run (h : Links is) (l : Locals) : run is 10 emptyOps [] l = construct := by
  rw [emptyOps,call h.map 9 _ _ _ rfl,construct]
  apply congrArg (Trace.request _ _)
  funext m
  rw [const_run _ 8,const_run _ 7]
  refine (SetterFrames.keep h.sym 6 _ [pack 12,pack 35] [m] l rfl).trans ?_
  apply congrArg (Trace.request _ _)
  funext field
  rw [const_run _ 5,call h.add 4 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext t
  rw [const_run _ 3]
  refine (SetterFrames.keep h.vec 2 _ [] [locks,t] l rfl).trans ?_
  apply congrArg (Trace.request _ _)
  funext v
  exact call h.add 1 [] [v,locks,t] l rfl
theorem make_run (h : Links is) (f : Nat) (tail : Ops) (l : Locals) :
    run is (f+6) (make ++ tail) [] l =
      withKey (l 0) (l 1) fun k => run is f tail [k] l := by
  rw [make,List.append_assoc,literal_run h.sym (f+3),withKey]
  apply congrArg (Trace.request _ _)
  funext sym
  exact call h.build f tail [l 1,l 0,sym] l rfl
theorem probe_run (h : Links is) (f j : Nat) (tail : Ops) (l : Locals) :
    run is (f+10) (probe j ++ tail) [] l =
      withKey (l 0) (l 1) fun k => .request hasKey [k,1] fun t =>
        run is f tail [t%2^32] (update l j k) := by
  rw [probe,List.append_assoc,make_run h (f+4)]
  apply congrArg (withKey _ _)
  funext k
  exact call h.has (f+1) ((167,0)::tail) [1,k] (update l j k) rfl
theorem renew_run (h : Links is) (f : Nat) (tail : Ops) (l : Locals) :
    run is (f+11) (renew ++ tail) [] l =
      withKey (l 0) (l 1) fun k => .request ttl [k,1,pack 501120,pack 518400] fun _ =>
        run is f tail [] l := by
  rw [renew,List.append_assoc,make_run h (f+5)]
  apply congrArg (withKey _ _)
  funext k
  exact call h.extend (f+1) ((26,0)::tail) [pack 518400,pack 501120,1,k] l rfl
theorem choose (is : List Import) (f b : Nat) (l : Locals) :
    run is (f+3) ([(4,126),(32,3),(66,1),(16,6)] ++ guardOps 4 76 ++ [(5,0),(16,37),(11,0)]) [b] l =
      if b = 0 then run is (f+2) [(16,37)] [] l else run is f ((16,6)::guardOps 4 76) [1,l 3] l := rfl
theorem last_run (h : Links is) (f : Nat) (l : Locals) :
    run is (f+22) lastOps [] l = finish (l 0) (l 1) := by
  rw [lastOps,probe_run h (f+12),finish]
  apply congrArg (withKey _ _)
  funext k
  apply congrArg (Trace.request _ _)
  funext b
  rw [choose is (f+9),call h.get (f+8) _ _ _ rfl,call h.aux (f+10) _ _ _ rfl]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext v
  rw [← List.append_nil (guardOps 4 76),guard_run _ (f+1)]
  rfl
theorem branch (is : List Import) (t : Nat) (l : Locals) :
    run is 34 ((4,64)::(renew ++ ((11,0)::lastOps))) [t] l =
      if t = 0 then run is 33 lastOps [] l else run is 33 (renew ++ lastOps) [] l := rfl
def Ready (d : Helper) (mem : WasmKeyMemory.Memory) :=
  IdBalance.Ready d ∧ 60 ≤ d.ptr ∧ CheckedCount.bytes mem 35 12 = "total_locked".toUTF8.toList ∧
    CheckedCount.bytes mem 47 13 = "LockedDetails".toUTF8.toList
theorem sound (ok : accepts i = true) (a b : Nat) (ha : a &&& 255 = 77) (hb : b &&& 255 = 77) :
    Ready i.helper (initial i) ∧ empty i = construct ∧ trace i a b = requests a b := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sym,has⟩,get⟩,ext⟩,map⟩,add⟩,vec⟩,aux⟩,build⟩,valid⟩,bound⟩,sep⟩,field⟩,key⟩,e⟩,body⟩ := ok
  have h : Links (slots i) := ⟨sym,has,get,ext,map,add,vec,aux,build⟩
  refine ⟨⟨⟨valid,bound⟩,sep,field,key⟩,?_,?_⟩
  · simp only [empty,e,List.dropLast_concat,empty_run h]
  let l := localArgs [a,b]
  simp only [trace,body,List.dropLast_concat]
  rw [ops,RemovalCallers.addr_run _ 49 0 l _ ha,RemovalCallers.addr_run _ 43 1 l _ hb,
    probe_run h 34,requests]
  apply congrArg (withKey _ _)
  funext k
  apply congrArg (Trace.request _ _)
  funext t
  rw [branch,last_run h 11,renew_run h 22]
  simp only [last_run h 0]
  rfl
theorem ends (a b : Nat) : Ends construct ∧ Ends (requests a b) := by
  have last : Ends (finish a b) := by
    refine .request fun _ _ => .request fun _ _ => .request fun _ _ => ?_
    split
    · exact .request fun _ _ => .result
    refine .request fun _ _ => ?_
    split
    · exact .result
    · exact .trap
  refine ⟨.request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ =>
    .request fun _ _ => .result,.request fun _ _ => .request fun _ _ => .request fun _ _ => ?_⟩
  split
  · exact last
  · exact .request fun _ _ => .request fun _ _ => .request fun _ _ => last
end LockDetails
