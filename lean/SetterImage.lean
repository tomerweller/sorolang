import CheckedSetter
namespace SetterImage
open WasmExecution WasmStorage CheckedSetter SetterFrames
open WasmDecode (Bytes Instruction)
open AdminImage (Image)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Extra where
  data : Bytes
  offsets : Data
  aux : CheckedRole.Helper
  id : Bytes
  links : Links

def initial (x : Extra) : WasmKeyMemory.Memory := fun j => x.data[j]?.getD 0

def info (bs md : Bytes) (i : Image) : Option Extra := do
  let dir ← ExportSlice.directory md bs
  let op : Instruction ← i.tail[2]?
  let (16,j) := op | none
  let aux ← dir.lookup j
  guard (aux.arity == 2 && j != i.index)
  let is := dir.imports
  let ptr ← WasmKeyMemory.check is 2 aux.code
  let offset := fun (idx : Nat) => do
    let inst : Instruction ← i.tail[idx]?
    let (66,w) := inst | none
    return w / 2^32
  let d := Data.mk (← offset 37) (← offset 44) (← offset 49)
  let links := Links.mk j (is.idxOf hasKey) (is.idxOf fetch) (is.idxOf write)
    (is.idxOf CheckedView.vector) (is.idxOf CheckedView.push) (is.idxOf CountFrames.fromBytes)
    (is.idxOf MemberFrames.newMap) (is.idxOf MemberFrames.insert) (is.idxOf event)
  return ⟨dir.data,d,⟨is,aux.code,ptr⟩,(toString (j-is.length)).toUTF8.toList,links⟩

def linked (i : Image) (x : Extra) :=
  let p := x.links
  let is := i.slots
  is[p.helper]? == some (marker x.id) && is[p.has]? == some hasKey &&
  is[p.get]? == some fetch && is[p.put]? == some write &&
  is[p.empty]? == some CheckedView.vector && is[p.append]? == some CheckedView.push &&
  is[p.sym]? == some CountFrames.fromBytes && is[p.map]? == some MemberFrames.newMap &&
  is[p.add]? == some MemberFrames.insert && is[p.log]? == some event

def ready (x : Extra) :=
  let d := x.offsets
  let a := x.aux
  WasmKeyMemory.check a.imports 2 a.body == some a.ptr && decide (a.ptr+16 ≤ 65536) &&
  decide (d.topic+18 ≤ a.ptr) && decide (d.previous+19 ≤ a.ptr) && decide (d.next+14 ≤ a.ptr) &&
  CheckedCount.bytes (initial x) d.topic 18 == "role_admin_changed".toUTF8.toList &&
  CheckedCount.bytes (initial x) d.previous 19 == "previous_admin_role".toUTF8.toList &&
  CheckedCount.bytes (initial x) d.next 14 == "new_admin_role".toUTF8.toList

def accepts (i : Image) (x : Extra) :=
  linked i x && ready x && i.tail == ops x.links x.offsets

def verified (bs md : Bytes) :=
  (AdminImage.decode .setRole bs md).any fun i => (info bs md i).any (accepts i)

theorem resolve {bs md : Bytes} (ok : verified bs md = true) {i : Image}
    (dec : AdminImage.decode .setRole bs md = some i) :
    ∃ x, info bs md i = some x ∧ Linked i.slots x.links (marker x.id) ∧
      Ready x.offsets x.aux (initial x) ∧ i.tail = ops x.links x.offsets := by
  rw [verified,dec,Option.any_some] at ok
  cases extra : info bs md i with
  | none => simp [extra] at ok
  | some x =>
    simp only [extra,Option.any_some,accepts,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨link,mem⟩,code⟩ := ok
    simp only [linked,Bool.and_eq_true,beq_iff_eq] at link
    simp only [ready,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at mem
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h,b⟩,g⟩,w⟩,v⟩,p⟩,s⟩,m⟩,a⟩,e⟩ := link
    obtain ⟨⟨⟨⟨⟨⟨⟨valid,bound⟩,st⟩,sp⟩,sn⟩,t⟩,prev⟩,n⟩ := mem
    exact ⟨x,rfl,⟨h,rfl,b,g,w,v,p,s,m,a,e⟩,⟨valid,bound,st,sp,sn,t,prev,n⟩,code⟩

theorem tail_run (i : Image) (x : Extra) (link : Linked i.slots x.links (marker x.id))
    (code : i.tail = ops x.links x.offsets) (l : WasmDecode.Locals) (admin : Nat) :
    AdminImage.rest .setRole i l 53 admin = requests (marker x.id) x.offsets (l 0) (l 1) := by
  rw [AdminImage.rest,code,runs link]
  rfl

variable {m : Type → Type} [Monad m] [LawfulMonad m]
def resume (bs md : Bytes) (h : Host m) (t : Trace) : m Nat := do
  let some i := AdminImage.decode .setRole bs md | return ← h.invalid
  let some x := info bs md i | return ← h.invalid
  play (CheckedRole.dispatch (marker x.id) h x.aux) t (none,initial x)

theorem composed {bs md : Bytes} (ok : verified bs md = true)
    {i : Image} (dec : AdminImage.decode .setRole bs md = some i)
    {s : Source m} {h : Host m} {o : Objects} {r a : String} (c : Laws s h o r a)
    (l : WasmDecode.Locals) (r0 : l 0 = o.sym r) (a1 : l 1 = o.sym a) (admin : Nat) :
    resume bs md h (AdminImage.rest .setRole i l 53 admin) =
      (do eval s reviewed r a; pure 2) := by
  obtain ⟨x,extra,link,mem,code⟩ := resolve ok dec
  simp only [resume,dec,extra,tail_run i x link code,r0,a1,agreement c mem]
end SetterImage
