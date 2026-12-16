import RegistryRuntime
import PresetRead
namespace PresetMark
open WasmDecode WasmExecution
open WasmExpr (pack)
open RemovalImage (frame frame_run)
open RemovalCallers (addr addr_run)
open CheckedView (call const_run vector push)
open RankFrames (load)
open CheckedRole (localArgs)
open ListedWrite (gate guarded guardOps guard_run eventOps event_run emitted)
open CountFrames (literal literal_run longKey fromBytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 512
structure Entry where
  write : PresetRead.Entry
  auth : Nat × CheckedRemoval.Function
  error : Nat
  deriving DecidableEq
def reviewed (g : Nat) : Entry :=
  let token := ("value","token","Address",0)
  ⟨⟨("mark_preset_completed",[("token","Address"),("operator","Address")],
    [("stmt","do","",1),("call","@authorize","void",1),("value","operator","Address",0),
     ("stmt","write","finalized",2),token,("builtin","unit","Unit",0),("stmt","emit","",3),
     ("value","'preset_completed'","Symbol",0),token,("builtin","@empty_map","Map<Symbol,Val>",0)]),
    1,"PresetCompleted"⟩,(ListedWrite.reviewed true g 0).gate,2000⟩
structure Image where
  shared : RemovalImage.Image
  main : Body
  auth : Body
  g : Nat
  key : Nat
  topic : Nat
def decode (g : Nat) (bs md : Bytes) : Option Image := do
  let d ← ExportSlice.directory md bs
  let s ← RemovalImage.decode bs md
  let j := d.imports.length+g
  let main ← d.lookup (← d.exports.lookup "mark_preset_completed".toUTF8.toList)
  let auth ← d.lookup j
  guard (main.arity == 2 && auth.arity == 1)
  let key := RemovalImage.offset main.code 19
  let topic := RemovalImage.offset main.code 29
  let limit := max (key+15) (topic+16)
  guard (RenounceImage.literal d.data key 15 "PresetCompleted" &&
    RenounceImage.literal d.data topic 16 "preset_completed" && limit ≤ s.pair.ptr &&
    s.triple.all fun t => decide (limit ≤ t.ptr))
  return ⟨{s with slots := s.slots.set j gate},main.code,auth.code,j,key,topic⟩
def ops (i : Image) :=
  let p := i.shared.p
  addr 0 ++ (addr 1 ++ (32,1)::(16,i.g)::(26,0)::(literal i.key 15 p.sym ++
    (32,0)::(16,p.pair)::(66,2)::(66,1)::(16,p.put)::(26,0)::eventOps p i.topic 16))
def accepts (i : Image) :=
  let s := i.shared
  RemovalImage.linked s.slots s.p s.q && s.slots[i.g]? == some gate &&
  WasmKeyMemory.check s.pair.imports 2 s.pair.body == some s.pair.ptr &&
  i.auth == (0,guardOps s ++ [(11,0)]) && i.main == (0,ops i ++ [(11,0)])
def requests (i : Image) (a x : Nat) := Trace.request gate [x] fun _ =>
  longKey i.key 15 a fun k => .request SetterFrames.write [k,2,1] fun _ => emitted i.topic 16 a
structure Runs (i : Image) (a x : Nat) : Prop where
  valid : CheckedRole.Valid i.shared.pair
  entry : frame i.shared i.main 36 [a,x] = requests i a x
  auth : frame i.shared i.auth 22 [x] = guarded x
variable {i : Image} {a x : Nat}
theorem sound (ok : accepts i = true) (ha : a &&& 255 = 77) (hx : x &&& 255 = 77) : Runs i a x := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨links,g⟩,valid⟩,auth⟩,entry⟩ := ok
  obtain ⟨p,q⟩ := RemovalImage.links links
  refine ⟨valid,?_,?_⟩
  · let l := localArgs [a,x]
    rw [frame_run _ _ _ _ _ _ entry,ops,addr_run _ 29 0 l _ ha,addr_run _ 23 1 l _ hx,
      load _ 23,call g 22 _ _ _ rfl,requests]
    apply congrArg (Trace.request _ _)
    funext _
    rw [SetterFrames.drop_run _ 21,literal_run p.base.sym 18,longKey]
    apply congrArg (Trace.request _ _)
    funext name
    rw [load _ 17,call p.pair 16 _ _ _ rfl,IndexedFrames.withKey]
    apply congrArg (Trace.request _ _)
    funext k
    rw [const_run _ 15,const_run _ 14,call p.put 13 _ _ _ rfl]
    apply congrArg (Trace.request _ _)
    funext _
    rw [SetterFrames.drop_run _ 12,event_run p 0]
    rfl
  · rw [frame_run _ _ _ _ _ _ auth]
    exact guard_run _ p q.auth (localArgs [x])
open RemovalRuntime (Host Local Calls layer host base privateCall keyCall)
variable {m : Type → Type} [Monad m] [LawfulMonad m]
def outer (i : Image) (h : Host m) (g : Calls m) : Local m
  | ([],[20],1),args => play (layer h (base i.shared h g)) (frame i.shared i.auth 22 args) .ready
  | fn,args => base i.shared h g fn args
structure Laws (s : ListedWrite.Source m) (h : Host m) (g : Calls m) (o : ListedWrite.Objects)
    (i : Image) (name a x : Nat) : Prop where
  token : a &&& 255 = 77
  bound : a < 2^64
  fits : name < 2^64
  fail : h.call MemberFrames.fail [MemberFrames.errorWord 2000] .ready = (do s.deny; pure (2,.ready))
  auth : h.call CheckedAdmin.auth [x] .ready = (do s.auth; pure (2,.ready))
  key : h.call fromBytes [pack i.key,pack 15] .ready = pure (name,.ready)
  build : g.vector [name,a] = pure o.vec
  save : h.call SetterFrames.write [o.vec,2,1] .ready = (do s.change; pure (2,.ready))
  empty : h.call vector [] .ready = pure (o.empty,.ready)
  symbol : h.call fromBytes [pack i.topic,pack 16] .ready = pure (o.label,.ready)
  first : h.call push [o.empty,o.label] .ready = pure (o.first,.ready)
  second : h.call push [o.first,a] .ready = pure (o.topics,.ready)
  data : h.call MemberFrames.newMap [] .ready = pure (o.data,.ready)
  event : h.call SetterFrames.event [o.topics,o.data] .ready = (do s.emit; pure (2,.ready))
theorem agreement {s : ListedWrite.Source m} {h : Host m} {g : Calls m} {o : ListedWrite.Objects}
    {name : Nat} (c : Laws s h g o i name a x) (r : Runs i a x)
    (rank : g.rank x ManagerUpgrade.role = (do return CheckedRank.encode (← s.rank)))
    (stop : ∀ k t : Unit → m Nat, (s.deny >>= k) = (s.deny >>= t)) :
    play (layer h (outer i h g)) (frame i.shared i.main 36 [a,x]) .ready =
      (do ListedWrite.authorize s; s.change; s.emit; pure 2) := by
  let f := outer i h g
  have gateEq : f gate [x] = (do ListedWrite.authorize s; pure 2) := by
    change play (layer h (base i.shared h g)) (frame i.shared i.auth 22 [x]) .ready = _
    rw [r.auth,ListedWrite.manager_eq i.shared s c.fail c.auth rank stop]
  have build : f IndexedFrames.pair [name,a] = pure o.vec := by
    have bounds : ∀ j, j < 2 → localArgs [name,a] j < 2^64 := by
      intro j hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · exact c.fits
      · exact c.bound
    obtain ⟨out,exec,words,_⟩ := WasmKeyMemory.checked r.valid _ (fun _ => 0) bounds
    change keyCall h g i.shared.pair [name,a] = _
    simp only [keyCall,exec,List.length_cons,List.length_nil,true_and,↓reduceIte,words]
    exact c.build
  change play (layer h f) _ _ = _
  rw [r.entry,requests,privateCall _ _ _ rfl,gateEq]
  have pairEq : (layer h f).call IndexedFrames.pair [name,a] .ready = pure (o.vec,.ready) := by
    simp [layer,show IndexedFrames.pair.1 = [] from rfl,build]
  simp only [longKey,IndexedFrames.withKey,pairEq,pure_bind,
    play,host h f SetterFrames.write (by decide),c.save,bind_assoc,emitted,RenounceFrames.vec,
    host h f vector (by decide),host h f fromBytes (by decide),host h f push (by decide),
    host h f MemberFrames.newMap (by decide),host h f SetterFrames.event (by decide),
    c.key,c.empty,c.symbol,c.first,c.second,c.data,c.event]
theorem ends (r : Runs i a x) :
    RankFrames.Ends (frame i.shared i.main 36 [a,x]) ∧ RankFrames.Ends (frame i.shared i.auth 22 [x]) := by
  rw [r.entry,r.auth]
  refine ⟨.request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ =>
    .request fun _ _ => .request fun _ _ => .request fun _ _ => .request fun _ _ =>
    .request fun _ _ => .request fun _ _ => .result,.request fun _ _ => ?_⟩
  split
  · exact .request fun _ _ => .trap
  · exact .request fun _ _ => .result
end PresetMark
