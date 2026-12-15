import PresetRead
namespace CountryRead
open WasmExecution WasmDecode WasmStorage
open WasmExpr (pack U)
open CountImage (Image initial)
open CountFrames (literal literal_run fromBytes)
open CheckedCount (bytes preserved)
open CheckedRole (localArgs Helper Host dispatch)
open RankFrames (load triple)
open CheckedView (call const_run)
open IndexedFrames (ttl)
open WasmKeyMemory (Memory)
open ListedRead (Source eval)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def label (restricted : Bool) := if restricted then "RestrictedCountry" else "AllowedCountry"
def name (restricted : Bool) := if restricted then "is_country_restricted" else "is_country_allowed"
def reviewed (restricted : Bool) : PresetRead.Entry :=
  let field := if restricted then "$countries_restricted" else "$countries_allowed"
  let t := ("value","token","Address",0)
  let n := ("value","country","u32",0)
  let hit := ("value","found","bool",0)
  ⟨(name restricted,[("token","Address"),("country","u32")],
    [("stmt","let","found",1),("builtin","@present","bool",1),
     ("read","#" ++ field,"Option<Unit>",2),t,n,("stmt","$if","",1),hit,
     ("stmt","extend",field,4),t,n,("value","501120","u32",0),
     ("value","518400","u32",0),("stmt","$end","",0),("stmt","return","",1),hit]),
    1,label restricted⟩
def decode (restricted : Bool) (bs md : Bytes) : Option Image := do
  let dir ← ExportSlice.directory md bs
  let main ← dir.lookup (← dir.exports.lookup (name restricted).toUTF8.toList)
  let j ← RemovalImage.atCall main.code 20
  let is := dir.imports
  guard (main.arity == 2 && is.length ≤ j && !(is.contains triple))
  let aux ← RemovalImage.helper dir j 3
  return ⟨⟨main.code,aux,⟨j,is.idxOf hasKey,is.idxOf fetch,is.idxOf ttl⟩⟩,
    dir.data,RemovalImage.offset main.code 15,is.idxOf fromBytes⟩
def slots (i : Image) :=
  let is := i.helper.imports
  is ++ (List.replicate (i.links.helper-is.length) ([],[],0) ++ [triple])
def number : Ops := [(32,1),(167,0),(65,4),(71,0),(4,64),(0,0),(11,0)]
def key (i : Image) (n : Nat) (tail : Ops) :=
  literal i.ptr n i.idx ++ (32,0)::(32,1)::(16,i.links.helper)::tail
def branch (i : Image) (n : Nat) := (34,3)::(167,0)::(4,64)::key i n
  [(66,1),(66,pack 501120),(66,pack 518400),(16,i.links.extend),(26,0),(11,0),(32,3)]
def ops (i : Image) (n : Nat) := RemovalCallers.addr 0 ++ (number ++ key i n
  ((34,2)::(66,1)::(16,i.links.has)::branch i n))
def accepts (text : Bytes) (i : Image) :=
  let is := slots i
  is[i.links.helper]? == some triple && is[i.links.has]? == some hasKey &&
  is[i.links.extend]? == some ttl && is[i.idx]? == some fromBytes &&
  WasmKeyMemory.check i.helper.imports 3 i.helper.body == some i.helper.ptr &&
  decide (i.ptr+text.length ≤ i.helper.ptr) && decide (i.helper.ptr+24 ≤ 65536) &&
  bytes (initial i) i.ptr text.length == text && i.code == (2,ops i text.length ++ [(11,0)])
def trace (i : Image) (a b : Nat) : Trace := Id.run do
  let (11,0)::rev := i.code.2.reverse | return .invalid
  return run (slots i) 36 rev.reverse [] (localArgs [a,b])
def withKey (ptr n a b : Nat) (k : Nat → Trace) :=
  Trace.request fromBytes [pack ptr,pack n] fun sym => .request triple [sym,a,b] k
def after (ptr n a b hit : Nat) := withKey ptr n a b fun v =>
  .request ttl [v,1,pack 501120,pack 518400] fun _ => .result hit
def requests (ptr n a b : Nat) := withKey ptr n a b fun v => .request hasKey [v,1] fun hit =>
  if hit%2^32 = 0 then .result hit else after ptr n a b hit
def Ready (text : Bytes) (d : Helper) (ptr : Nat) (mem : Memory) :=
  WasmKeyMemory.check d.imports 3 d.body = some d.ptr ∧ ptr+text.length ≤ d.ptr ∧
  d.ptr+24 ≤ 65536 ∧ bytes mem ptr text.length = text
theorem number_run (is : List Import) (l : Locals) (tag : l 1 % 2^32 = 4) (tail : Ops) :
    run is 30 (number ++ tail) [] l = run is 25 tail [] l := by
  refine Eq.trans (b := if (if l 1 % 2^32 = 4 then 0 else 1 : Nat) = 0 then
    run is 25 tail [] l else run is 25 ((0,0)::tail) [] l) ?_ ?_
  · rfl
  simp only [tag,↓reduceIte]
theorem key_run {i : Image} (sym : (slots i)[i.idx]? = some fromBytes)
    (link : (slots i)[i.links.helper]? = some triple) (f n : Nat) (tail : Ops) (l : Locals) :
    run (slots i) (f+6) (key i n tail) [] l =
      withKey i.ptr n (l 0) (l 1) fun v => run (slots i) f tail [v] l := by
  rw [key,literal_run sym (f+3),withKey]
  apply congrArg (Trace.request _ _)
  funext w
  rw [load _ (f+2),load _ (f+1),call link f _ _ _ rfl]
  rfl
theorem choose (i : Image) (n hit : Nat) (l : Locals) :
    run (slots i) 16 (branch i n) [hit] l = if hit%2^32 = 0 then .result hit else
      run (slots i) 13 (key i n [(66,1),(66,pack 501120),(66,pack 518400),
        (16,i.links.extend),(26,0),(32,3)]) [] (update l 3 hit) := rfl
theorem sound {i : Image} {text : Bytes} (ok : accepts text i = true) (a b : Nat)
    (ha : a &&& 255 = 77) (hb : b%2^32 = 4) :
    Ready text i.helper i.ptr (initial i) ∧ trace i a b = requests i.ptr text.length a b := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨link,has⟩,extend⟩,sym⟩,valid⟩,sep⟩,bound⟩,lit⟩,code⟩ := ok
  refine ⟨⟨valid,sep,bound,lit⟩,?_⟩
  let l := localArgs [a,b]
  have start : trace i a b = run (slots i) 36 (ops i text.length) [] l := by simp [trace,code,l]
  rw [start,ops,RemovalCallers.addr_run _ 29 0 l _ ha,number_run _ l hb,key_run sym link 19,requests]
  apply congrArg (withKey _ _ _ _)
  funext v
  rw [SetterFrames.tee _ 18,const_run _ 17,call has 16 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext hit
  rw [choose]
  split
  · rfl
  rw [key_run sym link 7,after]
  apply congrArg (withKey _ _ _ _)
  funext w
  rw [const_run _ 6,const_run _ 5,const_run _ 4,call extend 3 _ _ _ rfl]
  rfl
theorem ends (ptr n a b : Nat) : RankFrames.Ends (requests ptr n a b) := by
  refine .request fun _ _ => .request fun _ _ => .request fun _ _ => ?_
  split
  · exact .result
  · exact .request fun _ _ => .request fun _ _ => .request fun _ _ => .result
variable {m : Type → Type} [Monad m] [LawfulMonad m]
structure Laws (s : Source m) (h : Host m) (text : Bytes) (a b sym vec : Nat) : Prop where
  tag : a &&& 255 = 77
  token : a < 2^64
  country : b < 2^64
  keyBound : sym < 2^64
  symbol : ∀ st mem p, p+text.length ≤ 65536 → bytes mem p text.length = text →
    h.call fromBytes [pack p,pack text.length] (st,mem) = pure (sym,st,mem)
  vector : ∀ st mem p, p+24 ≤ 65536 → WasmKeyMemory.slice mem p 3 = [sym,a,b] →
    h.call WasmKeyMemory.fromMemory [pack p,pack 3] (st,mem) = pure (vec,st,mem)
  probe : ∀ mem, h.call hasKey [vec,1] (.probe,mem) =
    (do return ((← s.present).toNat,.read,mem))
  extend : ∀ mem, h.call ttl [vec,1,pack 501120,pack 518400] (.read,mem) =
    (do s.renew; pure (2,.read,mem))
variable {s : Source m} {h : Host m} {text : Bytes} {a b sym vec ptr : Nat}
  {d : Helper} {mem : Memory}
theorem build (c : Laws s h text a b sym vec) (ok : Ready text d ptr mem)
    (st : CheckedRole.Stage) (k : Nat → Trace) :
    ∃ out, Ready text d ptr out ∧ play (dispatch triple h d) (withKey ptr text.length a b k) (st,mem) =
      play (dispatch triple h d) (k vec) (st,out) := by
  obtain ⟨valid,sep,bound,lit⟩ := ok
  have fits : ∀ i, i < 3 → localArgs [sym,a,b] i < 2^64 := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact c.keyBound
    · exact c.token
    · exact c.country
  obtain ⟨out,exec,words,keep⟩ := WasmKeyMemory.checked valid _ mem fits
  have labelEq := c.symbol st mem ptr (by omega) lit
  change (dispatch triple h d).call fromBytes _ _ = _ at labelEq
  have callEq : (dispatch triple h d).call triple [sym,a,b] (st,mem) = pure (vec,st,out) := by
    simp only [dispatch,↓reduceIte,exec]
    exact c.vector st out _ bound words
  refine ⟨out,⟨valid,sep,bound,(preserved sep keep).trans lit⟩,?_⟩
  simp only [withKey,play,labelEq,pure_bind,callEq]
theorem agreement (c : Laws s h text a b sym vec) (ready : Ready text d ptr mem) :
    play (dispatch triple h d) (requests ptr text.length a b) (.probe,mem) =
      (do return (← eval s).toNat) := by
  obtain ⟨out,ok,eq⟩ := build c ready .probe
    (fun k => .request hasKey [k,1] fun v => if v%2^32 = 0 then .result v else after ptr text.length a b v)
  have probe : (dispatch triple h d).call hasKey = h.call hasKey := rfl
  have extend : (dispatch triple h d).call ttl = h.call ttl := rfl
  rw [requests,eq]
  simp only [play,probe,c.probe,bind_assoc,pure_bind,eval]
  apply congrArg (Bind.bind _)
  funext hit
  cases hit with
  | false => simp [play]
  | true =>
    obtain ⟨_,_,again⟩ := build c ok .read
      (fun k => .request ttl [k,1,pack 501120,pack 518400] fun _ => .result 1)
    simp [after,again,play,extend,c.extend]
end CountryRead
