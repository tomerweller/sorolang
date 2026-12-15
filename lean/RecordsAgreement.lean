import RecordsSource
import WasmRecords

namespace RecordsAgreement
open Soro Soro_Records RecordsSource WasmRecords WasmExecution WasmByteRequests
open WasmExpr (U pack shortSymbol)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def spec := WasmEnumRecord.spec ⟨"entries","amount","status","Open","Closed","entry",
  (WasmRecords.save,WasmRecords.amount,WasmRecords.remove),
  ("id".toUTF8.toList,"amount".toUTF8.toList,"id".toUTF8.toList,"id".toUTF8.toList),
  [("Empty".toUTF8.toList,2),("Missing".toUTF8.toList,1)]⟩

abbrev Row := U × R_Status
def record (r : Row) : R_Entry := ⟨r.1.val,r.2⟩
def label : R_Status → String
  | .c_Open => "Open"
  | .c_Closed => "Closed"
abbrev Machine := Runtime SoroM (Option Nat)
structure Objects where
  empty : Nat
  head : Nat → Nat
  pair : Nat → U → Nat
  map : Nat
  first : U → Nat
  row : Row → Nat
  status : R_Status → Nat
  symbol : R_Status → Nat

def key (o : Objects) (i : U) := o.pair (shortSymbol "entries") i
def topics (o : Objects) (i : U) := o.pair (shortSymbol "entry") i
structure Laws (h : Machine) (o : Objects) (typed : U → SoroM (Option Row)) : Prop where
  stable : ∀ i : U, load i.val = (do let v ← typed i; pure (v.map record))
  empty : h.call vectorFn [] none = pure (o.empty,none)
  head : ∀ s, h.call pushFn [o.empty,shortSymbol s] none = pure (o.head (shortSymbol s),none)
  pair : ∀ s (i : U), h.call pushFn [o.head (shortSymbol s),pack i.val] none =
    pure (o.pair (shortSymbol s) i,none)
  newMap : h.call WasmRecords.newMap [] none = pure (o.map,none)
  first : ∀ x : U, h.call insert [o.map,shortSymbol "amount",pack x.val] none =
    pure (o.first x,none)
  second : ∀ x, h.call insert [o.first x,shortSymbol "status",o.head (shortSymbol "Open")] none =
    pure (o.row (x,.c_Open),none)
  put : ∀ i x, h.call putFn [key o i,o.row (x,.c_Open),0] none =
    (do store i.val (some (record (x,.c_Open))); pure (2,none))
  extend : ∀ i, h.call extendFn [key o i,0,pack 50,pack 100] none =
    (do renew (loc i.val) 50 100; pure (2,none))
  emit : ∀ i (x : U), h.call eventFn [topics o i,pack x.val] none =
    (do log "entry" i.val x.val; pure (2,none))
  erase : ∀ i, h.call deleteFn [key o i,0] none = (do store i.val none; pure (2,none))
  missing : h.call failFn [errorWord 1] none = throw (.contract .err_Missing)
  rejected : h.call failFn [errorWord 2] none = throw (.contract .err_Empty)
  has : ∀ i, h.call hasFn [key o i,0] none =
    (do let v ← typed i; pure (v.isSome.toNat,v.map o.row))
  get : ∀ i r, h.call getFn [key o i,0] (some (o.row r)) = pure (o.row r,none)
  mapTag : ∀ r, o.row r &&& 255 = 76
  field : ∀ r, h.call fieldFn [o.row r,shortSymbol "status"] none = pure (o.status r.2,none)
  vectorTag : ∀ s, o.status s &&& 255 = 75
  count : ∀ s, h.call countFn [o.status s] none = pure (pack 1,none)
  item : ∀ s, h.call itemFn [o.status s,pack 0] none = pure (o.symbol s,none)
  immediate : ∀ s t, o.symbol s &&& 64 = 0 → (o.symbol s = shortSymbol (label t) ↔ s = t)
  object : ∀ s t, o.symbol s &&& 64 ≠ 0 →
    ∃ r, h.call compareFn [o.symbol s,shortSymbol (label t)] none = pure (r,none) ∧ (r = 0 ↔ s = t)
  amount : ∀ r, h.call fieldFn [o.row r,shortSymbol "amount"] none = pure (pack r.1.val,none)

variable {typed : U → SoroM (Option Row)}
theorem index_ok (c : Laws h o typed) (s : String) (i : U) (k : Nat → Trace) :
    play h (index s (pack i.val) k) none = play h (k (o.pair (shortSymbol s) i)) none := by
  simp only [index,play,c.empty,c.head,c.pair,pure_bind]

theorem commit_ok (c : Laws h o typed) (i x : U) :
    play h (commit (pack i.val) (pack x.val)) none = (do
      store i.val (some (record (x,.c_Open)))
      renew (loc i.val) 50 100
      log "entry" i.val x.val
      pure 2) := by
  have put := c.put i x
  have ttl := c.extend i
  have event := c.emit i x
  unfold key at put ttl
  unfold topics at event
  simp only [commit,index_ok c,play,c.newMap,c.first,c.empty,c.head,c.second,put,ttl,event,
    bind_assoc,pure_bind]

theorem save_ok (c : Laws h o typed) (i x : U) :
    play h (invoke image WasmRecords.save [pack i.val,pack x.val]) none =
      (do f_save i.val x.val; pure 2) := by
  rw [save_run]
  by_cases pos : x.val > 0
  · rw [ite_eq_left pos,commit_ok c]
    simp [f_save,store,record,loc,log,pos]
  · rw [ite_eq_right pos,fail,play,c.rejected]
    have zero : x = 0 := Fin.ext (by simp; omega)
    subst x
    simp [f_save]
    <;> rfl

theorem remove_ok (c : Laws h o typed) (i : U) :
    play h (invoke image WasmRecords.remove [pack i.val]) none =
      (do f_remove i.val; pure 2) := by
  rw [remove_run,delete,index_ok c,play]
  have del := c.erase i
  unfold key at del
  rw [del]
  simp [play,store,loc,f_remove]

theorem compare_ok (c : Laws h o typed) (s t : R_Status) (yes no : Trace) :
    play h (compareTag (o.symbol s) (label t) yes no) none =
      play h (if s = t then yes else no) none := by
  by_cases small : o.symbol s &&& 64 = 0
  · simp only [compareTag,small,↓reduceIte,c.immediate s t small]
  · obtain ⟨r,call,eq⟩ := c.object s t small
    simp only [compareTag,small,↓reduceIte,play,call,pure_bind,eq]

def result (r : Row) := if r.2 = .c_Open then pack r.1.val else pack 0
theorem inspect_ok (c : Laws h o typed) (r : Row) :
    play h (inspect (o.row r)) none = pure (result r) := by
  simp only [inspect,play,c.field,c.vectorTag,c.count,c.item,pure_bind,↓reduceIte,select]
  rw [show "Open" = label .c_Open from rfl,compare_ok c]
  rcases r with ⟨x,s⟩
  cases s with
  | c_Open => simp only [value,play,c.amount,tag,result,pure_bind,↓reduceIte]
  | c_Closed =>
    rw [ite_eq_right (by simp),show "Closed" = label .c_Closed from rfl,compare_ok c]
    simp [play,result]

theorem read_ok (c : Laws h o typed) (i : U) :
    play h (read (pack i.val)) none =
      (do let some r ← typed i | throw (.contract .err_Missing)
          pure (result r)) := by
  rw [WasmRecords.read,index_ok c,play]
  have has := c.has i
  unfold key at has
  rw [has]
  simp only [bind_assoc,pure_bind]
  apply congrArg (fun f => typed i >>= f)
  funext v
  cases v with
  | none =>
    change play h (fail 1) none = _
    rw [fail,play,c.missing]
    rfl
  | some r =>
    have get := c.get i r
    unfold key at get
    simp [play,get,c.mapTag,inspect_ok c]

theorem amount_ok (c : Laws h o typed) (i : U) :
    play h (invoke image WasmRecords.amount [pack i.val]) none =
      (do return pack (← f_amount i.val).toNat) := by
  rw [amount_run,read_ok c]
  have loadEq : f_amount i.val = (do
      let r ← readM (← load i.val) (throw (.contract .err_Missing))
      let x ← (match r.f_status with
        | .c_Open => pure r.f_amount
        | .c_Closed => pure 0 : SoroM Int)
      pure x) := by
    simp [f_amount,load,loc] <;> congr 1
  rw [loadEq,c.stable]
  simp only [bind_assoc,pure_bind]
  apply congrArg (fun f => typed i >>= f)
  funext v
  cases v with
  | none => rfl
  | some r => rcases r with ⟨x,s⟩; cases s <;> rfl
end RecordsAgreement
