import LookupImage
namespace LookupFrames
open WasmExecution
open RemovalRuntime (Host Local layer host privateCall)
open RenounceFrames (lookup)
open MemberFrames (newMap insert)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
variable {M : Type → Type} [Monad M] [LawfulMonad M]
structure Objects where
  state : Bool → Nat
  tokenWord : Nat
  empty : Nat
  first : Nat
  second : Nat
structure MapLaws (h : Host M) (o : Objects) (r : Bool) : Prop where
  tag : o.tokenWord &&& 255 = 77
  tokenRead : ∀ b, h.call lookup [o.state b,token] .ready = pure (o.tokenWord,.ready)
  modeRead : ∀ b, h.call lookup [o.state b,mode] .ready = pure (r.toNat,.ready)
  foundRead : ∀ b, h.call lookup [o.state b,found] .ready = pure (b.toNat,.ready)
  empty : h.call newMap [] .ready = pure (o.empty,.ready)
  first : h.call insert [o.empty,token,o.tokenWord] .ready = pure (o.first,.ready)
  second : h.call insert [o.first,mode,r.toNat] .ready = pure (o.second,.ready)
  last : ∀ b : Bool, h.call insert [o.second,found,b.toNat] .ready = pure (o.state b,.ready)

-- Only the query selected by the immutable mode is callable. The
-- opposite marker is invalid rather than an assumed membership oracle.
def dispatch (h : Host M) (r : Bool) (decode : Nat → M Nat) (read : Nat → Nat → M Nat) : Local M
  | ([],[74],1),[x] => decode x
  | ([],[75],2),[a,n] => if r then h.invalid else read a n
  | ([],[76],2),[a,n] => if r then read a n else h.invalid
  | _,_ => h.invalid
variable {h : Host M} {o : Objects} {r b : Bool} {x v n : Nat}
theorem rebuild_eq (law : MapLaws h o r) (f : Local M) (b y : Bool) :
    play (layer h f) (rebuilt (o.state b) y.toNat) .ready = pure (o.state y) := by
  have bit : ¬r.toNat > 1 := by cases r <;> decide
  simp only [rebuilt,play,host h f newMap (by decide),host h f lookup (by decide),
    host h f insert (by decide),law.empty,law.tokenRead,law.tag,law.first,law.modeRead,bit,
    law.second,law.last,pure_bind,↓reduceIte]
variable {decodeFn : Nat → M Nat} {read : Nat → Nat → M Nat} {source : M Bool}
theorem probe_eq (law : MapLaws h o r) (b : Bool)
    (get : read o.tokenWord n = (do return (← source).toNat)) :
    play (layer h (dispatch h r decodeFn read)) (query (o.state b) n) .ready =
      (do return o.state (← source)) := by
  let f := dispatch h r decodeFn read
  let fn := if r.toNat%2^32 = 0 then allowed else restricted
  have localEq : f fn [o.tokenWord,n] = (do return (← source).toNat) := by
    cases r <;> exact get
  have mark : fn.1 = [] := by unfold fn; split <;> rfl
  change play (layer h f) _ _ = _
  have bit : ¬r.toNat > 1 := by cases r <;> decide
  simp only [query,play,host h f lookup (by decide),law.modeRead,pure_bind,bit,↓reduceIte]
  change play (layer h f) (probe fn (o.state b) n) .ready = _
  rw [probe,play,host _ _ lookup (by decide),law.tokenRead,pure_bind]
  simp only [law.tag,↓reduceIte,privateCall h f fn mark,localEq,bind_assoc,pure_bind,rebuild_eq law]
theorem agreement {i : Image} (ok : accepts i = true) (law : MapLaws h o r) (j : Nat)
    (fieldEq : h.call lookup [x,country] .ready = pure (v,.ready)) (tag : v &&& 255 = 75)
    (codeEq : decodeFn v = pure n)
    (get : b = false → read o.tokenWord n = (do return (← source).toNat)) :
    play (layer h (dispatch h r decodeFn read)) (execute i (o.state b) x j) .ready =
      ((if b then pure true else source) >>= fun hit => pure (o.state hit)) := by
  let f := dispatch h r decodeFn read
  have localEq : f code [v] = pure n := codeEq
  change play (layer h f) _ _ = _
  rw [sound ok,requests,play,host _ _ lookup (by decide),fieldEq,pure_bind]
  simp only [tag,↓reduceIte,privateCall h f code rfl,localEq,pure_bind,after,play,
    host h f lookup (by decide),law.foundRead]
  cases b
  · exact probe_eq (decodeFn := decodeFn) law false (get rfl)
  · simp only [↓reduceIte,pure_bind]
    exact rebuild_eq law f true true
end LookupFrames
