import ByteSumSource
import WasmByteSum
import WasmHost

namespace ByteSumAgreement
open Soro Soro_EthAbi ByteSumSource WasmExecution WasmByteSum
open WasmExpr (pack)
open WasmByteRequests (lengthFn)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def spec := WasmHost.metadata (WasmHost.errors [("Decode".toUTF8.toList,1)] ++
  WasmHost.Entry.spec ⟨name,[],true,[("input".toUTF8.toList,.bytes)],.done,.concatSum 0 32 1 2⟩)

abbrev Machine := Runtime SoroM Unit
def Fits (x : Int) := 0 ≤ x ∧ x < 2^256

-- Words denote logical handles, not a claim about physical allocation.
structure Objects where
  bytes : Bytes → Nat
  word : Int → Nat

structure Laws (h : Machine) (o : Objects) : Prop where
  tag : ∀ xs, o.bytes xs &&& 255 = 72
  size : ∀ xs : Bytes, xs.length < 2^32 →
    h.call lengthFn [o.bytes xs] () = pure (pack xs.length,())
  trap : h.trap = throw .trap
  decode : h.call reject [2^32+3] () = throw (.contract .err_Decode)
  part : ∀ (xs : Bytes) (i : Nat), i+32 ≤ xs.length → xs.length < 2^32 →
    h.call slice [o.bytes xs,pack i,pack (i+32)] () = pure (o.bytes (chunk xs i),())
  fromBE : ∀ bs : Bytes, bs.length = 32 →
    h.call fromWord [o.bytes bs] () = pure (o.word (value bs),())
  nonvoid : ∀ x, Fits x → o.word x ≠ 2
  attempt : ∀ x y, Fits x → Fits y → h.call tryAdd [o.word x,o.word y] () =
    pure ((if x+y < 2^256 then o.word (x+y) else 2),())
  top : h.call limbs [max64,max64,max64,max64] () = pure (o.word (2^256-1),())
  one : o.word 1 = 268
  minus : ∀ x y, Fits x → Fits y → y ≤ x →
    h.call sub [o.word x,o.word y] () = pure (o.word (x-y),())
  toBE : ∀ x, Fits x → h.call toWord [o.word x] () = pure (o.bytes (beBytes x),())
  append : ∀ (head : Bytes) (x : Int), head.length = 32 → Fits x →
    h.call concat [o.bytes head,o.bytes (beBytes x)] () = pure (o.bytes (head ++ beBytes x),())

theorem correction (c : Laws h o) (head : Nat) (x y : Int) (hx : Fits x) (hy : Fits y)
    (over : 2^256 ≤ x+y) :
    play h (correct head (o.word x) (o.word y)) () =
      play h (finish head (o.word (y-(2^256-1-x)-1))) () := by
  unfold Fits at hx hy
  have gap : Fits (2^256-1-x) := by unfold Fits; omega
  have diff : Fits (y-(2^256-1-x)) := by unfold Fits; omega
  have first := c.minus (2^256-1) x (by unfold Fits; decide +kernel) hx (by omega)
  have second := c.minus y _ hy gap (by omega)
  have last := c.minus _ 1 diff (by unfold Fits; decide +kernel) (by omega)
  rw [c.one] at last
  simp only [correct,play,c.top,pure_bind,first,second,last]

theorem wrapping (c : Laws h o) (head : Nat) (x y : Int) (hx : Fits x) (hy : Fits y) :
    play h (add head (o.word x) (o.word y)) () =
      play h (finish head (o.word ((x+y) % 2^256))) () := by
  rw [← WasmHost.wrapSum_correct,WasmHost.wrapSum,Int.emod_eq_of_lt hx.1 hx.2,
    Int.emod_eq_of_lt hy.1 hy.2,add,play,c.attempt x y hx hy]
  by_cases ok : x+y < 2^256
  · have valid : Fits (x+y) := ⟨Int.add_nonneg hx.1 hy.1,ok⟩
    simp only [ok,↓reduceIte,pure_bind,c.nonvoid _ valid]
  · simp only [ok,↓reduceIte,pure_bind]
    exact correction c head x y hx hy (by omega)

theorem read_ok (c : Laws h o) (xs : Bytes) (i : Nat) (k : Nat → Trace)
    (len : i+32 ≤ xs.length) (bound : xs.length < 2^32) :
    play h (read (o.bytes xs) i (i+32) k) () =
      play h (k (o.word (value (chunk xs i)))) () := by
  rw [WasmByteSum.read,play,c.part xs i len bound]
  simp only [pure_bind,play,c.fromBE _ (length xs i len)]

theorem sum_ok (c : Laws h o) (xs : Bytes) (lower : 96 ≤ xs.length) (bound : xs.length < 2^32) :
    play h (sum (o.bytes xs)) () = pure (o.bytes (answer xs)) := by
  have b : Fits (value (chunk xs 32)) := WasmHost.word_safe.1 _ (length xs 32 (by omega))
  have d : Fits (value (chunk xs 64)) := WasmHost.word_safe.1 _ (length xs 64 lower)
  have valid (z : Int) : Fits (z % 2^256) :=
    ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  have get (i : Nat) (len : i+32 ≤ xs.length) (k : Nat → Trace) := read_ok c xs i k len bound
  have first : play h (sum (o.bytes xs)) () = play h
      (add (o.bytes (chunk xs 0)) (o.word (value (chunk xs 32))) (o.word (value (chunk xs 64)))) () := by
    unfold sum
    change play h (read (o.bytes xs) 32 (32+32) fun x =>
      read (o.bytes xs) 64 (64+32) fun y =>
        .request slice [o.bytes xs,pack 0,pack (0+32)] fun head => add head x y) () = _
    rw [get 32 (by omega),get 64 lower,play,c.part xs 0 (by omega) bound]
    simp only [pure_bind]
  rw [first,wrapping c _ _ _ b d]
  simp only [finish,play,c.toBE _ (valid _),pure_bind,
    c.append _ _ (length xs 0 (by omega)) (valid _),answer]

theorem agreement (c : Laws h o) (xs : Bytes) (bound : xs.length < 2^32) :
    play h (invoke image name [o.bytes xs]) () =
      (if xs.length ≤ 128 then
        if xs.length ≥ 96 then pure (o.bytes (answer xs)) else throw (.contract .err_Decode)
       else throw .trap) := by
  rw [execution _ (c.tag xs),maximum,play,c.size xs bound]
  have hi : pack xs.length ≤ pack 128 ↔ xs.length ≤ 128 := by unfold pack; omega
  have lo : pack xs.length ≥ pack 96 ↔ xs.length ≥ 96 := by unfold pack; omega
  simp only [pure_bind,hi]
  split
  · simp only [minimum,play,c.size xs bound,pure_bind,lo]
    split
    · exact sum_ok c xs (by omega) bound
    · simp [play,c.decode]
  · exact c.trap
end ByteSumAgreement
