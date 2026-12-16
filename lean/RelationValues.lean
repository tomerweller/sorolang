import RelationImage
import RemovalRuntime
namespace RelationValues
open WasmExecution RelationCases
open WasmExpr (pack shortSymbol U)
open EmptySeeds (lengthFn itemFn)
open RemovalRuntime (Host)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {M : Type → Type} [Monad M] [LawfulMonad M]

-- Direct words must compare by value. A boxed symbol need not have a
-- unique handle; only the zero test on the host reply is observable.
structure Comparison (h : Host M) (w z : Nat) (actual expected : String) : Prop where
  boxed : ∃ r, h.call WideCompare.cmp [w,z] .ready = pure (r,.ready) ∧
    (r = 0 ↔ actual = expected)
def Long (h : Host M) (w : Nat) (actual : String) (ptr : Nat) (name : String) :=
  ∃ z, h.call CountFrames.fromBytes [pack ptr,pack name.length] .ready = pure (z,.ready) ∧
    z &&& 64 ≠ 0 ∧ Comparison h w z actual name
def Tag (h : Host M) (w : Nat) (actual : String) : RelationCases.Label → Prop
  | .direct name => if w &&& 64 = 0 then (w = shortSymbol name ↔ actual = name)
                    else Comparison h w (shortSymbol name) actual name
  | .literal ptr name => Long h w actual ptr name
def name : RelationCases.Label → String
  | .direct s | .literal _ s => s
def find (s : String) : List Arm → Option Bool
  | [] => none
  | a::as => if s = name a.label then some a.custom else find s as
variable {h : Host M} {w ptr v : Nat} {s t : String}
theorem long_eq (law : Long h w s ptr t) (yes no : Trace) :
    play h (LongUnionTag.test ptr t.length w yes no) .ready =
      play h (if s = t then yes else no) .ready := by
  obtain ⟨z,read,tag,⟨r,cmp,eq⟩⟩ := law
  have large : (w ||| z) &&& 64 ≠ 0 := by
    rw [Nat.and_or_distrib_right,Ne,Nat.or_eq_zero_iff]
    exact fun p => tag p.2
  simp only [LongUnionTag.test,play,read,pure_bind,large,↓reduceIte,cmp,eq]
theorem test_eq (a : Arm) (law : Tag h w s a.label) (yes no : Trace) :
    play h (test a w yes no) .ready =
      play h (if s = name a.label then yes else no) .ready := by
  cases e : a.label <;> simp only [test,e,Tag,name] at law ⊢
  · rename_i expected
    unfold UnionTag.test
    split at law
    · rename_i small
      by_cases same : s = expected <;> simp [small,law,same]
    · rename_i large
      obtain ⟨⟨r,call,eq⟩⟩ := law
      by_cases zero : r = 0 <;> simp [large,play,call,← eq,zero]
  · exact long_eq law yes no

structure Payload (h : Host M) (v : Nat) (extra : Bool) (n : U) : Prop where
  size : h.call lengthFn [v] .ready = pure (pack (if extra then 3 else 2),.ready)
  label : extra = true → ∃ z, h.call itemFn [v,pack 1] .ready = pure (z,.ready) ∧
    (z &&& 255 = 14 ∨ z &&& 255 = 74)
  value : h.call itemFn [v,pack (if extra then 2 else 1)] .ready = pure (pack n.val,.ready)
variable {n : U} {extra : Bool}
theorem payload_eq (law : Payload h v extra n) :
    play h (RelationPayload.requests v extra) .ready = pure (pack n.val) := by
  have tag : pack n.val % 2^32 = 4 := by unfold pack; omega
  have value := law.value
  rw [RelationPayload.requests,play,law.size,pure_bind]
  cases extra
  · simp only [Bool.false_eq_true,↓reduceIte] at value ⊢
    simp [RelationPayload.code,play,value,tag]
  · obtain ⟨z,get,ok⟩ := law.label rfl
    simp only [↓reduceIte] at value ⊢
    simp only [RelationPayload.named,RelationPayload.code,
      play,value,get,pure_bind,ok,tag,↓reduceIte]
theorem trace_eq (xs : List Arm) (tags : ∀ a ∈ xs, Tag h w s a.label)
    (matched : find s xs = some extra) (law : Payload h v extra n) :
    play h (trace v w xs) .ready = pure (pack n.val) := by
  induction xs with
  | nil => simp [find] at matched
  | cons a xs ih =>
    rw [trace,test_eq a (tags a (by simp))]
    rw [find] at matched
    split at matched
    · rename_i hit
      rw [ite_eq_left hit,Option.some.inj matched]
      exact payload_eq law
    · rename_i miss
      rw [ite_eq_right miss]
      exact ih (fun a ha => tags a (List.mem_cons_of_mem _ ha)) matched
inductive Kind where
  | residence | citizenship | personalFunds | taxResidency | personalCustom
  | incorporation | operating | taxJurisdiction | corporateFunds | corporateCustom
def owner : Kind → String
  | .residence | .citizenship | .personalFunds | .taxResidency | .personalCustom => "Individual"
  | _ => "Organization"
def relation : Kind → String
  | .residence => "Residence"
  | .citizenship => "Citizenship"
  | .personalFunds | .corporateFunds => "SourceOfFunds"
  | .taxResidency => "TaxResidency"
  | .incorporation => "Incorporation"
  | .operating => "OperatingJurisdiction"
  | .taxJurisdiction => "TaxJurisdiction"
  | .personalCustom | .corporateCustom => "Custom"
def custom : Kind → Bool
  | .personalCustom | .corporateCustom => true
  | _ => false
def armsFor (b : Nat) (k : Kind) :=
  if owner k = "Individual" then RelationCode.person b else RelationCode.org b
theorem selected (b : Nat) (k : Kind) :
    find (relation k) (armsFor b k) = some (custom k) := by
  cases k <;> rfl

structure Laws (h : Host M) (b x : Nat) (k : Kind) (n : U) (outer inner vec : Nat) : Prop where
  outerTag : h.call itemFn [x,pack 0] .ready = pure (outer,.ready)
  person : Long h outer (owner k) b "Individual"
  org : owner k = "Organization" → Long h outer (owner k) (b+46) "Organization"
  length : h.call lengthFn [x] .ready = pure (pack 2,.ready)
  child : h.call itemFn [x,pack 1] .ready = pure (vec,.ready)
  vector : vec &&& 255 = 75
  innerTag : h.call itemFn [vec,pack 0] .ready = pure (inner,.ready)
  tags : ∀ a ∈ armsFor b k, Tag h inner (relation k) a.label
  payload : Payload h vec (custom k) n
variable {b x outer inner vec : Nat} {k : Kind}
theorem nested_eq (c : Laws h b x k n outer inner vec) :
    play h (RelationCode.nested x (armsFor b k)) .ready = pure (pack n.val) := by
  simp only [RelationCode.nested,play,c.length,c.child,c.vector,c.innerTag,↓reduceIte,pure_bind]
  exact trace_eq _ c.tags (selected b k) c.payload
theorem agreement {i : RelationCode.Image} (ok : RelationCode.accepts i = true)
    (c : Laws h i.base x k n outer inner vec) :
    play h (RelationCode.execute i x) .ready = pure (pack n.val) := by
  rw [(RelationCode.sound ok x).2,RelationCode.requests,play,c.outerTag,pure_bind]
  have person := long_eq c.person
  change ∀ yes no, play h (LongUnionTag.test i.base 10 outer yes no) .ready = _ at person
  simp only [person]
  have eq := nested_eq c
  unfold armsFor at eq
  by_cases individual : owner k = "Individual"
  · rw [ite_eq_left individual] at eq ⊢
    exact eq
  · have org : owner k = "Organization" := by
      cases k <;> first | rfl | exact False.elim (individual rfl)
    rw [ite_eq_right individual] at eq ⊢
    have other := long_eq (c.org org)
    change ∀ yes no, play h (LongUnionTag.test (i.base+46) 12 outer yes no) .ready = _ at other
    rw [other,ite_eq_left org]
    exact eq
end RelationValues
