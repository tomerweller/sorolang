import WasmHost

namespace WasmHost

private theorem map_back {f : α → Option β} {g : β → α}
    (back : ∀ {a b}, f a = some b → g b = a)
    {xs : List α} {ys : List β} (h : xs.mapM f = some ys) : ys.map g = xs := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; rfl
  | cons x xs ih =>
    simp [Option.bind_eq_some_iff] at h
    obtain ⟨v,hv,vs,hvs,rfl⟩ := h
    simp [back hv,ih hvs]

private theorem symbol_back (h : decodeSymbol dict w = some s) : shortSymbol s = w :=
  eq_of_beq (List.find?_some (p := fun t => shortSymbol t == w) h)

variable {hash : Bool}

private theorem num_back (h : decodeNum hash a = some n) : Num.atom n = a := by
  unfold decodeNum at h
  split at h <;> try contradiction
  · cases h; rfl
  split at h <;> try contradiction
  cases h
  rename_i w hw
  change Atom.word (w / 2^32 * 2^32 + 4) = Atom.word w
  apply congrArg Atom.word
  omega

private theorem value_back (h : decodeValue hash dict a = some v) : Value.atom v = a := by
  unfold decodeValue at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · split at h <;> cases h; rfl
  · split at h
    · obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
      exact congrArg Atom.word (symbol_back hs)
    · obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp h
      exact num_back hn

private theorem cell_back (h : decodeCell dict d a = some k) :
    Cell.arg k = a ∧ k.durability = d := by
  unfold decodeCell at h
  split at h <;> try contradiction
  all_goals
    obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
    simp [Cell.arg,symbol_back hs]

private theorem write_back (h : decodeWrite hash k v = some e) :
    request e = .host .write [k.arg,.scalar v,.scalar (.word k.durability)] := by
  unfold decodeWrite at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
      rename_i w hw
      simp [request, show w / 2^32 * 2^32 + 5 = w by omega]
    · obtain ⟨_,hv,rfl⟩ := Option.map_eq_some_iff.mp h
      simp [request,num_back hv]
  · obtain ⟨_,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    simp [request,num_back hv]

-- Every accepted effect preserves the exact symbolic import and operand
-- list. This includes dictionary lookups, even for an untrusted dictionary.
theorem decode_sound (h : decode hash dict r = some e) : request e = r := by
  unfold decode at h
  split at h <;> try contradiction
  all_goals simp [Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
  · subst e; rfl
  · obtain ⟨_,vs,rfl⟩ := h
    simp [request,map_back value_back vs]
  · obtain ⟨_,k,v⟩ := h
    rw [write_back v,(cell_back k).1,(cell_back k).2]
  · obtain ⟨_,k,rfl⟩ := h
    simp [request,(cell_back k).1,(cell_back k).2]
  · obtain ⟨_,k,_,a,_,b,rfl⟩ := h
    simp [request,(cell_back k).1,(cell_back k).2,num_back a,num_back b]
  · obtain ⟨_,a,_,b,rfl⟩ := h
    simp [request,num_back a,num_back b]
  · obtain ⟨_,ts,_,v,rfl⟩ := h
    simp [request,map_back value_back ts,value_back v]
  · cases hash <;> simp at h
    subst e; rfl
  · obtain ⟨_,a,_,b,rfl⟩ := h
    simp [request,num_back a,num_back b]

theorem effects_sound {calls : List Request} (h : calls.mapM (decode hash dict) = some es) :
    es.map request = calls :=
  map_back decode_sound h

def FaithfulRequests : Prop :=
  ∀ (ctx : Context) live fuel code dict calls es,
    requests ctx live fuel code [] = some calls →
    calls.mapM (decode ctx.hash dict) = some es →
    requests ctx live fuel code [] = some (es.map request)

theorem faithful : FaithfulRequests := by
  intro ctx live fuel code dict calls es trace recovered
  rw [effects_sound recovered,trace]

end WasmHost
