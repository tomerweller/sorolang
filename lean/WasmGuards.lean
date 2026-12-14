import WasmHost

namespace WasmHost
open WasmExpr WasmDecode

-- The first host call (bytes_len for Bytes32) needs an object table.
-- Check all argument guards preceding it directly on raw machine words.
inductive GuardKind where
  | object (tag : Nat)
  | u32
  | boolean

abbrev GuardSlot := Nat × GuardKind

def guardSlots (e : Entry) : List GuardSlot :=
  if !e.exported then [] else
    (e.params.takeWhile (fun p => match p.2 with | .fixed _ => false | _ => true)).zipIdx.map
      fun ((_,ty),i) => (i, match ty with
        | .address => .object 77
        | .bytes => .object 72
        | .values => .object 75
        | .boolean => .boolean
        | _ => .u32)

def guardCode : GuardSlot → Ops
  | (i,.object tag) => [(32,i),(66,255),(131,0),(66,tag),(82,0),(4,64),(0,0),(11,0)]
  | (i,.u32) => u32Guard i
  | (i,.boolean) => [(32,i),(66,1),(86,0),(4,64),(0,0),(11,0)]

def validWord (l : Locals) : GuardSlot → Bool
  | (i,.object tag) => l i % 256 == tag
  | (i,.u32) => l i % 2^32 == 4
  | (i,.boolean) => decide (l i ≤ 1)

theorem guard_one (g : GuardSlot) (tail : Ops) (s : List Nat) (l : Locals) :
    block (guardCode g ++ tail) s l =
      if validWord l g then block tail s l else .trap := by
  obtain ⟨i,k⟩ := g
  cases k with
  | boolean =>
    change (if (if l i > 1 then 1 else 0 : Nat) = 0 then block tail s l else .trap) = _
    by_cases h : l i ≤ 1 <;> simp [validWord,h] <;> omega
  | object tag =>
    change (if (if l i &&& 255 = tag then 0 else 1 : Nat) = 0 then block tail s l else .trap) = _
    have mask : l i &&& 255 = l i % 256 := Nat.and_two_pow_sub_one_eq_mod _ 8
    rw [mask]
    by_cases h : l i % 256 = tag <;> simp [h,validWord]
  | u32 =>
    change (if (if l i % 2^32 = 4 then 0 else 1 : Nat) = 0 then block tail s l else .trap) = _
    by_cases h : l i % 2^32 = 4 <;> simp [validWord] <;> omega

theorem guard_all (gs : List GuardSlot) (tail : Ops) (s : List Nat) (l : Locals) :
    block (gs.flatMap guardCode ++ tail) s l =
      if gs.all (validWord l) then block tail s l else .trap := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons,List.append_assoc,guard_one,ih,List.all_cons]
    cases validWord l g <;> rfl

def prefixAt (wasm : WasmExpr.Bytes) (index : Nat) (gs : List GuardSlot) : Option Ops := do
  let m ← WasmDecode.parse wasm
  let (_,raw) ← m.bodies[index]?
  return raw.take (gs.flatMap guardCode).length

def GuardsChecked (wasm : WasmExpr.Bytes) (index : Nat) (e : Entry) : Prop :=
  ∃ code, prefixAt wasm index (guardSlots e) = some code ∧
    ∀ tail s l, block (code ++ tail) s l =
      if (guardSlots e).all (validWord l) then block tail s l else .trap

theorem check_guards (h : prefixAt wasm index (guardSlots e) =
    some ((guardSlots e).flatMap guardCode)) : GuardsChecked wasm index e :=
  ⟨_,h,guard_all _⟩

end WasmHost
