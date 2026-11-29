module

public import Kraken.Separation
import LeanQbe.T.Logic.MemLemmas

/-!
# `framecalc`: kernel lemmas

Domain-agnostic separation-logic lemmas the kernel needs, generic over Kraken's `⋆` on
`Std.ExtHashMap key value`. Nothing here mentions bytes, addresses or `Mem 64`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

namespace LeanQbe.T.FC

/-- Marks a rule hypothesis as an **obligation** (§15): it may be queued as a residual goal,
coupled to the target, when it cannot be decided at the time the rule fires (typically a length
whose list is still an unknown). Every other rule hypothesis is a **guard**: it must be proved when
the rule fires, or the rule does not fire (Bedrock's trigger conditions). -/
abbrev Later (P : Prop) : Prop := P

open Std Std.ExtHashMap

variable {key value : Type} [BEq key] [EquivBEq key] [Hashable key] [LawfulHashable key]
  [LawfulBEq key]

/-- Containment `m =*> P`: `P` holds of a sub-heap of `m`. Used for aliased read-only facts. -/
def contains (m : ExtHashMap key value) (P : ExtHashMap key value → Prop) : Prop :=
  ∃ F : ExtHashMap key value → Prop, (P ⋆ F) m

scoped notation:70 m " =*> " P => LeanQbe.T.FC.contains m P

/-- Frame-preserving forward implication on the first atom. -/
theorem sep_imp_l {H Q R : ExtHashMap key value → Prop} {m : ExtHashMap key value}
    (hf : ∀ m', H m' → Q m') (h : (H ⋆ R) m) : (Q ⋆ R) m := by
  obtain ⟨a, b, hu, hd, ha, hb⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨a, b, hu, hd, hf a ha, hb⟩

/-- `sep_ex_l` for a forward rule `H m → ∃ x, Q x m` (no pure conjunct). -/
theorem sep_ex_l' {α : Sort _} {H R : ExtHashMap key value → Prop}
    {Q : α → ExtHashMap key value → Prop} {m : ExtHashMap key value}
    (hf : ∀ m', H m' → ∃ x, Q x m') (h : (H ⋆ R) m) : ∃ x, (Q x ⋆ R) m := by
  obtain ⟨a, b, hu, hd, ha, hb⟩ := sep_iff.mp h
  obtain ⟨x, hq⟩ := hf a ha
  exact ⟨x, sep_iff.mpr ⟨a, b, hu, hd, hq, hb⟩⟩

/-- Frame-preserving forward implication whose conclusion opens an existential with a pure
side fact. -/
theorem sep_ex_l {α : Sort _} {H R : ExtHashMap key value → Prop} {P : α → Prop}
    {Q : α → ExtHashMap key value → Prop} {m : ExtHashMap key value}
    (hf : ∀ m', H m' → ∃ x, P x ∧ Q x m') (h : (H ⋆ R) m) : ∃ x, P x ∧ (Q x ⋆ R) m := by
  obtain ⟨a, b, hu, hd, ha, hb⟩ := sep_iff.mp h
  obtain ⟨x, hp, hq⟩ := hf a ha
  exact ⟨x, hp, sep_iff.mpr ⟨a, b, hu, hd, hq, hb⟩⟩

/-- `m =*> P` from a framed fact. -/
theorem contains_of_sep {P F : ExtHashMap key value → Prop} {m : ExtHashMap key value}
    (h : (P ⋆ F) m) : m =*> P := ⟨F, h⟩

end LeanQbe.T.FC
