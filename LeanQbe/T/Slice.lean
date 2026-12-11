module

/-!
# List Contiguous Slice Predicate (`List.IsInfixAt`)

Arch-free contiguous slice predicate `List.IsInfixAt` and its indexing/splitting lemmas,
inlined out of `Kraken/Data/List/Infix.lean` (removed in upstream Kraken).
-/

set_option autoImplicit false

@[expose] public section

namespace List

universe u

/--
The first list is a contiguous sub-list of the second list starting at index `k`:
`l₁.IsInfixAt l₂ k` means `l₁` is a prefix of `l₂.drop k`.
-/
def IsInfixAt {α : Type u} (l₁ l₂ : List α) (k : Nat) : Prop :=
  l₁.IsPrefix (l₂.drop k)

variable {α : Type u} {l₁ l₂ a b : List α} {d : α} {k : Nat}

theorem isInfixAt_iff_getElem? :
    l₁.IsInfixAt l₂ k ↔ ∀ i (h : i < l₁.length), l₂[k + i]? = some l₁[i] := by
  simp [IsInfixAt, prefix_iff_getElem?, getElem?_drop]

theorem IsInfixAt.isInfix (h : l₁.IsInfixAt l₂ k) : l₁ <:+: l₂ :=
  IsInfix.trans (IsPrefix.isInfix (show l₁ <+: l₂.drop k from h)) (drop_suffix k l₂).isInfix

theorem isInfix_iff_exists_isInfixAt : l₁ <:+: l₂ ↔ ∃ k, l₁.IsInfixAt l₂ k := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.isInfix⟩
  obtain ⟨k, -, h⟩ := infix_iff_getElem?.mp h
  exact ⟨k, isInfixAt_iff_getElem?.mpr fun i hi => by rw [Nat.add_comm]; exact h i hi⟩

theorem IsInfixAt.cons (h : (d :: l₁).IsInfixAt l₂ k) :
    l₂[k]? = some d ∧ l₁.IsInfixAt l₂ (k + 1) := by
  have hk : k < l₂.length := by
    have := h.length_le
    grind
  unfold IsInfixAt at h ⊢
  rw [drop_eq_getElem_cons hk, cons_prefix_iff] at h
  grind

theorem IsInfixAt.append (h : (a ++ b).IsInfixAt l₂ k) :
    a.IsInfixAt l₂ k ∧ b.IsInfixAt l₂ (k + a.length) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨⟨b ++ t, by rw [← ht, append_assoc]⟩, ⟨t, ?_⟩⟩
  rw [← drop_drop, ← ht, append_assoc, drop_left]

theorem isInfixAt_singleton : [d].IsInfixAt l₂ k ↔ l₂[k]? = some d := by
  rw [isInfixAt_iff_getElem?]
  refine ⟨fun h => by simpa using h 0 (by simp), fun h i hi => ?_⟩
  obtain rfl : i = 0 := by simpa using hi
  simpa using h

end List
