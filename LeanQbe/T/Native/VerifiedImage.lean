module

public import LeanQbe.T.Native.Spec

/-!
# Structural `CodeImage` Validation (`LeanQbe.T.Native.VerifiedImage`)

Arch-free, OS-neutral, pure Lean (`<= std3`, `0` `@[extern]`, `0` `unsafe`, `0` custom axioms,
`0` `Lean` meta imports) structural validation of `CodeImage` constants without ELF parsing:
`entryNamesNodup` and `CodeImage.checkValid` / `CodeImage.checkValid_spec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

/-! ## 1. `CodeImage` Structural Validation -/

/-- Decidable check that all exported entry symbol names in `entries` are pairwise distinct. -/
@[expose] public def entryNamesNodup : List (String × Nat) → Bool
  | [] => true
  | e :: rest => !rest.any (·.1 == e.1) && entryNamesNodup rest

public theorem entryNamesNodup_find?_eq_some :
    ∀ (es : List (String × Nat)), entryNamesNodup es = true →
      ∀ e ∈ es, es.find? (·.1 == e.1) = some e
  | [], _, _, hm => nomatch hm
  | x :: rest, hnd, e, hm => by
    simp only [entryNamesNodup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    rcases List.mem_cons.mp hm with rfl | hmem
    · simp [List.find?]
    · have hne : (x.1 == e.1) = false := by
        by_cases heq : x.1 = e.1
        · have hany : rest.any (·.1 == x.1) = true :=
            List.any_eq_true.mpr ⟨e, hmem, beq_iff_eq.mpr heq.symm⟩
          rw [hany] at hnd
          cases hnd.1
        · exact beq_false_of_ne heq
      simp only [List.find?, hne]
      exact entryNamesNodup_find?_eq_some rest hnd.2 e hmem

/-- Pure structural validator for a `CodeImage`: non-empty code bytes, non-empty unique in-bounds
exported entries (`off < img.text.size`), and coverage of all `reqEntries`. -/
@[expose] public def CodeImage.checkValid (img : CodeImage)
    (reqEntries : List String := []) : Except String CodeImage :=
  if img.text.isEmpty then
    .error "CodeImage.checkValid: empty code text"
  else if img.entries.isEmpty then
    .error "CodeImage.checkValid: empty entry table"
  else if !img.entries.all (fun e => !e.1.isEmpty && decide (e.2 < img.text.size)) then
    .error "CodeImage.checkValid: invalid entry name or out-of-bounds offset"
  else if !entryNamesNodup img.entries then
    .error "CodeImage.checkValid: duplicate entry symbol name"
  else if !reqEntries.all (fun g => img.entries.any (·.1 == g)) then
    .error "CodeImage.checkValid: missing required entry symbol"
  else
    .ok img

public theorem CodeImage.checkValid_spec (img out : CodeImage) (reqEntries : List String)
    (h : img.checkValid reqEntries = .ok out) :
    out = img ∧
    0 < img.text.size ∧
    img.entries ≠ [] ∧
    entryNamesNodup img.entries = true ∧
    (∀ e ∈ img.entries, !e.1.isEmpty = true ∧ e.2 < img.text.size ∧
      img.entry? e.1 = some e.2) ∧
    (∀ g ∈ reqEntries, ∃ off, img.entry? g = some off ∧ off < img.text.size) := by
  unfold CodeImage.checkValid at h
  split at h; · cases h
  next hneText =>
    split at h; · cases h
    next hneEnt =>
      split at h; · cases h
      next hall =>
        split at h; · cases h
        next hnd =>
          split at h; · cases h
          next hcov =>
            simp only [Except.ok.injEq] at h
            have hsz : 0 < img.text.size := by
              have hne : img.text.size ≠ 0 := by
                simpa [ByteArray.isEmpty, beq_iff_eq] using hneText
              omega
            have hentNe : img.entries ≠ [] := fun h0 => by simp [h0] at hneEnt
            have hnd' : entryNamesNodup img.entries = true := by
              cases h0 : entryNamesNodup img.entries with
              | true => rfl
              | false => simp [h0] at hnd
            have hall' : img.entries.all
                (fun e => !e.1.isEmpty && decide (e.2 < img.text.size)) = true := by
              cases h0 : img.entries.all
                  (fun e => !e.1.isEmpty && decide (e.2 < img.text.size)) with
              | true => rfl
              | false => simp [h0] at hall
            have hcov' : reqEntries.all (fun g => img.entries.any (·.1 == g)) = true := by
              cases h0 : reqEntries.all (fun g => img.entries.any (·.1 == g)) with
              | true => rfl
              | false => simp [h0] at hcov
            refine ⟨h.symm, hsz, hentNe, hnd', ?_, ?_⟩
            · intro e hem
              have hp := List.all_eq_true.mp hall' e hem
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
              have hfind := entryNamesNodup_find?_eq_some img.entries hnd' e hem
              exact ⟨hp.1, hp.2, by unfold CodeImage.entry?; rw [hfind]; rfl⟩
            · intro g hg
              have hp := List.all_eq_true.mp hcov' g hg
              rcases List.any_eq_true.mp hp with ⟨e, hem, heq⟩
              have hpe := List.all_eq_true.mp hall' e hem
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe
              have hfind := entryNamesNodup_find?_eq_some img.entries hnd' e hem
              have hnm : e.1 = g := beq_iff_eq.mp heq
              refine ⟨e.2, ?_, hpe.2⟩
              unfold CodeImage.entry?
              rw [← hnm, hfind]
              rfl

end LeanQbe.T.Native
