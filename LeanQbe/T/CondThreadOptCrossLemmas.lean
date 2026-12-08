module

public import LeanQbe.T.CondThreadOptLemmas5
import LeanQbe.T.OpsLemmas

/-!
# Soundness Proofs for `CondThreadOptCross` (`LeanQbe.T.CondThreadOptCrossLemmas`)

Re-exports the cross-block path-fact and guard-head jump-threading soundness theorems
(`Func.crossWithPlan_{wf,spec,callsOk}`, `Func.crossOptOnce_{wf,spec,callsOk}`,
`Func.pathCondOpt_{wf,spec,callsOk}`, `Func.pathCondOptWith_{wf,spec,callsOk}`) and proves
disjunctive lattice soundness for multi-arm comparison and constant-range path-fact intersection
(`joinCmpOp_sound`, `joinConstCmpFacts_sound`, `joinCmpFacts_sound`, `intersectFacts_sound`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

open CondThreadOpt
open CondThreadOptImpl

namespace CondThreadOptImpl

/-- Every `joinCmpOp o₁ o₂ = some oj` is implied by both `o₁` and `o₂` via `cmpImplies`. -/
theorem joinCmpOp_cmpImplies {o₁ o₂ oj : CmpOp} (h : joinCmpOp o₁ o₂ = some oj) :
    cmpImplies o₁ oj = some true ∧ cmpImplies o₂ oj = some true := by
  cases o₁ <;> cases o₂ <;> simp only [joinCmpOp] at h <;> cases h <;> decide

/-- Disjunctive bitvector comparison soundness of `joinCmpOp`. -/
theorem joinCmpOp_sound {o₁ o₂ oj : CmpOp} (h : joinCmpOp o₁ o₂ = some oj)
    {w : Nat} (vx vy : BitVec w)
    (hor : CmpOp.evalBits o₁ vx vy = true ∨ CmpOp.evalBits o₂ vx vy = true) :
    CmpOp.evalBits oj vx vy = true := by
  obtain ⟨h1, h2⟩ := joinCmpOp_cmpImplies h
  exact hor.elim (cmpImplies_bits_sound o₁ oj true h1 vx vy)
    (cmpImplies_bits_sound o₂ oj true h2 vx vy)

/-- Disjunctive soundness of `joinConstCmpFacts` across distinct constant-RHS arms (e.g.
`x == -1 ∨ x == 1 ↦ x ≠ 0`, `x == -1 ∨ x == 0 ↦ x ≤s 0`). -/
theorem joinConstCmpFacts_sound {ρ : PEnv} {b w : Nat} {x : SymBits w}
    {o₁ o₂ : CmpOp} {c₁ c₂ : BitVec w} {f : BoolFact}
    (hf : f ∈ joinConstCmpFacts x o₁ c₁ o₂ c₂)
    (hor : BoolFact.Holds ρ b (.cmpBits o₁ w x (.fkey (.imm c₁))) ∨
      BoolFact.Holds ρ b (.cmpBits o₂ w x (.fkey (.imm c₂)))) :
    BoolFact.Holds ρ b f := by
  dsimp only [joinConstCmpFacts] at hf
  rcases List.mem_filterMap.1 hf with ⟨⟨oc, cc⟩, _, hok⟩
  split at hok
  · next himp =>
    cases hok
    simp only [Bool.and_eq_true, beq_iff_eq] at himp
    rcases hor with ⟨hxs, _, vx, vc, hxe, hce, hrel⟩ | ⟨hxs, _, vx, vc, hxe, hce, hrel⟩
    · have hvc : vc = c₁ := by simp [SymBits.eval, FKey.eval] at hce; exact hce.symm
      subst vc
      exact ⟨hxs, trivial, vx, cc, hxe, rfl, cmpConstImplies_sound o₁ c₁ oc cc true himp.1 hrel⟩
    · have hvc : vc = c₂ := by simp [SymBits.eval, FKey.eval] at hce; exact hce.symm
      subst vc
      exact ⟨hxs, trivial, vx, cc, hxe, rfl, cmpConstImplies_sound o₂ c₂ oc cc true himp.2 hrel⟩
  · cases hok

/-- Disjunctive soundness of `joinCmpFacts` on any pair of `BoolFact`s. -/
theorem joinCmpFacts_sound {ρ : PEnv} {b : Nat} {f₁ f₂ f : BoolFact}
    (hf : f ∈ joinCmpFacts f₁ f₂)
    (hor : BoolFact.Holds ρ b f₁ ∨ BoolFact.Holds ρ b f₂) :
    BoolFact.Holds ρ b f := by
  cases f₁ with
  | varEq _ _ | cmpBool _ _ _ => cases hf
  | cmpBits o₁ w₁ l₁ r₁ =>
    cases f₂ with
    | varEq _ _ | cmpBool _ _ _ => cases hf
    | cmpBits o₂ w₂ l₂ r₂ =>
      dsimp only [joinCmpFacts] at hf
      split at hf
      · next hw =>
        subst hw
        dsimp only at hf
        by_cases hsame : (symBitsBeq l₁ l₂ && symBitsBeq r₁ r₂) = true
        · simp only [hsame, ↓reduceIte] at hf
          simp only [Bool.and_eq_true] at hsame
          rw [symBitsBeq_eq hsame.1, symBitsBeq_eq hsame.2] at hor
          cases hj : joinCmpOp o₁ o₂ with
          | none => rw [hj] at hf; cases hf
          | some oj =>
            rw [hj] at hf
            simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hf
            subst hf
            rcases hor with ⟨hls, hrs, vl, vr, hle, hre, hr1⟩ | ⟨hls, hrs, vl, vr, hle, hre, hr2⟩
            · exact ⟨hls, hrs, vl, vr, hle, hre, joinCmpOp_sound hj vl vr (Or.inl hr1)⟩
            · exact ⟨hls, hrs, vl, vr, hle, hre, joinCmpOp_sound hj vl vr (Or.inr hr2)⟩
        · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hf
          by_cases hswap : (symBitsBeq l₁ r₂ && symBitsBeq r₁ l₂) = true
          · simp only [hswap, ↓reduceIte] at hf
            simp only [Bool.and_eq_true] at hswap
            have hl : l₁ = r₂ := symBitsBeq_eq hswap.1
            have hr : r₁ = l₂ := symBitsBeq_eq hswap.2
            cases hj : joinCmpOp o₁ o₂.swap with
            | none => rw [hj] at hf; cases hf
            | some oj =>
              rw [hj] at hf
              simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hf
              subst hf
              rcases hor with ⟨hls, hrs, vl, vr, hle, hre, hr1⟩ |
                ⟨hr2s, hl2s, vr2, vl2, hr2e, hl2e, hr2⟩
              · exact ⟨hls, hrs, vl, vr, hle, hre, joinCmpOp_sound hj vl vr (Or.inl hr1)⟩
              · subst hl hr
                rw [← CmpOp.swap_evalBits] at hr2
                exact ⟨hl2s, hr2s, vl2, vr2, hl2e, hr2e, joinCmpOp_sound hj vl2 vr2 (Or.inr hr2)⟩
          · simp only [hswap, Bool.false_eq_true, ↓reduceIte] at hf
            by_cases hlmatch : symBitsBeq l₁ l₂ = true
            · simp only [hlmatch, ↓reduceIte] at hf
              rw [symBitsBeq_eq hlmatch] at hor
              cases r₁ with
              | ext _ _ _ _ _ => cases hf
              | fkey k₁ =>
                cases k₁ with
                | var _ => cases hf
                | imm c₁ =>
                  cases r₂ with
                  | ext _ _ _ _ _ => cases hf
                  | fkey k₂ =>
                    cases k₂ with
                    | var _ => cases hf
                    | imm c₂ => exact joinConstCmpFacts_sound hf hor
            · simp only [hlmatch, Bool.false_eq_true, ↓reduceIte] at hf; cases hf
      · cases hf

/-- Soundness of `factImplied` against `FactsOk`. -/
theorem factImplied_sound {ρ : PEnv} {b : Nat} {F : List BoolFact} (hF : FactsOk ρ b F)
    {f : BoolFact} (h : factImplied F f = true) : BoolFact.Holds ρ b f := by
  cases f with
  | varEq i c =>
    dsimp only [factImplied] at h
    exact lookupVarFact_sound hF (beq_iff_eq.mp h)
  | cmpBits o w l r =>
    dsimp only [factImplied] at h
    exact cmpBitsImplied_sound hF h
  | cmpBool o l r =>
    dsimp only [factImplied] at h
    exact cmpBoolImplied_sound hF h

private theorem dedupFactsAux_mem {acc fs : List BoolFact} {f : BoolFact}
    (h : f ∈ dedupFactsAux acc fs) : f ∈ acc ∨ f ∈ fs := by
  induction fs generalizing acc with
  | nil =>
    dsimp only [dedupFactsAux] at h
    exact Or.inl (List.mem_reverse.1 h)
  | cons g gs ih =>
    dsimp only [dedupFactsAux] at h
    split at h
    · exact (ih h).elim Or.inl (fun hm => Or.inr (List.mem_cons_of_mem _ hm))
    · rcases ih h with hacc | hgs
      · rcases List.mem_cons.1 hacc with rfl | hacc'
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hacc'
      · exact Or.inr (List.mem_cons_of_mem _ hgs)

/-- Disjunctive meet soundness of `intersectFacts`: every fact retained by `intersectFacts A B`
holds under any valuation satisfying either `FactsOk ρ b A` or `FactsOk ρ b B`. -/
theorem intersectFacts_sound {ρ : PEnv} {b : Nat} {A B : List BoolFact}
    (hor : FactsOk ρ b A ∨ FactsOk ρ b B) :
    FactsOk ρ b (intersectFacts A B) := by
  intro f hf
  dsimp only [intersectFacts, dedupFacts] at hf
  have hmem := List.mem_of_mem_take hf
  have hraw : f ∈ A.filter (factImplied B) ++ B.filter (factImplied A) ++
      A.flatMap (fun fa => B.flatMap fun fb => joinCmpFacts fa fb) := by
    rcases dedupFactsAux_mem hmem with hnil | h
    · nomatch hnil
    · exact h
  rcases List.mem_append.1 hraw with hab | hjoin
  · rcases List.mem_append.1 hab with ha | hb
    · obtain ⟨hfa, himpB⟩ := List.mem_filter.1 ha
      exact hor.elim (fun hA => hA f hfa) (fun hB => factImplied_sound hB himpB)
    · obtain ⟨hfb, himpA⟩ := List.mem_filter.1 hb
      exact hor.elim (fun hA => factImplied_sound hA himpA) (fun hB => hB f hfb)
  · rcases List.mem_flatMap.1 hjoin with ⟨fa, hfa, hfb'⟩
    rcases List.mem_flatMap.1 hfb' with ⟨fb, hfb, hfj⟩
    exact joinCmpFacts_sound hfj (hor.elim (fun hA => Or.inl (hA fa hfa))
      (fun hB => Or.inr (hB fb hfb)))

end CondThreadOptImpl

end LeanQbe.T
