/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0SupportRecoveryCore
import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanGrind
import Init.Grind
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0SupportRecovery`: Certified Support Identification & Primal Recovery (`<= std3`)

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`, over `ℚ^p` and EVERY `[ArchimedeanField R]`)
formal theory proving **Unique-Support Identification**, **Top-`r` Support Containment**, and
**Sharp `2 * tol` Within-Support Primal Parameter & Residual Distance (`‖β̂ - β*‖₂`)** bounds
directly from certified Top-`M` Rashomon optimality pools — for BOTH standard quadratic `ℓ₀`
(`UnifiedProb.l0ObjR`, re-exported via `L0SupportRecoveryCore`) AND generalized
piecewise-quadratic `ℓ₀` (`pwqL0ObjR`, proved below):

1. **Piecewise-Quadratic Fenchel Biconjugacy & Global Convexity (`pwqPointLossR`)**:
   - `pwqPointLossR_biconj_attained` and `pwqPointLossR_convex` covering all valid asymmetric and
     rail-clipped channels (L2, Expectile, Tobit, and one- or two-sided Huber).
2. **Sharp Unclipped Quadratic Strong Convexity (`PwqQuadModulusAtR`)**:
   - `pwqPointLossR_strongly_convex_pos` (`wp` on nonnegative unclipped region),
   - `pwqPointLossR_strongly_convex_neg` (`wn` on nonpositive unclipped region),
   - `pwqPointLossR_strongly_convex_unclipped` (`min wp wn` on two-sided unclipped intervals and
     unrestricted asymmetric quadratics, even across sign changes),
   - `pwqPointLossR_strongly_convex_modulus` unifying all four curvature regimes.
3. **Local Lipschitz Continuity & Universal `ℚ^p → R^p` Top-`M` Pool Lifts**:
   - `pwqPointLossR_lip`, `pwq_topm_rashomon_cert_R`, and `pwq_topm_min_effect_rashomon_cert_R`.
4. **Sharp `2 * tol` Within-Support PWQ Growth, Distance, & Global Recovery Master Theorems**:
   - `pwq_l0_same_supp_convex_growth_R`, `pwq_l0_same_supp_energy_le_R`,
     `pwq_l0_same_supp_ridge_dist_le_R` (unconditional for ALL Tobit/Huber/Expectile channels),
     `pwq_l0_same_supp_weighted_rsc_dist_le_R` (weighted unclipped-channel RSC, even at `ρ = 0`).
   - Combined global unique-support + primal-distance master theorems over `R` and `ℚ`.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec

open ArchimedeanField
open scoped ArchimedeanGrind

/-! ## 0. Private Ordered-Field Helpers -/

section PwqKit

variable {R : Type u} [ArchimedeanField R]

private local instance : Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
private local instance : Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩
private local instance : Std.Associative (α := R) (· * ·) := ⟨mul_assoc⟩
private local instance : Std.Commutative (α := R) (· * ·) := ⟨mul_comm⟩

private theorem pr_half_two : ofRat (R := R) (1 / 2) * ofRat 2 = ofRat 1 := by
  rw [← ofRat_mul]; exact congrArg ofRat (by grind)

private theorem pr_not_le {a b : R} (h : a < b) : ¬(b ≤ a) := (lt_iff_le_not_le.mp h).2

private theorem pr_lt_of_not_le {a b : R} (h : ¬(b ≤ a)) : a < b :=
  lt_iff_le_not_le.mpr ⟨(le_total a b).resolve_right h, h⟩

private theorem pr_ne_of_gt {a b : R} (h : b < a) : a ≠ b :=
  fun heq => pr_not_le h (heq ▸ le_refl b)

private theorem pr_lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  pr_lt_of_not_le fun h => pr_not_le h2 (le_trans h h1)

private theorem pr_lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  pr_lt_of_not_le fun h => pr_not_le h1 (le_trans h2 h)

private theorem pr_lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  pr_lt_of_lt_of_le h1 (le_of_lt h2)

private theorem pr_lt_of_le_of_ne {a b : R} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  lt_iff_le_not_le.mpr ⟨hle, fun hba => hne (le_antisymm hle hba)⟩

private theorem pr_add_le {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

private theorem pr_add_pos_of_nn_pos {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h1 : a ≤ a + b := by grind
  exact pr_lt_of_le_of_lt ha (pr_lt_of_le_of_ne h1 (fun heq => pr_ne_of_gt hb (by grind)))

private theorem pr_sub_le {a b c d : R} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  grind

private theorem pr_sub_nn {a b : R} (h : b ≤ a) : 0 ≤ a - b := by grind

private theorem pr_sub_le_swap {a b c : R} (h : a - b ≤ c) : a - c ≤ b := by grind

private theorem pr_le_convex_comb {a b t l : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1)
    (ha : l ≤ a) (hb : l ≤ b) : l ≤ (ofRat 1 - t) * a + t * b := by
  have h1 := mul_le_mul_of_nonneg_left ha (pr_sub_nn ht1)
  have h2 := mul_le_mul_of_nonneg_left hb ht0
  have hs := pr_add_le h1 h2
  have hself : (ofRat 1 - t) * l + t * l = l := by grind
  rwa [hself] at hs

private theorem pr_convex_comb_le {a b t u : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1)
    (ha : a ≤ u) (hb : b ≤ u) : (ofRat 1 - t) * a + t * b ≤ u := by
  have h1 := mul_le_mul_of_nonneg_left ha (pr_sub_nn ht1)
  have h2 := mul_le_mul_of_nonneg_left hb ht0
  have hs := pr_add_le h1 h2
  have hself : (ofRat 1 - t) * u + t * u = u := by grind
  rwa [hself] at hs

private theorem pr_div_bound_of_mul_le {a : Rat} {x : R} {b : Rat} (ha : 0 < a)
    (h : ofRat (R := R) a * x ≤ ofRat b) : x ≤ ofRat (R := R) (b / a) := by
  rw [ofRat_div b a (Rat.ne_of_gt ha), le_div_iff (ofRat_pos ha), mul_comm]; exact h

private theorem pr_suppEqR_symm {p : Nat} {β₁ β₂ : Fin p → R} (h : suppEqR β₁ β₂) :
    suppEqR β₂ β₁ := fun j => (h j).symm

private theorem pr_rat_min_le_left (a b : Rat) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a; split
  · exact Rat.le_refl
  · exact Rat.le_of_lt (Rat.not_le.mp ‹_›)

private theorem pr_rat_min_le_right (a b : Rat) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b; split
  · assumption
  · exact Rat.le_refl

private theorem pwq_two_mul_ne_zero {w : Rat} (hw : w ≠ 0) : (2 * w : Rat) ≠ 0 := fun h => hw (by
  have h1 := congrArg (· / 2) h
  rw [Rat.mul_comm, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide),
    Rat.mul_one, Rat.div_def, Rat.zero_mul] at h1
  exact h1)

private theorem pwq_quad_conj_eval {w : Rat} (hw : w ≠ 0) (r : R) :
    ofRat w * r * r - sqR (ofRat w * r) / ofRat (2 * w) =
      ofRat (1 / 2) * ofRat w * sqR r := by
  have h2wne : ofRat (R := R) (2 * w) ≠ 0 := fun h =>
    pwq_two_mul_ne_zero hw (ofRat_eq_zero_iff.mp h)
  apply mul_right_cancel h2wne
  rw [show (ofRat w * r * r - sqR (ofRat w * r) / ofRat (2 * w)) * ofRat (2 * w) =
      ofRat w * r * r * ofRat (2 * w) - (sqR (ofRat w * r) / ofRat (2 * w)) * ofRat (2 * w) by
        grind,
    div_mul_cancel h2wne, ofRat_mul]
  have h1 : ofRat (R := R) (1 / 2) * ofRat w * sqR r * (ofRat 2 * ofRat w) =
      sqR (ofRat w * r) := by
    unfold sqR
    calc ofRat (R := R) (1 / 2) * ofRat w * (r * r) * (ofRat 2 * ofRat w)
        = (ofRat (1 / 2) * ofRat 2) * (ofRat w * r * (ofRat w * r)) := by ac_rfl
      _ = ofRat 1 * (ofRat w * r * (ofRat w * r)) := by rw [pr_half_two]
      _ = ofRat w * r * (ofRat w * r) := one_mul _
  rw [h1]; unfold sqR; grind

private theorem pwq_dual_zero_feas {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) : pwqDualFeasR (R := R) dLo dHi 0 := by
  constructor
  · cases hd : dLo with
    | none => trivial
    | some dl =>
      have hdl := hv.2.2.1; rw [hd] at hdl
      change ofRat (R := R) dl ≤ 0; rw [← ofRat_zero (R := R)]; exact ofRat_le hdl
  · cases hd : dHi with
    | none => trivial
    | some dh =>
      have hdh := hv.2.2.2.1; rw [hd] at hdh
      change (0 : R) ≤ ofRat dh; exact ofRat_nonneg hdh

private theorem pwq_pointConjR_zero (wp wn : Rat) :
    pwqPointConjR (R := R) wp wn 0 = 0 := by
  classical unfold pwqPointConjR
  have hlt : ¬((0 : R) < 0) := fun h => pr_not_le h (le_refl 0)
  simp [hlt]

end PwqKit

/-! ## 1. PWQ Unclipped Regions, Biconjugacy, Convexity, & Strong Convexity -/

/-- Nonnegative unclipped quadratic region on a PWQ channel: `0 ≤ r` and `wp * r ≤ dHi`. -/
@[expose] public def PwqUnclippedPosR {R : Type u} [ArchimedeanField R]
    (wp : Rat) (dHi : Option Rat) (r : R) : Prop :=
  0 ≤ r ∧ hiSatR dHi (ofRat wp * r)

/-- Nonpositive unclipped quadratic region on a PWQ channel: `r ≤ 0` and `dLo ≤ wn * r`. -/
@[expose] public def PwqUnclippedNegR {R : Type u} [ArchimedeanField R]
    (wn : Rat) (dLo : Option Rat) (r : R) : Prop :=
  r ≤ 0 ∧ loSatR dLo (ofRat wn * r)

/-- Two-sided unclipped quadratic interval on a PWQ channel: whenever `0 ≤ r`, `wp * r ≤ dHi`,
and whenever `r ≤ 0`, `dLo ≤ wn * r`. Holds unconditionally for `dLo = none, dHi = none`! -/
@[expose] public def PwqUnclipped2R {R : Type u} [ArchimedeanField R]
    (wp wn : Rat) (dLo dHi : Option Rat) (r : R) : Prop :=
  (0 ≤ r → hiSatR dHi (ofRat wp * r)) ∧ (r ≤ 0 → loSatR dLo (ofRat wn * r))

/-- Valid per-channel quadratic strong-convexity modulus `w ≥ 0` between residuals `r₁, r₂ : R`:
holds automatically for `w = 0` (always convex), `w ≤ wp` on `PwqUnclippedPosR`, `w ≤ wn` on
`PwqUnclippedNegR`, or `w ≤ min wp wn` on `PwqUnclipped2R` (including unrestricted channels). -/
@[expose] public def PwqQuadModulusAtR {R : Type u} [ArchimedeanField R]
    (wp wn : Rat) (dLo dHi : Option Rat) (r₁ r₂ : R) (w : Rat) : Prop :=
  0 ≤ w ∧
  (w = 0 ∨
   (w ≤ wp ∧ PwqUnclippedPosR wp dHi r₁ ∧ PwqUnclippedPosR wp dHi r₂) ∨
   (w ≤ wn ∧ PwqUnclippedNegR wn dLo r₁ ∧ PwqUnclippedNegR wn dLo r₂) ∨
   (w ≤ min wp wn ∧ PwqUnclipped2R wp wn dLo dHi r₁ ∧ PwqUnclipped2R wp wn dLo dHi r₂))

/-- Weighted unclipped-channel Restricted Strong Convexity (`ρ = 0` capable):
`0 < μQuad` and `ofRat μQuad * ‖v‖₂² ≤ ∑_i w_i * (X v)_i²` for all `|S| ≤ K`. -/
@[expose] public def PwqWeightedRscR {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (w : Fin P.n → Rat) (K : Nat) (μQuad : Rat) : Prop :=
  0 < μQuad ∧ ∀ (S : Fin P.p → Bool), finCount S ≤ K →
    ∀ v : Fin P.p → R, SupportedOnR S v →
      ofRat (R := R) μQuad * normSqR v ≤
        finSumR (fun i : Fin P.n => ofRat (w i) * sqR (P.matVecR v i))

section PwqPointwiseTheory

variable {R : Type u} [ArchimedeanField R]

private local instance : Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
private local instance : Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩
private local instance : Std.Associative (α := R) (· * ·) := ⟨mul_assoc⟩
private local instance : Std.Commutative (α := R) (· * ·) := ⟨mul_comm⟩

public section

/-- **Exact Pointwise Fenchel Biconjugacy Attainment (`[ArchimedeanField R]`, `<= std3`):**
For EVERY valid PWQ channel and EVERY `r : R`, there exists a dual-feasible `θ : R` attaining
`θ * r - pwqPointConjR wp wn θ = pwqPointLossR wp wn dLo dHi r`. -/
public theorem pwqPointLossR_biconj_attained {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r : R) :
    ∃ θ : R, pwqDualFeasR dLo dHi θ ∧
      θ * r - pwqPointConjR wp wn θ = pwqPointLossR wp wn dLo dHi r := by
  classical
  have hfeas0 := pwq_dual_zero_feas (R := R) hv
  by_cases hr : 0 ≤ r
  · by_cases hwp0 : wp = 0
    · refine ⟨0, hfeas0, ?_⟩
      rw [zero_mul, pwq_pointConjR_zero]; unfold pwqPointLossR pwqHalfLossR
      simp [hr, hwp0]; grind
    · by_cases hr0 : r = 0
      · subst hr0; refine ⟨0, hfeas0, ?_⟩
        rw [mul_zero, pwq_pointConjR_zero, pwqPointLossR_zero hv]; grind
      · have hrPos : 0 < r := pr_lt_of_le_of_ne hr (Ne.symm hr0)
        have hwpPos : (0 : Rat) < wp := Rat.not_le.mp fun h => hwp0 (Rat.le_antisymm h hv.1)
        have hθq_pos : 0 < ofRat (R := R) wp * r := mul_pos (ofRat_pos hwpPos) hrPos
        have hlo_pos : ∀ x : R, 0 ≤ x → loSatR dLo x := fun x hx => by
          cases hd : dLo with
          | none => trivial
          | some dl =>
            have hdl := hv.2.2.1; rw [hd] at hdl
            exact le_trans (by rw [← ofRat_zero (R := R)]; exact ofRat_le hdl) hx
        cases hdHi : dHi with
        | none =>
          refine ⟨ofRat wp * r, ⟨hlo_pos _ (le_of_lt hθq_pos), trivial⟩, ?_⟩
          unfold pwqPointConjR pwqPointLossR pwqHalfLossR
          simp only [hθq_pos, hwp0, hr, ↓reduceIte]
          exact pwq_quad_conj_eval hwp0 r
        | some dh =>
          have hdh0 : 0 ≤ dh := by have := hv.2.2.2.1; rwa [hdHi] at this
          by_cases hle : ofRat (R := R) wp * r ≤ ofRat dh
          · refine ⟨ofRat wp * r, ⟨hlo_pos _ (le_of_lt hθq_pos), hle⟩, ?_⟩
            unfold pwqPointConjR pwqPointLossR pwqHalfLossR
            simp only [hθq_pos, hwp0, hr, hle, ↓reduceIte]
            exact pwq_quad_conj_eval hwp0 r
          · refine ⟨ofRat dh, ⟨hlo_pos _ (ofRat_nonneg hdh0), le_refl _⟩, ?_⟩
            unfold pwqPointLossR pwqHalfLossR; simp only [hr, hwp0, hle, ↓reduceIte]
            by_cases hdhz : dh = 0
            · subst hdhz; rw [ofRat_zero, pwq_pointConjR_zero]
              have hq0 : ratSq (0 : Rat) / (2 * wp) = 0 := by
                unfold ratSq; rw [Rat.mul_zero, Rat.div_def, Rat.zero_mul]
              rw [hq0, ofRat_zero]
            · have hdhPos : (0 : R) < ofRat dh :=
                ofRat_pos (Rat.not_le.mp fun h => hdhz (Rat.le_antisymm h hdh0))
              unfold pwqPointConjR; simp only [hdhPos, hwp0, ↓reduceIte]
              rw [ofRat_div _ _ (pwq_two_mul_ne_zero hwp0), ofRat_sq]
  · have hrNeg : r < 0 := pr_lt_of_not_le hr
    by_cases hwn0 : wn = 0
    · refine ⟨0, hfeas0, ?_⟩
      rw [zero_mul, pwq_pointConjR_zero]; unfold pwqPointLossR pwqHalfLossR
      simp [hr, hwn0]; grind
    · have hwnPos : (0 : Rat) < wn := Rat.not_le.mp fun h => hwn0 (Rat.le_antisymm h hv.2.1)
      have hθq_neg : ofRat (R := R) wn * r < 0 := by
        have h := mul_pos (ofRat_pos (R := R) hwnPos) (show 0 < -r by grind)
        rw [mul_neg] at h; grind
      have hhi_neg : ∀ x : R, x ≤ 0 → hiSatR dHi x := fun x hx => by
        cases hd : dHi with
        | none => trivial
        | some dh =>
          have hdh := hv.2.2.2.1; rw [hd] at hdh
          exact le_trans hx (ofRat_nonneg hdh)
      have hnotPos : ¬(0 < ofRat (R := R) wn * r) := fun hp =>
        pr_not_le (pr_lt_trans hp hθq_neg) (le_refl 0)
      have hsq_neg : sqR (-r) = sqR r := by unfold sqR; grind
      cases hdLo : dLo with
      | none =>
        refine ⟨ofRat wn * r, ⟨trivial, hhi_neg _ (le_of_lt hθq_neg)⟩, ?_⟩
        unfold pwqPointConjR pwqPointLossR pwqHalfLossR
        simp only [hnotPos, hθq_neg, hwn0, hr, Option.map_none, ↓reduceIte, hsq_neg]
        exact pwq_quad_conj_eval hwn0 r
      | some dl =>
        have hdl0 : dl ≤ 0 := by have := hv.2.2.1; rwa [hdLo] at this
        have hmap : Option.map (- ·) (some dl) = some (-dl) := rfl
        by_cases hle : ofRat (R := R) wn * (-r) ≤ ofRat (-dl)
        · have hlo_sat : ofRat (R := R) dl ≤ ofRat wn * r := by
            rw [ofRat_neg] at hle; grind
          refine ⟨ofRat wn * r, ⟨hlo_sat, hhi_neg _ (le_of_lt hθq_neg)⟩, ?_⟩
          unfold pwqPointConjR pwqPointLossR pwqHalfLossR
          simp only [hnotPos, hθq_neg, hwn0, hr, hmap, hle, ↓reduceIte, hsq_neg]
          exact pwq_quad_conj_eval hwn0 r
        · refine ⟨ofRat dl, ⟨le_refl _, hhi_neg _ (by
              rw [← ofRat_zero (R := R)]; exact ofRat_le hdl0)⟩, ?_⟩
          unfold pwqPointLossR pwqHalfLossR; simp only [hr, hwn0, hmap, hle, ↓reduceIte]
          by_cases hdlz : dl = 0
          · subst hdlz
            have hq0 : ratSq (-(0 : Rat)) / (2 * wn) = 0 := by
              rw [Rat.neg_zero]; unfold ratSq; rw [Rat.mul_zero, Rat.div_def, Rat.zero_mul]
            rw [hq0, Rat.neg_zero, ofRat_zero, pwq_pointConjR_zero]; grind
          · have hdlNeg : ofRat (R := R) dl < 0 := by
              rw [← ofRat_zero (R := R)]
              exact ofRat_lt (Rat.not_le.mp fun h => hdlz (Rat.le_antisymm hdl0 h))
            have hnotPos_dl : ¬((0 : R) < ofRat dl) := fun hp =>
              pr_not_le (pr_lt_trans hp hdlNeg) (le_refl 0)
            unfold pwqPointConjR; simp only [hnotPos_dl, hdlNeg, hwn0, ↓reduceIte]
            have hsq_dl : ratSq (-dl) = ratSq dl := by
              unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
            rw [hsq_dl, ofRat_div _ _ (pwq_two_mul_ne_zero hwn0), ofRat_sq, ofRat_neg]
            grind

/-- **Global Convexity of `pwqPointLossR` (`[ArchimedeanField R]`, `<= std3`):**
Holds unconditionally for EVERY valid PWQ channel (L2, Expectile, Tobit, one- or two-sided
Huber), EVERY `r₁, r₂ : R`, and EVERY `t ∈ [0, 1]`. -/
public theorem pwqPointLossR_convex {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1) (r₁ r₂ : R) :
    pwqPointLossR wp wn dLo dHi ((ofRat 1 - t) * r₁ + t * r₂) ≤
      (ofRat 1 - t) * pwqPointLossR wp wn dLo dHi r₁ +
      t * pwqPointLossR wp wn dLo dHi r₂ := by
  let rt := (ofRat 1 - t) * r₁ + t * r₂
  rcases pwqPointLossR_biconj_attained hv rt with ⟨θ, hfeas, hatt⟩
  have h1 := mul_le_mul_of_nonneg_left (pwq_fenchel_young_R hv r₁ θ hfeas) (pr_sub_nn ht1)
  have h2 := mul_le_mul_of_nonneg_left (pwq_fenchel_young_R hv r₂ θ hfeas) ht0
  have hs := pr_add_le h1 h2
  have hcomb : (ofRat 1 - t) * (θ * r₁ - pwqPointConjR wp wn θ) +
      t * (θ * r₂ - pwqPointConjR wp wn θ) = θ * rt - pwqPointConjR wp wn θ := by
    dsimp only [rt]; grind
  rw [← hatt, ← hcomb]; exact hs

end

private theorem pwqPointLossR_eq_quad_of_unclipped_pos {wp wn : Rat} {dLo dHi : Option Rat}
    {r : R} (hpos : PwqUnclippedPosR wp dHi r) :
    pwqPointLossR wp wn dLo dHi r = ofRat (1 / 2) * ofRat wp * sqR r := by
  classical unfold pwqPointLossR pwqHalfLossR
  simp only [hpos.1, ↓reduceIte]
  by_cases hwp0 : wp = 0
  · simp [hwp0, ofRat_zero]; grind
  · simp only [hwp0, ↓reduceIte]
    cases hd : dHi with
    | none => rfl
    | some dh =>
      have hle : ofRat (R := R) wp * r ≤ ofRat dh := by have h := hpos.2; rwa [hd] at h
      simp [hle]

private theorem pwqPointLossR_eq_quad_of_unclipped_neg {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {r : R} (hneg : PwqUnclippedNegR wn dLo r) :
    pwqPointLossR wp wn dLo dHi r = ofRat (1 / 2) * ofRat wn * sqR r := by
  classical
  by_cases hr0 : r = 0
  · subst hr0; rw [pwqPointLossR_zero hv]; unfold sqR; grind
  · have hlt : r < 0 := pr_lt_of_le_of_ne hneg.1 hr0
    have hnot : ¬(0 ≤ r) := pr_not_le hlt
    unfold pwqPointLossR pwqHalfLossR; simp only [hnot, ↓reduceIte]
    by_cases hwn0 : wn = 0
    · simp [hwn0, ofRat_zero]; grind
    · simp only [hwn0, ↓reduceIte]
      have hsq : sqR (-r) = sqR r := by unfold sqR; grind
      cases hd : dLo with
      | none => simp [hsq]
      | some dl =>
        have hlo : ofRat (R := R) dl ≤ ofRat wn * r := by have h := hneg.2; rwa [hd] at h
        have hle : ofRat (R := R) wn * (-r) ≤ ofRat (-dl) := by rw [ofRat_neg]; grind
        simp [hle, hsq]

public section

/-- **Exact `wp`-Strong Convexity on `PwqUnclippedPosR` (`[ArchimedeanField R]`, `<= std3`):** -/
public theorem pwqPointLossR_strongly_convex_pos {wp wn : Rat} {dLo dHi : Option Rat}
    {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1) {r₁ r₂ : R}
    (h1 : PwqUnclippedPosR wp dHi r₁) (h2 : PwqUnclippedPosR wp dHi r₂) :
    pwqPointLossR wp wn dLo dHi ((ofRat 1 - t) * r₁ + t * r₂) =
      (ofRat 1 - t) * pwqPointLossR wp wn dLo dHi r₁ +
      t * pwqPointLossR wp wn dLo dHi r₂ -
      ofRat (1 / 2) * ofRat wp * t * (ofRat 1 - t) * sqR (r₂ - r₁) := by
  have hrt : PwqUnclippedPosR wp dHi ((ofRat 1 - t) * r₁ + t * r₂) := by
    refine ⟨pr_le_convex_comb ht0 ht1 h1.1 h2.1, ?_⟩
    cases hd : dHi with
    | none => trivial
    | some dh =>
      have h1d : ofRat (R := R) wp * r₁ ≤ ofRat dh := by have h := h1.2; rwa [hd] at h
      have h2d : ofRat (R := R) wp * r₂ ≤ ofRat dh := by have h := h2.2; rwa [hd] at h
      change ofRat (R := R) wp * ((ofRat 1 - t) * r₁ + t * r₂) ≤ ofRat dh
      rw [show ofRat (R := R) wp * ((ofRat 1 - t) * r₁ + t * r₂) =
        (ofRat 1 - t) * (ofRat wp * r₁) + t * (ofRat wp * r₂) by grind]
      exact pr_convex_comb_le ht0 ht1 h1d h2d
  rw [pwqPointLossR_eq_quad_of_unclipped_pos hrt, pwqPointLossR_eq_quad_of_unclipped_pos h1,
    pwqPointLossR_eq_quad_of_unclipped_pos h2, sqR_convex_comb t r₁ r₂]
  grind

/-- **Exact `wn`-Strong Convexity on `PwqUnclippedNegR` (`[ArchimedeanField R]`, `<= std3`):** -/
public theorem pwqPointLossR_strongly_convex_neg {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1) {r₁ r₂ : R}
    (h1 : PwqUnclippedNegR wn dLo r₁) (h2 : PwqUnclippedNegR wn dLo r₂) :
    pwqPointLossR wp wn dLo dHi ((ofRat 1 - t) * r₁ + t * r₂) =
      (ofRat 1 - t) * pwqPointLossR wp wn dLo dHi r₁ +
      t * pwqPointLossR wp wn dLo dHi r₂ -
      ofRat (1 / 2) * ofRat wn * t * (ofRat 1 - t) * sqR (r₂ - r₁) := by
  have hrt : PwqUnclippedNegR wn dLo ((ofRat 1 - t) * r₁ + t * r₂) := by
    refine ⟨pr_convex_comb_le ht0 ht1 h1.1 h2.1, ?_⟩
    cases hd : dLo with
    | none => trivial
    | some dl =>
      have h1d : ofRat (R := R) dl ≤ ofRat wn * r₁ := by have h := h1.2; rwa [hd] at h
      have h2d : ofRat (R := R) dl ≤ ofRat wn * r₂ := by have h := h2.2; rwa [hd] at h
      change ofRat (R := R) dl ≤ ofRat wn * ((ofRat 1 - t) * r₁ + t * r₂)
      rw [show ofRat (R := R) wn * ((ofRat 1 - t) * r₁ + t * r₂) =
        (ofRat 1 - t) * (ofRat wn * r₁) + t * (ofRat wn * r₂) by grind]
      exact pr_le_convex_comb ht0 ht1 h1d h2d
  rw [pwqPointLossR_eq_quad_of_unclipped_neg hv hrt,
    pwqPointLossR_eq_quad_of_unclipped_neg hv h1,
    pwqPointLossR_eq_quad_of_unclipped_neg hv h2, sqR_convex_comb t r₁ r₂]
  grind

/-- **Two-Sided Unclipped Asymmetric Quadratic `min wp wn`-Strong Convexity (`<= std3`):**
Works even when `r₁` and `r₂` have OPPOSITE signs! Covers unrestricted asymmetric quadratics
(`dLo = none, dHi = none`, e.g., Expectile and `ℓ₂`) unconditionally for ALL `r₁, r₂ : R`. -/
public theorem pwqPointLossR_strongly_convex_unclipped {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1) {r₁ r₂ : R}
    (h1 : PwqUnclipped2R wp wn dLo dHi r₁) (h2 : PwqUnclipped2R wp wn dLo dHi r₂) :
    pwqPointLossR wp wn dLo dHi ((ofRat 1 - t) * r₁ + t * r₂) ≤
      (ofRat 1 - t) * pwqPointLossR wp wn dLo dHi r₁ +
      t * pwqPointLossR wp wn dLo dHi r₂ -
      ofRat (1 / 2) * ofRat (min wp wn) * t * (ofRat 1 - t) * sqR (r₂ - r₁) := by
  let wm := min wp wn
  let wp' := wp - wm
  let wn' := wn - wm
  let dLo' : Option Rat := if wn' = 0 then some 0 else none
  let dHi' : Option Rat := if wp' = 0 then some 0 else none
  have hwp'_nn : 0 ≤ wp' := by have h := pr_rat_min_le_left wp wn; grind
  have hwn'_nn : 0 ≤ wn' := by have h := pr_rat_min_le_right wp wn; grind
  have hv' : PwqChannelValid wp' wn' dLo' dHi' :=
    ⟨hwp'_nn, hwn'_nn,
     by dsimp only [dLo']; by_cases h : wn' = 0 <;> simp [h],
     by dsimp only [dHi']; by_cases h : wp' = 0 <;> simp [h],
     fun h => by dsimp only [dHi']; simp [h],
     fun h => by dsimp only [dLo']; simp [h]⟩
  have hdecomp : ∀ r : R, PwqUnclipped2R wp wn dLo dHi r →
      pwqPointLossR wp wn dLo dHi r =
        ofRat (1 / 2) * ofRat wm * sqR r + pwqPointLossR wp' wn' dLo' dHi' r := fun r hu => by
    classical
    by_cases hr : 0 ≤ r
    · rw [pwqPointLossR_eq_quad_of_unclipped_pos ⟨hr, hu.1 hr⟩]
      have hg : pwqPointLossR wp' wn' dLo' dHi' r = ofRat (1 / 2) * ofRat wp' * sqR r := by
        unfold pwqPointLossR pwqHalfLossR; simp only [hr, ↓reduceIte]
        by_cases hz : wp' = 0
        · simp [hz, ofRat_zero]; grind
        · simp [hz, dHi']
      rw [hg]; dsimp only [wp']; rw [ofRat_sub]; grind
    · have hrle : r ≤ 0 := le_of_lt (pr_lt_of_not_le hr)
      rw [pwqPointLossR_eq_quad_of_unclipped_neg hv ⟨hrle, hu.2 hrle⟩]
      have hg : pwqPointLossR wp' wn' dLo' dHi' r = ofRat (1 / 2) * ofRat wn' * sqR r := by
        unfold pwqPointLossR pwqHalfLossR; simp only [hr, ↓reduceIte]
        by_cases hz : wn' = 0
        · simp [hz, ofRat_zero]; grind
        · have hsq : sqR (-r) = sqR r := by unfold sqR; grind
          simp [hz, dLo', hsq]
      rw [hg]; dsimp only [wn']; rw [ofRat_sub]; grind
  have hrt_u : PwqUnclipped2R wp wn dLo dHi ((ofRat 1 - t) * r₁ + t * r₂) := by
    let rt := (ofRat 1 - t) * r₁ + t * r₂
    constructor
    · intro _
      cases hd : dHi with
      | none => trivial
      | some dh =>
        have hdh0 : 0 ≤ dh := by have := hv.2.2.2.1; rwa [hd] at this
        have hwp_le : ∀ r : R, PwqUnclipped2R wp wn dLo dHi r → ofRat (R := R) wp * r ≤ ofRat dh :=
          fun r hu => by
            rcases le_total (0 : R) r with hp | hn
            · have hh := hu.1 hp; rwa [hd] at hh
            · have hnp : ofRat (R := R) wp * r ≤ 0 := by
                have h := mul_nonneg (ofRat_nonneg (R := R) hv.1) (show 0 ≤ -r by grind)
                rw [mul_neg] at h; grind
              exact le_trans hnp (ofRat_nonneg hdh0)
        change ofRat (R := R) wp * rt ≤ ofRat dh
        rw [show ofRat (R := R) wp * rt =
          (ofRat 1 - t) * (ofRat wp * r₁) + t * (ofRat wp * r₂) by dsimp only [rt]; grind]
        exact pr_convex_comb_le ht0 ht1 (hwp_le r₁ h1) (hwp_le r₂ h2)
    · intro _
      cases hd : dLo with
      | none => trivial
      | some dl =>
        have hdl0 : dl ≤ 0 := by have := hv.2.2.1; rwa [hd] at this
        have hwn_ge : ∀ r : R, PwqUnclipped2R wp wn dLo dHi r → ofRat (R := R) dl ≤ ofRat wn * r :=
          fun r hu => by
            rcases le_total (0 : R) r with hp | hn
            · exact le_trans (by rw [← ofRat_zero (R := R)]; exact ofRat_le hdl0)
                (mul_nonneg (ofRat_nonneg hv.2.1) hp)
            · have hl := hu.2 hn; rwa [hd] at hl
        change ofRat (R := R) dl ≤ ofRat wn * rt
        rw [show ofRat (R := R) wn * rt =
          (ofRat 1 - t) * (ofRat wn * r₁) + t * (ofRat wn * r₂) by dsimp only [rt]; grind]
        exact pr_le_convex_comb ht0 ht1 (hwn_ge r₁ h1) (hwn_ge r₂ h2)
  rw [hdecomp _ hrt_u, hdecomp r₁ h1, hdecomp r₂ h2, sqR_convex_comb t r₁ r₂]
  have hg_conv := pwqPointLossR_convex hv' ht0 ht1 r₁ r₂
  have htot := add_le_add_left hg_conv
    (ofRat (1 / 2) * ofRat wm *
      ((ofRat 1 - t) * sqR r₁ + t * sqR r₂ - t * (ofRat 1 - t) * sqR (r₂ - r₁)))
  grind

/-- Unrestricted asymmetric quadratic channels (`dLo = none, dHi = none`, e.g., Expectile or `ℓ₂`)
automatically satisfy `PwqQuadModulusAtR` with modulus `min wp wn` for ALL `r₁, r₂ : R`. -/
public theorem pwqQuadModulusAtR_of_unrestricted {wp wn : Rat} (hwp : 0 ≤ wp) (hwn : 0 ≤ wn)
    (r₁ r₂ : R) : PwqQuadModulusAtR wp wn none none r₁ r₂ (min wp wn) :=
  ⟨by change 0 ≤ if wp ≤ wn then wp else wn; split <;> assumption,
   Or.inr (Or.inr (Or.inr ⟨Rat.le_refl, ⟨fun _ => trivial, fun _ => trivial⟩,
     ⟨fun _ => trivial, fun _ => trivial⟩⟩))⟩

/-- **Unified Per-Channel PWQ Strong Convexity (`PwqQuadModulusAtR`, `<= std3`):** -/
public theorem pwqPointLossR_strongly_convex_modulus {wp wn w : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1) {r₁ r₂ : R}
    (hmod : PwqQuadModulusAtR wp wn dLo dHi r₁ r₂ w) :
    pwqPointLossR wp wn dLo dHi ((ofRat 1 - t) * r₁ + t * r₂) ≤
      (ofRat 1 - t) * pwqPointLossR wp wn dLo dHi r₁ +
      t * pwqPointLossR wp wn dLo dHi r₂ -
      ofRat (1 / 2) * ofRat w * t * (ofRat 1 - t) * sqR (r₂ - r₁) := by
  have hfac_nn : 0 ≤ ofRat (R := R) (1 / 2) * t * (ofRat 1 - t) * sqR (r₂ - r₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt ofRat_half_pos) ht0) (pr_sub_nn ht1))
      (sq_nonneg _)
  have hstep : ∀ {c : Rat}, w ≤ c →
      ofRat (1 / 2) * ofRat w * t * (ofRat 1 - t) * sqR (r₂ - r₁) ≤
      ofRat (1 / 2) * ofRat c * t * (ofRat 1 - t) * sqR (r₂ - r₁) := fun {c} hwc => by
    have hm := mul_le_mul_of_nonneg_right (ofRat_le (R := R) hwc) hfac_nn
    grind
  rcases hmod.2 with rfl | ⟨hw, h1, h2⟩ | ⟨hw, h1, h2⟩ | ⟨hw, h1, h2⟩
  · have h := pwqPointLossR_convex hv ht0 ht1 r₁ r₂
    rw [ofRat_zero]; grind
  · rw [pwqPointLossR_strongly_convex_pos ht0 ht1 h1 h2]
    exact pr_sub_le (le_refl _) (hstep hw)
  · rw [pwqPointLossR_strongly_convex_neg hv ht0 ht1 h1 h2]
    exact pr_sub_le (le_refl _) (hstep hw)
  · exact le_trans (pwqPointLossR_strongly_convex_unclipped hv ht0 ht1 h1 h2)
      (pr_sub_le (le_refl _) (hstep hw))

/-- **Local Lipschitz Continuity of `pwqPointLossR` (`[ArchimedeanField R]`, `<= std3`):** -/
public theorem pwqPointLossR_lip {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r₁ r₂ : R) :
    absR (pwqPointLossR wp wn dLo dHi r₂ - pwqPointLossR wp wn dLo dHi r₁) ≤
      ofRat (wp + wn) * (absR r₁ + absR r₂) * absR (r₂ - r₁) := by
  have hhalf1 : ofRat (R := R) (1 / 2) ≤ ofRat 1 := ofRat_le (by grind)
  have haux : ∀ a b : R, a ≤ b →
      absR (pwqPointLossR wp wn dLo dHi b - pwqPointLossR wp wn dLo dHi a) ≤
        ofRat (wp + wn) * (absR a + absR b) * (b - a) := fun a b hab => by
    have hwp_nn : (0 : R) ≤ ofRat wp := ofRat_nonneg hv.1
    have hwn_nn : (0 : R) ≤ ofRat wn := ofRat_nonneg hv.2.1
    have hW_nn : (0 : R) ≤ ofRat (wp + wn) := by rw [ofRat_add]; grind
    have hba_nn : 0 ≤ b - a := pr_sub_nn hab
    rcases le_total (0 : R) a with ha_nn | ha_np
    · have hb_nn : 0 ≤ b := le_trans ha_nn hab
      have hmono := pwqPointLossR_mono_nonneg hv ha_nn hab
      rw [absR_of_nonneg (pr_sub_nn hmono), absR_of_nonneg ha_nn, absR_of_nonneg hb_nn]
      by_cases hwp0 : wp = 0
      · have h0 : ∀ x : R, 0 ≤ x → pwqPointLossR wp wn dLo dHi x = 0 := fun x hx => by
          classical unfold pwqPointLossR pwqHalfLossR; simp [hx, hwp0]
        rw [h0 b hb_nn, h0 a ha_nn]
        have hnn := mul_nonneg (mul_nonneg hW_nn (by grind : 0 ≤ a + b)) hba_nn; grind
      · by_cases hu : hiSatR dHi (ofRat wp * a)
        · have hfa := pwqPointLossR_eq_quad_of_unclipped_pos (wn := wn) (dLo := dLo) ⟨ha_nn, hu⟩
          have hfb := pwqPointLossR_le_half_quad hv b
          classical simp only [hb_nn, ↓reduceIte] at hfb
          have hdiff : pwqPointLossR wp wn dLo dHi b - pwqPointLossR wp wn dLo dHi a ≤
              ofRat (1 / 2) * ofRat wp * (sqR b - sqR a) := by rw [hfa]; grind
          have hsq : sqR b - sqR a = (a + b) * (b - a) := by unfold sqR; grind
          have hhalf_le : ofRat (R := R) (1 / 2) * ofRat wp ≤ ofRat (wp + wn) := by
            rw [ofRat_add]
            have h1 := mul_le_mul_of_nonneg_right hhalf1 hwp_nn
            rw [one_mul] at h1; grind
          rw [hsq] at hdiff
          have hm := mul_le_mul_of_nonneg_right hhalf_le
            (mul_nonneg (by grind : 0 ≤ a + b) hba_nn)
          exact le_trans hdiff (by grind)
        · cases hd : dHi with
          | none => rw [hd] at hu; exact False.elim (hu trivial)
          | some dh =>
            rw [hd] at hu; dsimp only [hiSatR] at hu
            have hu_b : ¬(ofRat (R := R) wp * b ≤ ofRat dh) := fun hle =>
              hu (le_trans (mul_le_mul_of_nonneg_left hab hwp_nn) hle)
            have hlin : pwqPointLossR wp wn dLo (some dh) b -
                pwqPointLossR wp wn dLo (some dh) a = ofRat dh * (b - a) := by
              classical unfold pwqPointLossR pwqHalfLossR
              simp only [ha_nn, hb_nn, hwp0, hu, hu_b, ↓reduceIte]; grind
            rw [hlin]
            have hdh_le : ofRat (R := R) dh ≤ ofRat (wp + wn) * (a + b) := by
              have hlt : ofRat (R := R) dh < ofRat wp * a := pr_lt_of_not_le hu
              have h1 : ofRat (R := R) wp * a ≤ ofRat (wp + wn) * a := by
                rw [ofRat_add]; exact mul_le_mul_of_nonneg_right (by grind) ha_nn
              have h2 : ofRat (R := R) (wp + wn) * a ≤ ofRat (wp + wn) * (a + b) :=
                mul_le_mul_of_nonneg_left (by grind) hW_nn
              exact le_trans (le_of_lt hlt) (le_trans h1 h2)
            exact mul_le_mul_of_nonneg_right hdh_le hba_nn
    · rcases le_total (0 : R) b with hb_nn | hb_np
      · have hfa_nn := pwqPointLossR_nonneg hv a
        have hfb_nn := pwqPointLossR_nonneg hv b
        have hfa_le := pwqPointLossR_le_half_quad hv a
        have hfb_le := pwqPointLossR_le_half_quad hv b
        classical
        have hfa_q : pwqPointLossR wp wn dLo dHi a ≤ ofRat (1 / 2) * ofRat wn * sqR a := by
          by_cases ha0 : 0 ≤ a
          · have haeq : a = 0 := le_antisymm ha_np ha0
            subst haeq; rw [pwqPointLossR_zero hv]; unfold sqR; grind
          · simpa [ha0] using hfa_le
        have hfb_q : pwqPointLossR wp wn dLo dHi b ≤ ofRat (1 / 2) * ofRat wp * sqR b := by
          simpa [hb_nn] using hfb_le
        have habs_f : absR (pwqPointLossR wp wn dLo dHi b - pwqPointLossR wp wn dLo dHi a) ≤
            pwqPointLossR wp wn dLo dHi a + pwqPointLossR wp wn dLo dHi b := by
          rw [absR_le_iff]; grind
        rw [absR_of_nonpos ha_np, absR_of_nonneg hb_nn]
        have hba_eq : b - a = -a + b := by grind
        have hsum_q : ofRat (1 / 2) * ofRat wn * sqR a + ofRat (1 / 2) * ofRat wp * sqR b ≤
            ofRat (wp + wn) * (sqR a + sqR b) := by
          rw [ofRat_add]
          have h1 : ofRat (R := R) (1 / 2) * ofRat wn ≤ ofRat wp + ofRat wn := by
            have hm := mul_le_mul_of_nonneg_right hhalf1 hwn_nn; rw [one_mul] at hm; grind
          have h2 : ofRat (R := R) (1 / 2) * ofRat wp ≤ ofRat wp + ofRat wn := by
            have hm := mul_le_mul_of_nonneg_right hhalf1 hwp_nn; rw [one_mul] at hm; grind
          have hm1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg a)
          have hm2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg b)
          have hs := pr_add_le hm1 hm2; grind
        have hsq_le : sqR a + sqR b ≤ sqR (-a + b) := by
          have hcross : 0 ≤ ofRat 2 * (-a) * b :=
            mul_nonneg (mul_nonneg (le_of_lt ofRat_two_pos) (by grind)) hb_nn
          unfold sqR at *; grind
        have hfin : ofRat (wp + wn) * (sqR a + sqR b) ≤
            ofRat (wp + wn) * (-a + b) * (-a + b) := by
          have hm := mul_le_mul_of_nonneg_left hsq_le hW_nn
          rwa [show sqR (-a + b) = (-a + b) * (-a + b) from rfl, ← mul_assoc] at hm
        rw [hba_eq]
        exact le_trans habs_f (le_trans (pr_add_le hfa_q hfb_q) (le_trans hsum_q hfin))
      · have hanti := pwqPointLossR_anti_nonpos hv hab hb_np
        rw [absR_sub, absR_of_nonneg (pr_sub_nn hanti), absR_of_nonpos ha_np, absR_of_nonpos hb_np]
        by_cases hwn0 : wn = 0
        · have h0 : ∀ x : R, x ≤ 0 → pwqPointLossR wp wn dLo dHi x = 0 := fun x hx => by
            by_cases hx0 : x = 0
            · subst hx0; exact pwqPointLossR_zero hv
            · have hnot : ¬(0 ≤ x) := pr_not_le (pr_lt_of_le_of_ne hx hx0)
              classical unfold pwqPointLossR pwqHalfLossR; simp [hnot, hwn0]
          rw [h0 a ha_np, h0 b hb_np]
          have hnn := mul_nonneg (mul_nonneg hW_nn (by grind : 0 ≤ -a + -b)) hba_nn; grind
        · by_cases hu : loSatR dLo (ofRat wn * b)
          · have hfb := pwqPointLossR_eq_quad_of_unclipped_neg hv ⟨hb_np, hu⟩
            have hfa_q : pwqPointLossR wp wn dLo dHi a ≤ ofRat (1 / 2) * ofRat wn * sqR a := by
              classical
              by_cases ha0 : 0 ≤ a
              · have haeq : a = 0 := le_antisymm ha_np ha0
                subst haeq; rw [pwqPointLossR_zero hv]; unfold sqR; grind
              · have h := pwqPointLossR_le_half_quad hv a; simpa [ha0] using h
            have hdiff : pwqPointLossR wp wn dLo dHi a - pwqPointLossR wp wn dLo dHi b ≤
                ofRat (1 / 2) * ofRat wn * (sqR a - sqR b) := by rw [hfb]; grind
            have hsq : sqR a - sqR b = (-a + -b) * (b - a) := by unfold sqR; grind
            have hhalf_le : ofRat (R := R) (1 / 2) * ofRat wn ≤ ofRat (wp + wn) := by
              rw [ofRat_add]
              have h1 := mul_le_mul_of_nonneg_right hhalf1 hwn_nn; rw [one_mul] at h1; grind
            rw [hsq] at hdiff
            have hm := mul_le_mul_of_nonneg_right hhalf_le
              (mul_nonneg (by grind : 0 ≤ -a + -b) hba_nn)
            exact le_trans hdiff (by grind)
          · cases hd : dLo with
            | none => rw [hd] at hu; exact False.elim (hu trivial)
            | some dl =>
              rw [hd] at hu; dsimp only [loSatR] at hu
              have hdl0 : dl ≤ 0 := by have := hv.2.2.1; rwa [hd] at this
              have hgt_b : ¬(ofRat (R := R) wn * (-b) ≤ ofRat (-dl)) := fun hle =>
                hu (by rw [ofRat_neg] at hle; grind)
              have hgt_a : ¬(ofRat (R := R) wn * (-a) ≤ ofRat (-dl)) := fun hle =>
                hgt_b (le_trans (mul_le_mul_of_nonneg_left (by grind) hwn_nn) hle)
              have hb_neg : ¬(0 ≤ b) := fun hb0 => by
                have hb_eq : b = 0 := le_antisymm hb_np hb0
                subst hb_eq; apply hu; change ofRat (R := R) dl ≤ ofRat wn * 0
                rw [mul_zero, ← ofRat_zero (R := R)]; exact ofRat_le hdl0
              have ha_neg : ¬(0 ≤ a) := fun ha0 => hb_neg (le_trans ha0 hab)
              have hlin : pwqPointLossR wp wn (some dl) dHi a -
                  pwqPointLossR wp wn (some dl) dHi b = ofRat (-dl) * (b - a) := by
                classical unfold pwqPointLossR pwqHalfLossR
                have hmap : Option.map (- ·) (some dl) = some (-dl) := rfl
                simp only [ha_neg, hb_neg, hwn0, hmap, hgt_a, hgt_b, ↓reduceIte]; grind
              rw [hlin]
              have hdl_le : ofRat (R := R) (-dl) ≤ ofRat (wp + wn) * (-a + -b) := by
                have hlt : ofRat (R := R) (-dl) < ofRat wn * (-b) := pr_lt_of_not_le hgt_b
                have h1 : ofRat (R := R) wn * (-b) ≤ ofRat (wp + wn) * (-b) := by
                  rw [ofRat_add]; exact mul_le_mul_of_nonneg_right (by grind) (by grind)
                have h2 : ofRat (R := R) (wp + wn) * (-b) ≤ ofRat (wp + wn) * (-a + -b) :=
                  mul_le_mul_of_nonneg_left (by grind) hW_nn
                exact le_trans (le_of_lt hlt) (le_trans h1 h2)
              exact mul_le_mul_of_nonneg_right hdl_le hba_nn
  rcases le_total r₁ r₂ with hle | hle
  · rw [absR_of_nonneg (pr_sub_nn hle)]; exact haux r₁ r₂ hle
  · rw [absR_sub (pwqPointLossR wp wn dLo dHi r₂), absR_sub r₂ r₁,
      absR_of_nonneg (pr_sub_nn hle), add_comm (absR r₁)]
    exact haux r₂ r₁ hle

end
end PwqPointwiseTheory

/-! ## 2. PWQ `ℚ^p → R^p` Top-`M` Pool Lift & Within-Support / Global Recovery Theorems -/

section PwqRecovery

variable {R : Type u} [ArchimedeanField R]

private local instance : Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
private local instance : Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩
private local instance : Std.Associative (α := R) (· * ·) := ⟨mul_assoc⟩
private local instance : Std.Commutative (α := R) (· * ·) := ⟨mul_comm⟩

private theorem pwq_l0_exists_rat_approx_same_supp (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 : RVec P.p) (hValid : PwqValidChannels ch) {δ_min : Rat} (hδ : 0 ≤ δ_min)
    (β' : Fin P.p → R) (hβ' : P.BoxFeasR β') (hme : MinEffectFeasR δ_min β')
    {ε : R} (hε : 0 < ε) :
    ∃ q : RVec P.p, P.BoxFeas q ∧ (∀ j : Fin P.p, q j = 0 ↔ β' j = 0) ∧
      supportCount q = supportSizeR β' ∧ MinEffectFeas δ_min q ∧
      absR (pwqL0ObjR P ch lam0 (fun j => ofRat (R := R) (q j)) - pwqL0ObjR P ch lam0 β') < ε := by
  let rowL1 : Fin P.n → R := fun i => finSumR fun j => absR (ofRat (R := R) (P.X i j))
  let Cfit : R := finSumR fun i =>
    ofRat (ch.wPos i + ch.wNeg i) * (ofRat 2 * absR (P.resR β' i) + rowL1 i) * rowL1 i
  let Cpen : R := finSumR fun j =>
    absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
      ofRat (P.rho j / 2) * (ofRat 2 * absR (β' j) + ofRat 1)
  have hrow_nn : ∀ i, 0 ≤ rowL1 i := fun i => finSumR_nonneg fun j => absR_nonneg _
  have hCfit_nn : 0 ≤ Cfit := finSumR_nonneg fun i => by
    have hW : (0 : R) ≤ ofRat (ch.wPos i + ch.wNeg i) :=
      ofRat_nonneg (Rat.add_nonneg (hValid i).1 (hValid i).2.1)
    exact mul_nonneg (mul_nonneg hW (by
      have := mul_nonneg (le_of_lt (ofRat_two_pos (R := R))) (absR_nonneg (P.resR β' i))
      have := hrow_nn i; grind)) (hrow_nn i)
  have hCpen_nn : 0 ≤ Cpen := finSumR_nonneg fun j => by
    have hρ : (0 : R) ≤ ofRat (P.rho j / 2) :=
      ofRat_nonneg (rat_div_nonneg (P.hrho j) (by decide))
    have h2 : (0 : R) ≤ ofRat 2 * absR (β' j) + ofRat 1 := by
      have := mul_nonneg (le_of_lt (ofRat_two_pos (R := R))) (absR_nonneg (β' j))
      have := zero_lt_one (R := R); grind
    have := mul_nonneg hρ h2; have := absR_nonneg (ofRat (R := R) (P.lamPos j))
    have := absR_nonneg (ofRat (R := R) (P.lamNeg j)); grind
  let L : R := Cfit + Cpen + ofRat 1
  have hCsum_nn : 0 ≤ Cfit + Cpen := by grind
  have hL_pos : 0 < L := pr_add_pos_of_nn_pos hCsum_nn zero_lt_one
  let δ : R := minR (ofRat 1) (ε / L)
  have hδ_pos : 0 < δ := lt_minR zero_lt_one (div_pos hε hL_pos)
  have hδ1 : δ ≤ ofRat 1 := minR_le_left _ _
  have hex : ∀ j : Fin P.p,
      ∃ qj : Rat, loSat (P.lo j) qj ∧ hiSat (P.hi j) qj ∧ (qj = 0 ↔ β' j = 0) ∧
        (qj = 0 ∨ δ_min ≤ qj.abs) ∧ absR (ofRat (R := R) qj - β' j) < δ :=
    fun j => exists_rat_approx_in_box_opt_min_effect (P.lo j) (P.hi j) δ_min hδ (β' j)
      (hβ' j).1 (hβ' j).2 (hme j) hδ_pos
  let q : RVec P.p := fun j => Classical.choose (hex j)
  have hq := fun j => Classical.choose_spec (hex j)
  let qR : Fin P.p → R := fun j => ofRat (q j)
  have hsupp_eq : suppEqR qR β' := fun j => by
    dsimp only [qR]; rw [ofRat_eq_zero_iff]; exact (hq j).2.2.1
  have hcard_eq : supportCount q = supportSizeR β' := by
    rw [← L0BwenProb.supportSizeR_ofRat (R := R) q]
    exact L0BwenProb.supportSizeR_eq_of_suppEq _ _ hsupp_eq
  have hclose : ∀ j, absR (qR j - β' j) ≤ δ := fun j => le_of_lt (hq j).2.2.2.2
  have hres_diff : ∀ i : Fin P.n, absR (P.resR qR i - P.resR β' i) ≤ rowL1 i * δ := fun i => by
    rw [unified_resR_diff P qR β' i, absR_neg]; unfold UnifiedProb.matVecR
    refine le_trans (finSumR_absR_le _) ?_
    have hs : finSumR (fun j => absR (ofRat (P.X i j) * (qR j - β' j))) ≤
        finSumR (fun j => δ * absR (ofRat (P.X i j))) := finSumR_le fun j => by
      rw [absR_mul, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hclose j) (absR_nonneg _)
    rwa [finSumR_mul_left, mul_comm δ] at hs
  have hfit_diff : absR (pwqDataFitR ch (P.resR qR) - pwqDataFitR ch (P.resR β')) ≤ Cfit * δ := by
    unfold pwqDataFitR; rw [← finSumR_sub]; refine le_trans (finSumR_absR_le _) ?_
    have hs : finSumR (fun i => absR (pwqPointLossR (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i)
          (P.resR qR i) - pwqPointLossR (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i)
          (P.resR β' i))) ≤
        finSumR (fun i =>
          (ofRat (ch.wPos i + ch.wNeg i) * (ofRat 2 * absR (P.resR β' i) + rowL1 i) *
            rowL1 i) * δ) := finSumR_le fun i => by
      have hlip := pwqPointLossR_lip (hValid i) (P.resR β' i) (P.resR qR i)
      have hW : (0 : R) ≤ ofRat (ch.wPos i + ch.wNeg i) :=
        ofRat_nonneg (Rat.add_nonneg (hValid i).1 (hValid i).2.1)
      have hd := hres_diff i
      have hd1 : absR (P.resR qR i - P.resR β' i) ≤ rowL1 i := by
        have hm := mul_le_mul_of_nonneg_left hδ1 (hrow_nn i); rw [mul_one] at hm
        exact le_trans hd hm
      have hsum_abs : absR (P.resR β' i) + absR (P.resR qR i) ≤
          ofRat 2 * absR (P.resR β' i) + rowL1 i := by
        have htri := absR_triangle (P.resR qR i - P.resR β' i) (P.resR β' i)
        have hsub : P.resR qR i - P.resR β' i + P.resR β' i = P.resR qR i := by grind
        rw [hsub] at htri; grind
      have hfac_nn : 0 ≤ ofRat 2 * absR (P.resR β' i) + rowL1 i := by
        have := mul_nonneg (le_of_lt (ofRat_two_pos (R := R))) (absR_nonneg (P.resR β' i))
        have := hrow_nn i; grind
      have hm1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_abs hW) (absR_nonneg (P.resR qR i - P.resR β' i))
      have hm2 := mul_le_mul_of_nonneg_left hd (mul_nonneg hW hfac_nn)
      exact le_trans hlip (le_trans hm1 (by grind))
    have hmul : finSumR (fun i =>
        (ofRat (ch.wPos i + ch.wNeg i) * (ofRat 2 * absR (P.resR β' i) + rowL1 i) *
          rowL1 i) * δ) = Cfit * δ := by
      dsimp only [Cfit]; rw [mul_comm Cfit δ, ← finSumR_mul_left]
      exact finSumR_congr fun _ => mul_comm _ δ
    rwa [hmul] at hs
  have hpen_diff : absR (finSumR (fun j => P.penCoordR j (qR j)) -
      finSumR (fun j => P.penCoordR j (β' j))) ≤ Cpen * δ := by
    rw [← finSumR_sub]; refine le_trans (finSumR_absR_le _) ?_
    have hs : finSumR (fun j => absR (P.penCoordR j (qR j) - P.penCoordR j (β' j))) ≤
        finSumR (fun j => (absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
          ofRat (P.rho j / 2) * (ofRat 2 * absR (β' j) + ofRat 1)) * δ) := finSumR_le fun j => by
      unfold UnifiedProb.penCoordR
      have ht1 := absR_add_sub_le
        (ofRat (P.lamPos j) * posPartR (qR j) + ofRat (P.lamNeg j) * negPartR (qR j))
        (ofRat (P.rho j / 2) * sqR (qR j))
        (ofRat (P.lamPos j) * posPartR (β' j) + ofRat (P.lamNeg j) * negPartR (β' j))
        (ofRat (P.rho j / 2) * sqR (β' j))
      have ht2 := absR_add_sub_le
        (ofRat (P.lamPos j) * posPartR (qR j)) (ofRat (P.lamNeg j) * negPartR (qR j))
        (ofRat (P.lamPos j) * posPartR (β' j)) (ofRat (P.lamNeg j) * negPartR (β' j))
      have h1 : absR (ofRat (P.lamPos j) * posPartR (qR j) -
          ofRat (P.lamPos j) * posPartR (β' j)) ≤ absR (ofRat (P.lamPos j)) * δ := by
        rw [show ofRat (P.lamPos j) * posPartR (qR j) - ofRat (P.lamPos j) * posPartR (β' j) =
          ofRat (P.lamPos j) * (posPartR (qR j) - posPartR (β' j)) by grind, absR_mul]
        exact mul_le_mul_of_nonneg_left (le_trans (posPartR_sub_absR_le _ _) (hclose j))
          (absR_nonneg _)
      have h2 : absR (ofRat (P.lamNeg j) * negPartR (qR j) -
          ofRat (P.lamNeg j) * negPartR (β' j)) ≤ absR (ofRat (P.lamNeg j)) * δ := by
        rw [show ofRat (P.lamNeg j) * negPartR (qR j) - ofRat (P.lamNeg j) * negPartR (β' j) =
          ofRat (P.lamNeg j) * (negPartR (qR j) - negPartR (β' j)) by grind, absR_mul]
        exact mul_le_mul_of_nonneg_left (le_trans (negPartR_sub_absR_le _ _) (hclose j))
          (absR_nonneg _)
      have hρ_nn : (0 : R) ≤ ofRat (P.rho j / 2) :=
        ofRat_nonneg (rat_div_nonneg (P.hrho j) (by decide))
      have h3 : absR (ofRat (P.rho j / 2) * sqR (qR j) -
          ofRat (P.rho j / 2) * sqR (β' j)) ≤
          ofRat (P.rho j / 2) * (ofRat 2 * absR (β' j) + ofRat 1) * δ := by
        rw [show ofRat (P.rho j / 2) * sqR (qR j) - ofRat (P.rho j / 2) * sqR (β' j) =
          ofRat (P.rho j / 2) * (sqR (qR j) - sqR (β' j)) by grind,
          absR_mul, absR_of_nonneg hρ_nn]
        have hfac_nn : 0 ≤ ofRat 2 * absR (β' j) + ofRat 1 := by
          have := mul_nonneg (le_of_lt (ofRat_two_pos (R := R))) (absR_nonneg (β' j))
          have := zero_lt_one (R := R); grind
        have hs3 := le_trans (sqR_sub_absR_le (β' j) (qR j))
          (le_trans (mul_le_mul_of_nonneg_right
              (add_le_add_left (le_trans (hclose j) hδ1) _) (absR_nonneg _))
            (mul_le_mul_of_nonneg_left (hclose j) hfac_nn))
        have hm := mul_le_mul_of_nonneg_left hs3 hρ_nn; grind
      have htot := le_trans ht1 (pr_add_le (le_trans ht2 (pr_add_le h1 h2)) h3); grind
    have hmul : finSumR (fun j => (absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
        ofRat (P.rho j / 2) * (ofRat 2 * absR (β' j) + ofRat 1)) * δ) = Cpen * δ := by
      dsimp only [Cpen]; rw [mul_comm Cpen δ, ← finSumR_mul_left]
      exact finSumR_congr fun _ => mul_comm _ δ
    rwa [hmul] at hs
  have hl0_same :
      finSumR (fun j : Fin P.p => open Classical in if qR j = 0 then (0 : R) else ofRat (lam0 j)) =
      finSumR (fun j : Fin P.p => open Classical in if β' j = 0 then (0 : R) else ofRat (lam0 j))
      := finSumR_congr fun j => by
    classical by_cases hz : β' j = 0
    · simp [hz, (hsupp_eq j).mpr hz]
    · have hnz : qR j ≠ 0 := fun h => hz ((hsupp_eq j).mp h)
      simp [hz, hnz]
  have hobj_diff : pwqL0ObjR P ch lam0 qR - pwqL0ObjR P ch lam0 β' =
      (pwqDataFitR ch (P.resR qR) - pwqDataFitR ch (P.resR β')) +
      (finSumR (fun j => P.penCoordR j (qR j)) - finSumR (fun j => P.penCoordR j (β' j))) := by
    unfold pwqL0ObjR; rw [finSumR_add, finSumR_add, hl0_same]; grind
  have hstrict : (Cfit + Cpen) * δ < ε := by
    have hLδ : δ * L ≤ ε := (le_div_iff hL_pos).mp (minR_le_right _ _)
    have hltL : Cfit + Cpen < L := by
      dsimp only [L]; exact pr_lt_of_le_of_ne (by
        have := le_of_lt (zero_lt_one (R := R)); grind) (fun h =>
        pr_ne_of_gt (zero_lt_one (R := R)) (by grind))
    exact pr_lt_of_lt_of_le (mul_lt_mul_of_pos_right hltL hδ_pos) (by rw [mul_comm]; exact hLδ)
  refine ⟨q, fun j => ⟨(hq j).1, (hq j).2.1⟩, fun j => (hq j).2.2.1, hcard_eq,
    fun j => (hq j).2.2.2.1, ?_⟩
  rw [hobj_diff]
  exact pr_lt_of_le_of_lt
    (le_trans (absR_triangle _ _) (by
      have := pr_add_le hfit_diff hpen_diff; grind)) hstrict

private theorem pwq_topm_cert_core {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    (hValid : PwqValidChannels ch) {mode : CardMode} {δ_min : Rat} (hδ0 : 0 ≤ δ_min)
    {M : Nat} {pool : TopMPool P.p} {tol : Rat}
    (hval : PwqTopMPoolValid P ch lam0 mode M pool)
    (hval_me : ∀ a : Nat, a < pool.len → MinEffectFeas δ_min (pool.beta a))
    (hout : ∀ q : RVec P.p, P.BoxFeas q → CardFeas mode q → MinEffectFeas δ_min q →
      (∀ a : Nat, a < pool.len → ¬ suppEq q (pool.beta a)) →
      pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - pwqL0Obj P ch lam0 q ≤ tol)
    (hin : ∀ a : Nat, a < pool.len →
      ∀ q : RVec P.p, P.BoxFeas q → CardFeas mode q → MinEffectFeas δ_min q →
      suppEq q (pool.beta a) → pool.pHi a - pwqL0Obj P ch lam0 q ≤ tol) :
    TopMRashomonCertR (R := R)
      (fun β => P.BoxFeasR β ∧ CardFeasR mode β ∧ MinEffectFeasR δ_min β)
      (pwqL0ObjR P ch lam0) M pool tol := by
  have hcard_eq : ∀ {q : RVec P.p} {β' : Fin P.p → R},
      CardFeasR mode β' → supportCount q = supportSizeR β' → CardFeas mode q := fun hc heq => by
    cases mode with
    | atMost K => unfold CardFeas; unfold CardFeasR at hc; rwa [heq]
    | exact K => unfold CardFeas; unfold CardFeasR at hc; rwa [heq]
  have hlt_add : ∀ {b a x ε : R}, b ≤ a → absR (a - x) < ε → b < x + ε :=
    fun {_ a x ε} hba hnear => by
      have h1 : a - x < ε := pr_lt_of_le_of_lt (le_absR _) hnear
      exact pr_lt_of_le_of_lt hba (pr_lt_of_not_le fun hle => pr_not_le h1 (by grind))
  exact {
    len_le := hval.1
    entry_feas := fun a ha =>
      ⟨(P.boxFeasR_ofRat_iff _).mpr (hval.2.1 a ha).1,
       (L0BwenProb.cardFeasR_ofRat_iff mode _).mpr (hval.2.1 a ha).2.1,
       (L0BwenProb.minEffectFeasR_ofRat_iff δ_min _).mpr (hval_me a ha)⟩
    entry_pHi := fun a ha => by
      rw [pwqL0ObjR_ofRat]; exact ofRat_le (hval.2.1 a ha).2.2
    distinct_supp := hval.2.2.1
    sorted_pHi := hval.2.2.2
    in_pool_opt := fun a ha β' hβ' hsupp => by
      have hbd : ofRat (R := R) (pool.pHi a - tol) ≤ pwqL0ObjR P ch lam0 β' := by
        apply le_of_forall_pos_lt; intro ε hε
        rcases pwq_l0_exists_rat_approx_same_supp P ch lam0 hValid hδ0 β' hβ'.1 hβ'.2.2 hε with
          ⟨q, hqf, hqs, hqc, hqme, hnear⟩
        have hqsa : suppEq q (pool.beta a) := fun j => by
          have hs := hsupp j; rw [ofRat_eq_zero_iff] at hs; exact (hqs j).trans hs
        have hopt := hin a ha q hqf (hcard_eq hβ'.2.1 hqc) hqme hqsa
        have hle : ofRat (R := R) (pool.pHi a - tol) ≤
            pwqL0ObjR P ch lam0 (fun j => ofRat (q j)) := by
          rw [pwqL0ObjR_ofRat]; exact ofRat_le (by grind)
        exact hlt_add hle hnear
      rw [ofRat_sub] at hbd; exact pr_sub_le_swap hbd
    out_pool_opt := fun β' hβ' hnot => by
      rcases pwq_l0_exists_rat_approx_same_supp P ch lam0 hValid hδ0 β' hβ'.1 hβ'.2.2
          (zero_lt_one (R := R)) with ⟨q0, hq0f, hq0s, hq0c, hq0me, _⟩
      have hq0_not : ∀ a : Nat, a < pool.len → ¬ suppEq q0 (pool.beta a) := fun a ha hs =>
        hnot a ha fun j => by rw [ofRat_eq_zero_iff]; exact (hq0s j).symm.trans (hs j)
      have ⟨hfull, hMpos, _⟩ := hout q0 hq0f (hcard_eq hβ'.2.1 hq0c) hq0me hq0_not
      have hbd : ofRat (R := R) (pool.pHi (M - 1) - tol) ≤ pwqL0ObjR P ch lam0 β' := by
        apply le_of_forall_pos_lt; intro ε hε
        rcases pwq_l0_exists_rat_approx_same_supp P ch lam0 hValid hδ0 β' hβ'.1 hβ'.2.2 hε with
          ⟨q, hqf, hqs, hqc, hqme, hnear⟩
        have hq_not : ∀ a : Nat, a < pool.len → ¬ suppEq q (pool.beta a) := fun a ha hs =>
          hnot a ha fun j => by rw [ofRat_eq_zero_iff]; exact (hqs j).symm.trans (hs j)
        have hopt := (hout q hqf (hcard_eq hβ'.2.1 hqc) hqme hq_not).2.2
        have hle : ofRat (R := R) (pool.pHi (M - 1) - tol) ≤
            pwqL0ObjR P ch lam0 (fun j => ofRat (q j)) := by
          rw [pwqL0ObjR_ofRat]; exact ofRat_le (by grind)
        exact hlt_add hle hnear
      rw [ofRat_sub] at hbd
      exact ⟨hfull, hMpos, pr_sub_le_swap hbd⟩ }

public section

/-- **Universal `ℚ^p → R^p` Lift of `PwqTopMPoolInv` to `TopMRashomonCertR` (`<= std3`):** -/
public theorem pwq_topm_rashomon_cert_R {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    (hValid : PwqValidChannels ch) {mode : CardMode} {M : Nat} {pool : TopMPool P.p} {tol : Rat}
    (hinv : PwqTopMPoolInv P ch lam0 mode M pool tol []) :
    TopMRashomonCertR (R := R) (fun β => P.BoxFeasR β ∧ CardFeasR mode β)
      (pwqL0ObjR P ch lam0) M pool tol := by
  have hrash := pwq_topm_rashomon_sound hinv
  have hcore := pwq_topm_cert_core (R := R) hValid (δ_min := 0) Rat.le_refl hrash.1
    (fun _ _ j => Or.inr (by rw [rat_abs_eq]; split <;> grind))
    (fun q hqf hqc _ hnot => let r := hrash.2.1 q hqf hqc hnot; ⟨r.1, r.2.1, r.2.2.1⟩)
    (fun a ha q hqf hqc _ hs => (hrash.2.2.1 a ha q hqf hqc hs).1)
  have hme0 : ∀ β : Fin P.p → R, MinEffectFeasR (R := R) 0 β := fun β j =>
    Or.inr (by rw [ofRat_zero]; exact absR_nonneg _)
  exact {
    len_le := hcore.len_le
    entry_feas := fun a ha => ⟨(hcore.entry_feas a ha).1, (hcore.entry_feas a ha).2.1⟩
    entry_pHi := hcore.entry_pHi
    distinct_supp := hcore.distinct_supp
    sorted_pHi := hcore.sorted_pHi
    in_pool_opt := fun a ha β hβ hs => hcore.in_pool_opt a ha β ⟨hβ.1, hβ.2, hme0 β⟩ hs
    out_pool_opt := fun β hβ hnot => hcore.out_pool_opt β ⟨hβ.1, hβ.2, hme0 β⟩ hnot }

/-- **Universal `ℚ^p → R^p` Lift of `PwqTopMMinEffectPoolInv` to `TopMRashomonCertR`:** -/
public theorem pwq_topm_min_effect_rashomon_cert_R {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} (hValid : PwqValidChannels ch) {mode : CardMode} {δ_min : Rat}
    (hδ : 0 < δ_min) {M : Nat} {pool : TopMPool P.p} {tol : Rat}
    (hinv : PwqTopMMinEffectPoolInv P ch lam0 mode δ_min M pool tol []) :
    TopMRashomonCertR (R := R)
      (fun β => P.BoxFeasR β ∧ CardFeasR mode β ∧ MinEffectFeasR δ_min β)
      (pwqL0ObjR P ch lam0) M pool tol := by
  have hrash := pwq_topm_min_effect_rashomon_sound hδ hinv
  exact pwq_topm_cert_core (R := R) hValid (Rat.le_of_lt hδ) hrash.1.1 hrash.1.2
    (fun q hqf hqc hqme hnot => let r := hrash.2.2.2.1 q hqf hqc hqme hnot; ⟨r.1, r.2.1, r.2.2.1⟩)
    (fun a ha q hqf hqc hqme hs => (hrash.2.2.2.2.1 a ha q hqf hqc hqme hs).1)

/-- **Within-Support Convex-Combination Growth for `pwqL0ObjR` (`<= std3`):** -/
public theorem pwq_l0_same_supp_convex_growth_R (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 : RVec P.p) (hValid : PwqValidChannels ch)
    {β βStar : Fin P.p → R} {w : Fin P.n → Rat} {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1)
    (hmod : ∀ i : Fin P.n,
      PwqQuadModulusAtR (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i)
        (P.resR βStar i) (P.resR β i) (w i))
    (hsupp : suppEqR β βStar)
    (hsupp_t : suppEqR (fun j => (ofRat 1 - t) * βStar j + t * β j) βStar) :
    let βt : Fin P.p → R := fun j => (ofRat 1 - t) * βStar j + t * β j
    pwqL0ObjR P ch lam0 βt ≤
      (ofRat 1 - t) * pwqL0ObjR P ch lam0 βStar + t * pwqL0ObjR P ch lam0 β -
      ofRat (1 / 2) * t * (ofRat 1 - t) *
        (finSumR (fun i : Fin P.n => ofRat (w i) * sqR (P.matVecR (fun j => β j - βStar j) i)) +
          finSumR (fun j : Fin P.p => ofRat (P.rho j) * sqR (β j - βStar j))) := by
  intro βt
  have hfit : pwqDataFitR ch (P.resR βt) ≤
      (ofRat 1 - t) * pwqDataFitR ch (P.resR βStar) + t * pwqDataFitR ch (P.resR β) -
      ofRat (1 / 2) * t * (ofRat 1 - t) *
        finSumR (fun i : Fin P.n => ofRat (w i) * sqR (P.matVecR (fun j => β j - βStar j) i)) := by
    unfold pwqDataFitR
    rw [← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_add, ← finSumR_sub]
    refine finSumR_le fun i => ?_
    rw [unified_resR_convex_comb P β βStar t i]
    have hsc := pwqPointLossR_strongly_convex_modulus (hValid i) ht0 ht1 (hmod i)
    rw [unified_resR_diff P β βStar i] at hsc
    have hsqneg : sqR (-P.matVecR (fun j => β j - βStar j) i) =
        sqR (P.matVecR (fun j => β j - βStar j) i) := by unfold sqR; grind
    rw [hsqneg] at hsc; grind
  have hl0_eq : ∀ (γ : Fin P.p → R), suppEqR γ βStar →
      finSumR (fun j : Fin P.p => open Classical in if γ j = 0 then (0 : R) else ofRat (lam0 j)) =
      finSumR (fun j : Fin P.p => open Classical in if βStar j = 0 then (0 : R) else ofRat (lam0 j))
      := fun γ hs => finSumR_congr fun j => by
    classical by_cases hz : βStar j = 0
    · simp [hz, (hs j).mpr hz]
    · have hnz : γ j ≠ 0 := fun h => hz ((hs j).mp h)
      simp [hz, hnz]
  have hpen : finSumR (fun j => P.penCoordR j (βt j)) ≤
      (ofRat 1 - t) * finSumR (fun j => P.penCoordR j (βStar j)) +
      t * finSumR (fun j => P.penCoordR j (β j)) -
      ofRat (1 / 2) * t * (ofRat 1 - t) *
        finSumR (fun j : Fin P.p => ofRat (P.rho j) * sqR (β j - βStar j)) := by
    rw [← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_add, ← finSumR_sub]
    exact finSumR_le fun j => unified_penCoordR_convex_growth P j ht0 ht1 (βStar j) (β j)
  unfold pwqL0ObjR
  rw [finSumR_add, finSumR_add, finSumR_add, hl0_eq βt hsupp_t, hl0_eq β hsupp]
  have htot := pr_add_le hfit hpen; grind

/-- **Sharp `2 * tol` Master Within-Support PWQ Energy Bound (`[ArchimedeanField R]`, `<= std3`):**
Simultaneously bounds weighted unclipped-channel residual distance `∑ w_i (X(β - β*))_i²` AND
weighted ridge distance `∑ ρ_j (β_j - β*_j)²` by `ofRat (2 * tol)`. -/
public theorem pwq_l0_same_supp_energy_le_R (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 : RVec P.p) (hValid : PwqValidChannels ch)
    {FeasR : (Fin P.p → R) → Prop} {β βStar : Fin P.p → R} {w : Fin P.n → Rat} {tol : Rat}
    (hmod : ∀ i : Fin P.n,
      PwqQuadModulusAtR (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i)
        (P.resR βStar i) (P.resR β i) (w i))
    (hsupp : suppEqR β βStar) (hray : SameSuppRayFeas FeasR β βStar)
    (hle_opt : pwqL0ObjR P ch lam0 βStar ≤ pwqL0ObjR P ch lam0 β)
    (hgap : pwqL0ObjR P ch lam0 β - pwqL0ObjR P ch lam0 βStar ≤ ofRat tol)
    (hmin : ∀ z : Fin P.p → R, FeasR z → pwqL0ObjR P ch lam0 βStar ≤ pwqL0ObjR P ch lam0 z) :
    finSumR (fun i : Fin P.n => ofRat (w i) * sqR (P.matVecR (fun j => β j - βStar j) i)) +
      finSumR (fun j : Fin P.p => ofRat (P.rho j) * sqR (β j - βStar j)) ≤
      ofRat (2 * tol) := by
  rcases hray with ⟨t0, ht0_pos, ht0_le1, hray_ok⟩
  refine strong_convexity_finish_ray_R ht0_pos ht0_le1 hle_opt hgap fun t htp htt => ?_
  have ⟨hfeas_t, hsupp_t⟩ := hray_ok t htp htt
  exact le_trans (hmin _ hfeas_t)
    (pwq_l0_same_supp_convex_growth_R P ch lam0 hValid (le_of_lt htp)
      (le_trans (le_of_lt htt) ht0_le1) hmod hsupp hsupp_t)

/-- **Sharp `2 * tol` Unconditional Tobit/Huber/Expectile Within-Support Ridge Recovery
(`pwqL0ObjR`, `[ArchimedeanField R]`, `<= std3`):**
ZERO residual-clipping assumptions required! Works for ALL valid PWQ channels whenever
`ρ_S ≤ P.rho j` on active coordinates `βStar j ≠ 0`. -/
public theorem pwq_l0_same_supp_ridge_dist_le_R (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 : RVec P.p) (hValid : PwqValidChannels ch)
    {FeasR : (Fin P.p → R) → Prop} {β βStar : Fin P.p → R} {ρS tol : Rat}
    (hsupp : suppEqR β βStar) (hray : SameSuppRayFeas FeasR β βStar)
    (hρS : ∀ j : Fin P.p, βStar j ≠ 0 → ρS ≤ P.rho j)
    (hle_opt : pwqL0ObjR P ch lam0 βStar ≤ pwqL0ObjR P ch lam0 β)
    (hgap : pwqL0ObjR P ch lam0 β - pwqL0ObjR P ch lam0 βStar ≤ ofRat tol)
    (hmin : ∀ z : Fin P.p → R, FeasR z → pwqL0ObjR P ch lam0 βStar ≤ pwqL0ObjR P ch lam0 z) :
    ofRat (R := R) ρS * normSqR (fun j => β j - βStar j) ≤ ofRat (2 * tol) ∧
    (0 < ρS → normSqR (fun j => β j - βStar j) ≤ ofRat (2 * tol / ρS)) := by
  have hen := pwq_l0_same_supp_energy_le_R P ch lam0 hValid (w := fun _ => 0)
    (fun _ => ⟨Rat.le_refl, Or.inl rfl⟩) hsupp hray hle_opt hgap hmin
  have h0sum : finSumR (fun i : Fin P.n =>
      ofRat (R := R) 0 * sqR (P.matVecR (fun j => β j - βStar j) i)) = 0 := by
    rw [finSumR_congr (g := fun _ => (0 : R)) (fun _ => by rw [ofRat_zero, zero_mul]), finSumR_zero]
  rw [h0sum, zero_add] at hen
  have hridge : ofRat (R := R) ρS * normSqR (fun j => β j - βStar j) ≤
      finSumR (fun j : Fin P.p => ofRat (P.rho j) * sqR (β j - βStar j)) := by
    unfold normSqR; rw [← finSumR_mul_left]; refine finSumR_le fun j => ?_
    dsimp only
    by_cases hz : βStar j = 0
    · rw [hz, (hsupp j).mpr hz]; unfold sqR; grind
    · exact mul_le_mul_of_nonneg_right (ofRat_le (hρS j hz)) (sq_nonneg _)
  have hmul := le_trans hridge hen
  exact ⟨hmul, fun hpos => pr_div_bound_of_mul_le hpos hmul⟩

/-- **Sharp `2 * tol` Unclipped Quadratic-Channel Weighted RSC Recovery (`pwqL0ObjR`, `ρ = 0`
capable, `[ArchimedeanField R]`, `<= std3`):** -/
public theorem pwq_l0_same_supp_weighted_rsc_dist_le_R (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 : RVec P.p) (hValid : PwqValidChannels ch)
    {FeasR : (Fin P.p → R) → Prop} {β βStar : Fin P.p → R} {w : Fin P.n → Rat} {K : Nat}
    {μQuad tol : Rat}
    (hmod : ∀ i : Fin P.n,
      PwqQuadModulusAtR (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i)
        (P.resR βStar i) (P.resR β i) (w i))
    (hrsc : PwqWeightedRscR (R := R) P w K μQuad) (hcard : supportSizeR βStar ≤ K)
    (hsupp : suppEqR β βStar) (hray : SameSuppRayFeas FeasR β βStar)
    (hle_opt : pwqL0ObjR P ch lam0 βStar ≤ pwqL0ObjR P ch lam0 β)
    (hgap : pwqL0ObjR P ch lam0 β - pwqL0ObjR P ch lam0 βStar ≤ ofRat tol)
    (hmin : ∀ z : Fin P.p → R, FeasR z → pwqL0ObjR P ch lam0 βStar ≤ pwqL0ObjR P ch lam0 z) :
    ofRat (R := R) μQuad * normSqR (fun j => β j - βStar j) ≤ ofRat (2 * tol) ∧
    normSqR (fun j => β j - βStar j) ≤ ofRat (2 * tol / μQuad) := by
  classical
  have hen := pwq_l0_same_supp_energy_le_R P ch lam0 hValid hmod hsupp hray hle_opt hgap hmin
  let S : Fin P.p → Bool := fun j => if βStar j = 0 then false else true
  have hS_supp : SupportedOnR S (fun j => β j - βStar j) := fun j hfalse => by
    dsimp only
    have hz : βStar j = 0 := by
      dsimp only [S] at hfalse; by_cases h0 : βStar j = 0
      · exact h0
      · simp [h0] at hfalse
    rw [hz, (hsupp j).mpr hz]; grind
  have hrsc_v := hrsc.2 S hcard (fun j => β j - βStar j) hS_supp
  have hρ_nn : (0 : R) ≤ finSumR (fun j : Fin P.p => ofRat (P.rho j) * sqR (β j - βStar j)) :=
    finSumR_nonneg fun j => mul_nonneg (ofRat_nonneg (P.hrho j)) (sq_nonneg _)
  have hmul : ofRat (R := R) μQuad * normSqR (fun j => β j - βStar j) ≤ ofRat (2 * tol) :=
    le_trans hrsc_v (le_trans (by grind) hen)
  exact ⟨hmul, pr_div_bound_of_mul_le hrsc.1 hmul⟩

/-- **Combined Global Unique-Support + Sharp `2 * tol` Weighted Residual & Ridge Recovery Master
Theorem (`pwqL0ObjR`, `[ArchimedeanField R]`, `<= std3`):** -/
public theorem pwq_l0_topm_unique_opt_recovery_R (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 : RVec P.p) (hValid : PwqValidChannels ch)
    {FeasR : (Fin P.p → R) → Prop} {M : Nat} {pool : TopMPool P.p} {w : Fin P.n → Rat}
    {tol ρS : Rat}
    (cert : TopMRashomonCertR FeasR (pwqL0ObjR P ch lam0) M pool tol)
    (huniq : TopMUniqueSuppHypR (R := R) (pwqL0ObjR P ch lam0) M pool tol)
    {βStar : Fin P.p → R} (hStar : FeasR βStar)
    (hmin : ∀ z : Fin P.p → R, FeasR z → pwqL0ObjR P ch lam0 βStar ≤ pwqL0ObjR P ch lam0 z)
    (hray : SameSuppRayFeas FeasR (fun j => ofRat (pool.beta 0 j)) βStar)
    (hmod : ∀ i : Fin P.n,
      PwqQuadModulusAtR (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i)
        (P.resR βStar i) (P.resR (fun j => ofRat (pool.beta 0 j)) i) (w i))
    (hρS : ∀ j : Fin P.p, pool.beta 0 j ≠ 0 → ρS ≤ P.rho j) :
    let βHat : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
    suppEqR βStar βHat ∧
    finSumR (fun i : Fin P.n => ofRat (w i) * sqR (P.matVecR (fun j => βHat j - βStar j) i)) +
      ofRat ρS * normSqR (fun j => βHat j - βStar j) ≤ ofRat (2 * tol) ∧
    (0 < ρS → normSqR (fun j => βHat j - βStar j) ≤ ofRat (2 * tol / ρS)) := by
  intro βHat
  have hpos0 : 0 < pool.len := by rcases huniq with ⟨h2, _⟩ | ⟨h1, _⟩ <;> omega
  have hle_opt : pwqL0ObjR P ch lam0 βStar ≤ pwqL0ObjR P ch lam0 βHat :=
    hmin βHat (cert.entry_feas 0 hpos0)
  have ⟨_, hsupp, hgap⟩ := topm_unique_support_R cert huniq hStar hle_opt
  have hen := pwq_l0_same_supp_energy_le_R P ch lam0 hValid hmod (pr_suppEqR_symm hsupp) hray
    hle_opt hgap hmin
  have hridge : ofRat (R := R) ρS * normSqR (fun j => βHat j - βStar j) ≤
      finSumR (fun j : Fin P.p => ofRat (P.rho j) * sqR (βHat j - βStar j)) := by
    unfold normSqR; rw [← finSumR_mul_left]; refine finSumR_le fun j => ?_
    dsimp only
    by_cases hz : βStar j = 0
    · have hβ0 : ofRat (R := R) (pool.beta 0 j) = 0 := (hsupp j).mp hz
      dsimp only [βHat]; rw [hz, hβ0]; unfold sqR; grind
    · have h0 : pool.beta 0 j ≠ 0 := fun h => hz ((hsupp j).mpr (by
        dsimp only [βHat]; rw [h, ofRat_zero]))
      exact mul_le_mul_of_nonneg_right (ofRat_le (hρS j h0)) (sq_nonneg _)
  have hcomb := le_trans (add_le_add_left hridge _) hen
  have hw_nn : (0 : R) ≤ finSumR (fun i : Fin P.n =>
      ofRat (w i) * sqR (P.matVecR (fun j => βHat j - βStar j) i)) :=
    finSumR_nonneg fun i => mul_nonneg (ofRat_nonneg (hmod i).1) (sq_nonneg _)
  exact ⟨hsupp, hcomb, fun hpos => pr_div_bound_of_mul_le hpos (le_trans (by grind) hcomb)⟩

/-- **Combined Global Unique-Support + Sharp `2 * tol` Unconditional Tobit/Huber/Expectile Ridge
Recovery Master Theorem (`pwqL0ObjR`, `[ArchimedeanField R]`, `<= std3`):** -/
public theorem pwq_l0_topm_unique_opt_recovery_ridge_R (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 : RVec P.p) (hValid : PwqValidChannels ch)
    {FeasR : (Fin P.p → R) → Prop} {M : Nat} {pool : TopMPool P.p} {tol ρS : Rat}
    (cert : TopMRashomonCertR FeasR (pwqL0ObjR P ch lam0) M pool tol)
    (huniq : TopMUniqueSuppHypR (R := R) (pwqL0ObjR P ch lam0) M pool tol)
    {βStar : Fin P.p → R} (hStar : FeasR βStar)
    (hmin : ∀ z : Fin P.p → R, FeasR z → pwqL0ObjR P ch lam0 βStar ≤ pwqL0ObjR P ch lam0 z)
    (hray : SameSuppRayFeas FeasR (fun j => ofRat (pool.beta 0 j)) βStar)
    (hρS : ∀ j : Fin P.p, pool.beta 0 j ≠ 0 → ρS ≤ P.rho j) :
    let βHat : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
    suppEqR βStar βHat ∧
    ofRat (R := R) ρS * normSqR (fun j => βHat j - βStar j) ≤ ofRat (2 * tol) ∧
    (0 < ρS → normSqR (fun j => βHat j - βStar j) ≤ ofRat (2 * tol / ρS)) := by
  intro βHat
  have h := pwq_l0_topm_unique_opt_recovery_R P ch lam0 hValid (w := fun _ => 0) cert huniq
    hStar hmin hray (fun _ => ⟨Rat.le_refl, Or.inl rfl⟩) hρS
  have h0sum : finSumR (fun i : Fin P.n =>
      ofRat (R := R) 0 * sqR (P.matVecR (fun j => βHat j - βStar j) i)) = 0 := by
    rw [finSumR_congr (g := fun _ => (0 : R)) (fun _ => by rw [ofRat_zero, zero_mul]), finSumR_zero]
  have h2 := h.2.1; rw [h0sum, zero_add] at h2
  exact ⟨h.1, h2, h.2.2⟩

/-- **Combined Global Unique-Support + Sharp `2 * tol` Unclipped Weighted-RSC Recovery Master
Theorem (`pwqL0ObjR`, `ρ = 0` capable, `[ArchimedeanField R]`, `<= std3`):** -/
public theorem pwq_l0_topm_unique_opt_recovery_rsc_R (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 : RVec P.p) (hValid : PwqValidChannels ch)
    {FeasR : (Fin P.p → R) → Prop} {M K : Nat} {pool : TopMPool P.p} {w : Fin P.n → Rat}
    {tol μQuad : Rat}
    (cert : TopMRashomonCertR FeasR (pwqL0ObjR P ch lam0) M pool tol)
    (huniq : TopMUniqueSuppHypR (R := R) (pwqL0ObjR P ch lam0) M pool tol)
    (hrsc : PwqWeightedRscR (R := R) P w K μQuad) (hcard : supportCount (pool.beta 0) ≤ K)
    {βStar : Fin P.p → R} (hStar : FeasR βStar)
    (hmin : ∀ z : Fin P.p → R, FeasR z → pwqL0ObjR P ch lam0 βStar ≤ pwqL0ObjR P ch lam0 z)
    (hray : SameSuppRayFeas FeasR (fun j => ofRat (pool.beta 0 j)) βStar)
    (hmod : ∀ i : Fin P.n,
      PwqQuadModulusAtR (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i)
        (P.resR βStar i) (P.resR (fun j => ofRat (pool.beta 0 j)) i) (w i)) :
    let βHat : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
    suppEqR βStar βHat ∧
    ofRat (R := R) μQuad * normSqR (fun j => βHat j - βStar j) ≤ ofRat (2 * tol) ∧
    normSqR (fun j => βHat j - βStar j) ≤ ofRat (2 * tol / μQuad) := by
  intro βHat
  have hpos0 : 0 < pool.len := by rcases huniq with ⟨h2, _⟩ | ⟨h1, _⟩ <;> omega
  have hle_opt : pwqL0ObjR P ch lam0 βStar ≤ pwqL0ObjR P ch lam0 βHat :=
    hmin βHat (cert.entry_feas 0 hpos0)
  have ⟨_, hsupp, hgap⟩ := topm_unique_support_R cert huniq hStar hle_opt
  have hcardStar : supportSizeR βStar ≤ K := by
    rw [L0BwenProb.supportSizeR_eq_of_suppEq βStar βHat hsupp,
      L0BwenProb.supportSizeR_ofRat (R := R) (pool.beta 0)]
    exact hcard
  have hdist := pwq_l0_same_supp_weighted_rsc_dist_le_R P ch lam0 hValid hmod hrsc hcardStar
    (pr_suppEqR_symm hsupp) hray hle_opt hgap hmin
  exact ⟨hsupp, hdist.1, hdist.2⟩

end
end PwqRecovery

section PwqRecoveryRat

public section

/-- `ℚ` specialization of `pwq_l0_topm_unique_opt_recovery_R`. -/
public theorem pwq_l0_topm_unique_opt_recovery (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 : RVec P.p) (hValid : PwqValidChannels ch)
    {Feas : RVec P.p → Prop} {M : Nat} {pool : TopMPool P.p} {w : Fin P.n → Rat} {tol ρS : Rat}
    (cert : TopMRashomonCertR (R := Rat) Feas (pwqL0Obj P ch lam0) M pool tol)
    (huniq : TopMUniqueSuppHypR (R := Rat) (pwqL0Obj P ch lam0) M pool tol)
    {βStar : RVec P.p} (hStar : Feas βStar)
    (hmin : ∀ z : RVec P.p, Feas z → pwqL0Obj P ch lam0 βStar ≤ pwqL0Obj P ch lam0 z)
    (hray : SameSuppRayFeas (R := Rat) Feas (pool.beta 0) βStar)
    (hmod : ∀ i : Fin P.n,
      PwqQuadModulusAtR (R := Rat) (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i)
        (P.res βStar i) (P.res (pool.beta 0) i) (w i))
    (hρS : ∀ j : Fin P.p, pool.beta 0 j ≠ 0 → ρS ≤ P.rho j) :
    suppEq βStar (pool.beta 0) ∧
    finSum (fun i : Fin P.n => w i * ratSq (P.matVec (vecSub (pool.beta 0) βStar) i)) +
      ρS * normSq (vecSub (pool.beta 0) βStar) ≤ 2 * tol ∧
    (0 < ρS → normSq (vecSub (pool.beta 0) βStar) ≤ 2 * tol / ρS) := by
  have heq : pwqL0ObjR (R := Rat) P ch lam0 = pwqL0Obj P ch lam0 :=
    funext fun β => pwqL0ObjR_ofRat (R := Rat) P ch lam0 β
  have hres : ∀ β i, P.resR (R := Rat) β i = P.res β i := fun β i => P.resR_ofRat (R := Rat) β i
  have h := pwq_l0_topm_unique_opt_recovery_R (R := Rat) P ch lam0 hValid
    (by rw [heq]; exact cert) (by rw [heq]; exact huniq) hStar
    (fun z hz => by rw [heq]; exact hmin z hz) hray
    (fun i => by rw [hres, hres]; exact hmod i) hρS
  rcases h with ⟨hsupp, h1, h2⟩
  dsimp only [ofRat, id] at h1 h2
  have hns : normSqR (R := Rat) (fun j => pool.beta 0 j - βStar j) =
      normSq (vecSub (pool.beta 0) βStar) := (ofRat_normSq (R := Rat) _).symm
  have hw_eq : finSumR (R := Rat) (fun i : Fin P.n =>
      w i * sqR (P.matVecR (R := Rat) (fun j => pool.beta 0 j - βStar j) i)) =
      finSum (fun i : Fin P.n => w i * ratSq (P.matVec (vecSub (pool.beta 0) βStar) i)) := by
    have hmv : ∀ i, P.matVecR (R := Rat) (fun j => pool.beta 0 j - βStar j) i =
        P.matVec (vecSub (pool.beta 0) βStar) i := fun i => by
      unfold UnifiedProb.matVecR UnifiedProb.matVec vecSub; exact (ofRat_finSum (R := Rat) _).symm
    exact (finSumR_congr fun i => by rw [hmv i]; rfl).trans (ofRat_finSum (R := Rat) _).symm
  exact ⟨hsupp, by rwa [hw_eq, hns] at h1, fun hp => by have h2' := h2 hp; rwa [hns] at h2'⟩

/-- `ℚ` specialization of `pwq_l0_topm_unique_opt_recovery_ridge_R`. -/
public theorem pwq_l0_topm_unique_opt_recovery_ridge (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 : RVec P.p) (hValid : PwqValidChannels ch)
    {Feas : RVec P.p → Prop} {M : Nat} {pool : TopMPool P.p} {tol ρS : Rat}
    (cert : TopMRashomonCertR (R := Rat) Feas (pwqL0Obj P ch lam0) M pool tol)
    (huniq : TopMUniqueSuppHypR (R := Rat) (pwqL0Obj P ch lam0) M pool tol)
    {βStar : RVec P.p} (hStar : Feas βStar)
    (hmin : ∀ z : RVec P.p, Feas z → pwqL0Obj P ch lam0 βStar ≤ pwqL0Obj P ch lam0 z)
    (hray : SameSuppRayFeas (R := Rat) Feas (pool.beta 0) βStar)
    (hρS : ∀ j : Fin P.p, pool.beta 0 j ≠ 0 → ρS ≤ P.rho j) :
    suppEq βStar (pool.beta 0) ∧
    ρS * normSq (vecSub (pool.beta 0) βStar) ≤ 2 * tol ∧
    (0 < ρS → normSq (vecSub (pool.beta 0) βStar) ≤ 2 * tol / ρS) := by
  have h := pwq_l0_topm_unique_opt_recovery P ch lam0 hValid (w := fun _ => 0) cert huniq
    hStar hmin hray (fun _ => ⟨Rat.le_refl, Or.inl rfl⟩) hρS
  have h0sum : finSum (fun i : Fin P.n =>
      (0 : Rat) * ratSq (P.matVec (vecSub (pool.beta 0) βStar) i)) = 0 := by
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => Rat.zero_mul _), finSum_zero]
  have h2 := h.2.1; rw [h0sum, Rat.zero_add] at h2
  exact ⟨h.1, h2, h.2.2⟩

/-- `ℚ` specialization of `pwq_l0_topm_unique_opt_recovery_rsc_R`. -/
public theorem pwq_l0_topm_unique_opt_recovery_rsc (P : UnifiedProb) (ch : PwqChannels P.n)
    (lam0 : RVec P.p) (hValid : PwqValidChannels ch)
    {Feas : RVec P.p → Prop} {M K : Nat} {pool : TopMPool P.p} {w : Fin P.n → Rat}
    {tol μQuad : Rat}
    (cert : TopMRashomonCertR (R := Rat) Feas (pwqL0Obj P ch lam0) M pool tol)
    (huniq : TopMUniqueSuppHypR (R := Rat) (pwqL0Obj P ch lam0) M pool tol)
    (hrsc : PwqWeightedRscR (R := Rat) P w K μQuad) (hcard : supportCount (pool.beta 0) ≤ K)
    {βStar : RVec P.p} (hStar : Feas βStar)
    (hmin : ∀ z : RVec P.p, Feas z → pwqL0Obj P ch lam0 βStar ≤ pwqL0Obj P ch lam0 z)
    (hray : SameSuppRayFeas (R := Rat) Feas (pool.beta 0) βStar)
    (hmod : ∀ i : Fin P.n,
      PwqQuadModulusAtR (R := Rat) (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i)
        (P.res βStar i) (P.res (pool.beta 0) i) (w i)) :
    suppEq βStar (pool.beta 0) ∧
    μQuad * normSq (vecSub (pool.beta 0) βStar) ≤ 2 * tol ∧
    normSq (vecSub (pool.beta 0) βStar) ≤ 2 * tol / μQuad := by
  have heq : pwqL0ObjR (R := Rat) P ch lam0 = pwqL0Obj P ch lam0 :=
    funext fun β => pwqL0ObjR_ofRat (R := Rat) P ch lam0 β
  have hres : ∀ β i, P.resR (R := Rat) β i = P.res β i := fun β i => P.resR_ofRat (R := Rat) β i
  have h := pwq_l0_topm_unique_opt_recovery_rsc_R (R := Rat) P ch lam0 hValid
    (by rw [heq]; exact cert) (by rw [heq]; exact huniq) hrsc hcard hStar
    (fun z hz => by rw [heq]; exact hmin z hz) hray
    (fun i => by rw [hres, hres]; exact hmod i)
  rcases h with ⟨hsupp, h1, h2⟩
  dsimp only [ofRat, id] at h1 h2
  have hns : normSqR (R := Rat) (fun j => pool.beta 0 j - βStar j) =
      normSq (vecSub (pool.beta 0) βStar) := (ofRat_normSq (R := Rat) _).symm
  exact ⟨hsupp, by rwa [hns] at h1, by rwa [hns] at h2⟩

end
end PwqRecoveryRat

/-! ## 3. Strict `<= std3` Compile-Time Axiom Guards -/

#assert_std3 pwqPointLossR_biconj_attained
#assert_std3 pwqPointLossR_convex
#assert_std3 pwqPointLossR_strongly_convex_pos
#assert_std3 pwqPointLossR_strongly_convex_neg
#assert_std3 pwqPointLossR_strongly_convex_unclipped
#assert_std3 pwqQuadModulusAtR_of_unrestricted
#assert_std3 pwqPointLossR_strongly_convex_modulus
#assert_std3 pwqPointLossR_lip
#assert_std3 pwq_topm_rashomon_cert_R
#assert_std3 pwq_topm_min_effect_rashomon_cert_R
#assert_std3 pwq_l0_same_supp_convex_growth_R
#assert_std3 pwq_l0_same_supp_energy_le_R
#assert_std3 pwq_l0_same_supp_ridge_dist_le_R
#assert_std3 pwq_l0_same_supp_weighted_rsc_dist_le_R
#assert_std3 pwq_l0_topm_unique_opt_recovery_R
#assert_std3 pwq_l0_topm_unique_opt_recovery_ridge_R
#assert_std3 pwq_l0_topm_unique_opt_recovery_rsc_R
#assert_std3 pwq_l0_topm_unique_opt_recovery
#assert_std3 pwq_l0_topm_unique_opt_recovery_ridge
#assert_std3 pwq_l0_topm_unique_opt_recovery_rsc

end LeanQbe.T.Examples.NumOpt.Spec
