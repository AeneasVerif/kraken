/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0PwqDuality
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0.PwqChecker.ArchimedeanLift`: Universal `ℚ^p → R^p` `PWC1` Lift

Lifts rational piecewise-quadratic `PWC1` Best-`M` Rashomon and `M = 1` global optimality
certificates (supporting asymmetric expectile, rail-clipped Tobit, and Huber-capped losses with
arbitrary `Option Rat` box bounds including nonnegative `[0, +∞)^p`, `EXACT_K`, `COMP_DISTINCT`,
`MIN_EFFECT`, and `PWQ_OBBT`, with **ZERO** `hlo`/`hhi`/`hcurv` restrictions) directly on
`UnifiedProb` / `PwqChannels` from `ℚ^p` to **every** `[ArchimedeanField R]` (`<= std3`).
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ArchimedeanLift

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs

@[expose] public section

/-- Real-valued (`[ArchimedeanField R]`) Nat-indexed `COMP_DISTINCT` constraint (`compId`). -/
def PwqCompDisjointFeasR {p : Nat} {R : Type u} [ArchimedeanField R]
    (compId : Fin p → Nat) (β : Fin p → R) : Prop :=
  ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → compId j₁ = compId j₂ → β j₁ = 0 ∨ β j₂ = 0

/-- Universal `[ArchimedeanField R]` `PWC1` primal feasibility directly on `UnifiedProb`
(covers finite boxes, nonnegative half-lines `[0, +∞)^p`, unconstrained `(-∞, +∞)^p`,
AND zero-curvature columns with ZERO `hlo`/`hhi`/`hcurv` restrictions). -/
def PwqFeasR {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (flags : BitVec 64) (K : Nat) (dmin : Rat)
    (compId : Fin P.p → Nat) (β : Fin P.p → R) : Prop :=
  P.BoxFeasR β ∧
  CardFeasR (pwq1CardMode flags K) β ∧
  (pwq1HasMinEff flags = true → MinEffectFeasR dmin β) ∧
  (pwq1HasCompDist flags = true → PwqCompDisjointFeasR compId β)

end

/-! ## 0. Private Pure-Kernel Ordered-Field Micro-Kit -/

private local instance {R : Type u} [ArchimedeanField R] :
    Std.Associative (α := R) (· + ·) := ⟨ArchimedeanField.add_assoc⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Commutative (α := R) (· + ·) := ⟨ArchimedeanField.add_comm⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Associative (α := R) (· * ·) := ⟨ArchimedeanField.mul_assoc⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Commutative (α := R) (· * ·) := ⟨ArchimedeanField.mul_comm⟩

section MicroKit

variable {R : Type u} [ArchimedeanField R]

private theorem r_sub_le_swap {a b c : Rat} (h : a - b ≤ c) : a - c ≤ b := by
  rw [Rat.sub_right_le_iff_le_add] at h ⊢; rwa [Rat.add_comm]

private theorem r_sub_le_trans {a b c t : Rat} (hab : a ≤ b) (h : b - c ≤ t) : a - c ≤ t := by
  refine Rat.le_trans ?_ h
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact Rat.add_le_add_right.mpr hab

private theorem af_neg_zero : -(0 : R) = 0 :=
  add_left_cancel (c := (0 : R)) (by rw [add_neg_cancel, add_zero])

private theorem af_neg_neg (a : R) : -(-a) = a :=
  add_left_cancel (c := -a) (by rw [add_neg_cancel, neg_add_cancel])

private theorem af_neg_add (a b : R) : -(a + b) = -a + -b :=
  add_left_cancel (c := a + b) (by
    rw [add_neg_cancel, show (a + b) + (-a + -b) = (a + -a) + (b + -b) by ac_rfl,
      add_neg_cancel, add_neg_cancel, add_zero])

private theorem af_sub_self (a : R) : a - a = 0 := by rw [sub_eq_add_neg, add_neg_cancel]

private theorem af_sub_add_cancel (a b : R) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

private theorem af_sub_sub_same (a b c : R) : (a - c) - (b - c) = a - b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, af_neg_add, af_neg_neg,
    show (a + -c) + (-b + c) = (a + -b) + (-c + c) by ac_rfl,
    neg_add_cancel, add_zero, ← sub_eq_add_neg]

private theorem af_sub_sub_sub_same (y a b : R) : (y - a) - (y - b) = -(a - b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, af_neg_add, af_neg_neg,
    show (y + -a) + (-y + b) = (y + -y) + (-a + b) by ac_rfl,
    add_neg_cancel, zero_add, sub_eq_add_neg, af_neg_add, af_neg_neg]

private theorem af_add_sub_add_right (a b c : R) : (a + c) - (b + c) = a - b := by
  rw [sub_eq_add_neg, af_neg_add,
    show (a + c) + (-b + -c) = (a + -b) + (c + -c) by ac_rfl,
    add_neg_cancel, add_zero, ← sub_eq_add_neg]

private theorem af_mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

private theorem af_sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

private theorem af_two_mul (a : R) : ofRat 2 * a = a + a := by
  have h2q : (2 : Rat) = 1 + 1 := by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
  rw [h2q, ofRat_add, right_distrib, one_mul]

private theorem af_half_two : ofRat (R := R) (1 / 2) * ofRat 2 = ofRat 1 := by
  rw [← ofRat_mul]
  exact congrArg ofRat (by rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 (by decide)])

private theorem af_sq_neg (a : R) : sqR (-a) = sqR a := by
  unfold sqR; rw [neg_mul, mul_neg, af_neg_neg]

private theorem af_sqR_sub (a b : R) : sqR b - sqR a = (b - a) * (b + a) := by
  unfold sqR
  rw [af_sub_mul, left_distrib, left_distrib, mul_comm a b]
  simp only [sub_eq_add_neg, af_neg_add]
  rw [show (b * b + b * a) + (-(b * a) + -(a * a)) = b * b + (b * a + -(b * a)) + -(a * a) by
        ac_rfl,
      add_neg_cancel, add_zero]

private theorem af_not_le {a b : R} (h : a < b) : ¬(b ≤ a) := (lt_iff_le_not_le.mp h).2

private theorem af_lt_of_not_le {a b : R} (h : ¬(b ≤ a)) : a < b :=
  lt_iff_le_not_le.mpr ⟨(le_total a b).resolve_right h, h⟩

private theorem af_lt_of_le_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  af_lt_of_not_le fun h => af_not_le h2 (le_trans h h1)

private theorem af_lt_of_lt_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  af_lt_of_not_le fun h => af_not_le h1 (le_trans h2 h)

private theorem af_add_le {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

private theorem af_an {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := af_add_le ha hb; rwa [add_zero] at h

private theorem af_add_lt_r {a b : R} (h : a < b) (c : R) : a + c < b + c :=
  af_lt_of_not_le fun hle => af_not_le h (le_of_add_le_add_right hle)

private theorem af_lt_add_pos_r (a : R) {b : R} (hb : 0 < b) : a < a + b := by
  have h := af_add_lt_r hb a; rwa [zero_add, add_comm] at h

private theorem af_add_pos_nn_pos {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b :=
  af_lt_of_le_lt ha (af_lt_add_pos_r a hb)

private theorem af_neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right (add_le_add_left h (-a)) (-b)
  rwa [neg_add_cancel, zero_add, show -a + b + -b = -a + (b + -b) by ac_rfl,
    add_neg_cancel, add_zero] at h1

private theorem af_neg_nn {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := af_neg_le_neg h; rwa [af_neg_zero] at h1

private theorem af_sub_le {a b c d : R} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact af_add_le h1 (af_neg_le_neg h2)

private theorem af_sub_nn {a b : R} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := af_sub_le h (le_refl b); rwa [af_sub_self] at h1

private theorem af_sub_le_swap {a b c : R} (h : a - b ≤ c) : a - c ≤ b := by
  have h1 := add_le_add_right h b; rw [af_sub_add_cancel] at h1
  have h2 := add_le_add_right h1 (-c)
  rwa [← sub_eq_add_neg, add_comm c b, add_assoc, add_neg_cancel, add_zero] at h2

private theorem af_lt_add_of_le_of_absR_sub_lt {b a x ε : R}
    (hbd : b ≤ a) (hnear : absR (a - x) < ε) : b < x + ε := by
  have h1 : a - x < ε := af_lt_of_le_lt (le_absR (a - x)) hnear
  have h2 := af_add_lt_r h1 x
  rw [af_sub_add_cancel, add_comm ε x] at h2
  exact af_lt_of_le_lt hbd h2

private theorem lip_strict_lt_eps {C1 C2 ε : R} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hε : 0 < ε) :
    let δ := minR (ofRat 1) (ε / (C1 + C2 + ofRat 1))
    0 < δ ∧ δ ≤ ofRat 1 ∧ (C1 + C2) * δ < ε := by
  let L := C1 + C2 + ofRat 1
  have hL_pos : 0 < L := af_add_pos_nn_pos (af_an hC1 hC2) zero_lt_one
  let δ := minR (ofRat 1) (ε / L)
  have hδ_pos : 0 < δ := lt_minR zero_lt_one (div_pos hε hL_pos)
  have hLδ : δ * L ≤ ε := (le_div_iff hL_pos).mp (minR_le_right _ _)
  have hstrict : (C1 + C2) * δ < L * δ :=
    mul_lt_mul_of_pos_right (af_lt_add_pos_r (C1 + C2) zero_lt_one) hδ_pos
  exact ⟨hδ_pos, minR_le_left _ _, af_lt_of_lt_le hstrict (by rw [mul_comm]; exact hLδ)⟩

end MicroKit

/-! ## 1. `PwqFeasR` Bridge, Local Lipschitz Continuity of `pwqPointLossR` & `pwqL0ObjR` -/

section ContinuityAndApprox

variable {R : Type u} [ArchimedeanField R]

/-- Exact `ofRat` agreement between rational `PwqFeas` and universal `[ArchimedeanField R]`
`PwqFeasR`. -/
public theorem pwqFeasR_ofRat_iff (P : UnifiedProb) (flags : BitVec 64) (K : Nat) (dmin : Rat)
    (compId : Fin P.p → Nat) (β : RVec P.p) :
    PwqFeasR (R := R) P flags K dmin compId (fun j => ofRat (β j)) ↔
      PwqFeas P flags K dmin compId β := by
  unfold PwqFeasR PwqFeas PwqCompDisjointFeasR PwqCompDisjointFeasNat
  rw [P.boxFeasR_ofRat_iff, L0BwenProb.cardFeasR_ofRat_iff, L0BwenProb.minEffectFeasR_ofRat_iff]
  simp only [ofRat_eq_zero_iff]

private theorem pwqHalfLossR_sub_le {w : Rat} {cap : Option Rat} {u₁ u₂ M : R}
    (hw : 0 ≤ w) (hcap : match cap with | none => True | some d => 0 ≤ d)
    (hu₁ : 0 ≤ u₁) (hle : u₁ ≤ u₂) (hM : u₂ ≤ M) :
    pwqHalfLossR w cap u₂ - pwqHalfLossR w cap u₁ ≤ ofRat w * M * (u₂ - u₁) := by
  classical
  have hu₂ : 0 ≤ u₂ := le_trans hu₁ hle
  have hdu : 0 ≤ u₂ - u₁ := af_sub_nn hle
  by_cases hw0 : w = 0
  · subst hw0; unfold pwqHalfLossR
    simp only [↓reduceIte, ofRat_zero, zero_mul, af_sub_self, le_refl]
  · have hquad_diff : ofRat (1 / 2) * ofRat w * sqR u₂ - ofRat (1 / 2) * ofRat w * sqR u₁ ≤
        ofRat w * M * (u₂ - u₁) := by
      rw [← af_mul_sub, af_sqR_sub]
      have hsum : u₂ + u₁ ≤ ofRat 2 * M := by
        rw [af_two_mul]; exact af_add_le hM (le_trans hle hM)
      have hprod := mul_le_mul_of_nonneg_left hsum hdu
      have hmul := mul_le_mul_of_nonneg_left hprod
        (mul_nonneg (le_of_lt (ofRat_half_pos (R := R))) (ofRat_nonneg hw))
      have hrhs : ofRat (1 / 2) * ofRat w * ((u₂ - u₁) * (ofRat 2 * M)) =
          ofRat w * M * (u₂ - u₁) := by
        rw [show ofRat (1 / 2) * ofRat w * ((u₂ - u₁) * (ofRat 2 * M)) =
            (ofRat (1 / 2) * ofRat 2) * (ofRat w * M * (u₂ - u₁)) by ac_rfl,
          af_half_two, one_mul]
      rwa [hrhs] at hmul
    cases cap with
    | none => unfold pwqHalfLossR; simp only [hw0, ↓reduceIte]; exact hquad_diff
    | some d =>
      by_cases h1 : ofRat (R := R) w * u₁ ≤ ofRat d
      · by_cases h2 : ofRat (R := R) w * u₂ ≤ ofRat d
        · unfold pwqHalfLossR; simp only [hw0, h1, h2, ↓reduceIte]; exact hquad_diff
        · have hv' : PwqChannelValid w 0 (some 0) (some d) :=
            ⟨hw, Rat.le_refl, Rat.le_refl, hcap, fun h => absurd h hw0, fun _ => rfl⟩
          have hle2 := pwqPointLossR_le_half_quad (R := R) hv' u₂
          unfold pwqPointLossR at hle2; simp only [hu₂, ↓reduceIte] at hle2
          have heq1 : pwqHalfLossR w (some d) u₁ = ofRat (1 / 2) * ofRat w * sqR u₁ := by
            unfold pwqHalfLossR; simp only [hw0, h1, ↓reduceIte]
          rw [heq1]; exact le_trans (af_sub_le hle2 (le_refl _)) hquad_diff
      · have h2 : ¬(ofRat (R := R) w * u₂ ≤ ofRat d) := fun hle2 =>
          h1 (le_trans (mul_le_mul_of_nonneg_left hle (ofRat_nonneg hw)) hle2)
        unfold pwqHalfLossR; simp only [hw0, h1, h2, ↓reduceIte]
        rw [af_sub_sub_same, ← af_mul_sub]
        have hd_le : ofRat (R := R) d ≤ ofRat w * M :=
          le_trans (le_of_lt (af_lt_of_not_le h1))
            (mul_le_mul_of_nonneg_left (le_trans hle hM) (ofRat_nonneg hw))
        exact mul_le_mul_of_nonneg_right hd_le hdu

private theorem pwqPointLossR_lip_cross {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {r₁ r₂ M : R}
    (hr₁ : ¬((0 : R) ≤ r₁)) (hr₂ : (0 : R) ≤ r₂) (h₁ : absR r₁ ≤ M) (h₂ : absR r₂ ≤ M) :
    absR (pwqPointLossR wp wn dLo dHi r₂ - pwqPointLossR wp wn dLo dHi r₁) ≤
      ofRat (max wp wn) * M * absR (r₂ - r₁) := by
  classical
  have hr₁_le : r₁ ≤ 0 := le_of_lt (af_lt_of_not_le hr₁)
  have hnr₁_nn : 0 ≤ -r₁ := af_neg_nn hr₁_le
  have hr₂_M : r₂ ≤ M := by rwa [absR_of_nonneg hr₂] at h₂
  have hnr₁_M : -r₁ ≤ M := by rwa [absR_of_nonpos hr₁_le] at h₁
  have hW_nn : (0 : R) ≤ ofRat (max wp wn) :=
    ofRat_nonneg (Rat.le_trans hv.1 (L0BwenProb.rat_max_ge_left wp wn))
  have hhalf_le1 : ofRat (R := R) (1 / 2) ≤ ofRat 1 := by
    have h2h : ofRat (R := R) (1 / 2) + ofRat (1 / 2) = ofRat 1 := by
      rw [← af_two_mul, mul_comm, af_half_two]
    rw [← h2h]
    have h := add_le_add_left (le_of_lt (ofRat_half_pos (R := R))) (ofRat (1 / 2))
    rwa [add_zero] at h
  have hf₂ : pwqPointLossR wp wn dLo dHi r₂ ≤ ofRat (max wp wn) * M * r₂ := by
    have hq := pwqPointLossR_le_half_quad (R := R) hv r₂
    simp only [hr₂, ↓reduceIte] at hq
    have hw1 : ofRat (1 / 2) * ofRat wp ≤ ofRat (R := R) (max wp wn) :=
      le_trans (by have h := mul_le_mul_of_nonneg_right hhalf_le1 (ofRat_nonneg hv.1)
                   rwa [one_mul] at h)
        (ofRat_le (L0BwenProb.rat_max_ge_left wp wn))
    have hsq : sqR r₂ ≤ M * r₂ := mul_le_mul_of_nonneg_right hr₂_M hr₂
    exact le_trans hq (le_trans (mul_le_mul_of_nonneg_right hw1 (sq_nonneg r₂))
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq hW_nn))
  have hf₁ : pwqPointLossR wp wn dLo dHi r₁ ≤ ofRat (max wp wn) * M * (-r₁) := by
    have hq := pwqPointLossR_le_half_quad (R := R) hv r₁
    simp only [hr₁, ↓reduceIte] at hq
    have hw1 : ofRat (1 / 2) * ofRat wn ≤ ofRat (R := R) (max wp wn) :=
      le_trans (by have h := mul_le_mul_of_nonneg_right hhalf_le1 (ofRat_nonneg hv.2.1)
                   rwa [one_mul] at h)
        (ofRat_le (L0BwenProb.rat_max_ge_right wp wn))
    have hsq : sqR r₁ ≤ M * (-r₁) := by
      rw [← af_sq_neg r₁]; exact mul_le_mul_of_nonneg_right hnr₁_M hnr₁_nn
    exact le_trans hq (le_trans (mul_le_mul_of_nonneg_right hw1 (sq_nonneg r₁))
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq hW_nn))
  have habs_le : absR (pwqPointLossR wp wn dLo dHi r₂ - pwqPointLossR wp wn dLo dHi r₁) ≤
      pwqPointLossR wp wn dLo dHi r₂ + pwqPointLossR wp wn dLo dHi r₁ := by
    rw [sub_eq_add_neg]; refine le_trans (absR_triangle _ _) ?_
    rw [absR_neg, absR_of_nonneg (pwqPointLossR_nonneg hv r₂),
      absR_of_nonneg (pwqPointLossR_nonneg hv r₁)]
    exact le_refl _
  have hsum : ofRat (max wp wn) * M * r₂ + ofRat (max wp wn) * M * (-r₁) =
      ofRat (max wp wn) * M * absR (r₂ - r₁) := by
    rw [← left_distrib, ← sub_eq_add_neg, absR_of_nonneg (af_sub_nn (le_trans hr₁_le hr₂))]
  exact le_trans habs_le (hsum ▸ af_add_le hf₂ hf₁)

/-- **Local Lipschitz Bound for `pwqPointLossR` over EVERY `[ArchimedeanField R]` (`<= std3`):**
On any bounded interval `[-M, M]`, `pwqPointLossR wp wn dLo dHi` is `(max wp wn) * M`-Lipschitz. -/
public theorem pwqPointLossR_lip_bound {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) {r₁ r₂ M : R}
    (h₁ : absR r₁ ≤ M) (h₂ : absR r₂ ≤ M) :
    absR (pwqPointLossR wp wn dLo dHi r₂ - pwqPointLossR wp wn dLo dHi r₁) ≤
      ofRat (max wp wn) * M * absR (r₂ - r₁) := by
  classical
  have hM_nn : 0 ≤ M := le_trans (absR_nonneg r₁) h₁
  have hwp_W : ofRat (R := R) wp ≤ ofRat (max wp wn) :=
    ofRat_le (L0BwenProb.rat_max_ge_left wp wn)
  have hwn_W : ofRat (R := R) wn ≤ ofRat (max wp wn) :=
    ofRat_le (L0BwenProb.rat_max_ge_right wp wn)
  have hcap_lo : match dLo.map (- ·) with | none => True | some d => 0 ≤ d := by
    cases hd : dLo with
    | none => trivial
    | some dl =>
      have hdl := hv.2.2.1; rw [hd] at hdl
      have h := Rat.neg_le_neg hdl; rwa [Rat.neg_zero] at h
  have hpos_ord : ∀ {a b : R}, 0 ≤ a → a ≤ b → b ≤ M →
      absR (pwqPointLossR wp wn dLo dHi b - pwqPointLossR wp wn dLo dHi a) ≤
        ofRat (max wp wn) * M * absR (b - a) := fun {a b} ha hab hbM => by
    have hb : 0 ≤ b := le_trans ha hab
    rw [absR_of_nonneg (af_sub_nn (pwqPointLossR_mono_nonneg hv ha hab)),
      absR_of_nonneg (af_sub_nn hab)]
    unfold pwqPointLossR; simp only [ha, hb, ↓reduceIte]
    refine le_trans (pwqHalfLossR_sub_le hv.1 hv.2.2.2.1 ha hab hbM) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwp_W hM_nn) (af_sub_nn hab)
  have hneg_ord : ∀ {a b : R}, a ≤ b → ¬((0 : R) ≤ b) → -a ≤ M →
      absR (pwqPointLossR wp wn dLo dHi b - pwqPointLossR wp wn dLo dHi a) ≤
        ofRat (max wp wn) * M * absR (b - a) := fun {a b} hab hnb hnaM => by
    have hb_le : b ≤ 0 := le_of_lt (af_lt_of_not_le hnb)
    have hna : ¬((0 : R) ≤ a) := fun ha0 => hnb (le_trans ha0 hab)
    rw [absR_sub (pwqPointLossR wp wn dLo dHi b),
      absR_of_nonneg (af_sub_nn (pwqPointLossR_anti_nonpos hv hab hb_le)),
      absR_of_nonneg (af_sub_nn hab)]
    unfold pwqPointLossR; simp only [hna, hnb, ↓reduceIte]
    have hstep := pwqHalfLossR_sub_le hv.2.1 hcap_lo (af_neg_nn hb_le) (af_neg_le_neg hab) hnaM
    have hdiff_eq : -a - -b = b - a := by
      rw [sub_eq_add_neg, af_neg_neg, add_comm, ← sub_eq_add_neg]
    rw [hdiff_eq] at hstep
    exact le_trans hstep
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwn_W hM_nn) (af_sub_nn hab))
  by_cases hr₁ : (0 : R) ≤ r₁
  · by_cases hr₂ : (0 : R) ≤ r₂
    · rcases le_total r₁ r₂ with hle | hle
      · exact hpos_ord hr₁ hle (by rwa [absR_of_nonneg hr₂] at h₂)
      · rw [absR_sub (pwqPointLossR _ _ _ _ r₂), absR_sub r₂ r₁]
        exact hpos_ord hr₂ hle (by rwa [absR_of_nonneg hr₁] at h₁)
    · rw [absR_sub (pwqPointLossR _ _ _ _ r₂), absR_sub r₂ r₁]
      exact pwqPointLossR_lip_cross hv hr₂ hr₁ h₂ h₁
  · by_cases hr₂ : (0 : R) ≤ r₂
    · exact pwqPointLossR_lip_cross hv hr₁ hr₂ h₁ h₂
    · rcases le_total r₁ r₂ with hle | hle
      · exact hneg_ord hle hr₂ (by rwa [absR_of_nonpos (le_of_lt (af_lt_of_not_le hr₁))] at h₁)
      · rw [absR_sub (pwqPointLossR _ _ _ _ r₂), absR_sub r₂ r₁]
        exact hneg_ord hle hr₁ (by rwa [absR_of_nonpos (le_of_lt (af_lt_of_not_le hr₂))] at h₂)

/-- **Local Continuity of `pwqPointLossR` over EVERY `[ArchimedeanField R]` (`<= std3`):** -/
public theorem pwqPointLossR_continuous {wp wn : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (r : R) {ε : R} (hε : 0 < ε) :
    ∃ δ : R, 0 < δ ∧
      ∀ r' : R, absR (r' - r) < δ →
        absR (pwqPointLossR wp wn dLo dHi r' - pwqPointLossR wp wn dLo dHi r) < ε := by
  let M : R := absR r + ofRat 1
  let L : R := ofRat (max wp wn) * M
  have hM_nn : 0 ≤ M := af_an (absR_nonneg r) (le_of_lt zero_lt_one)
  have hL_nn : 0 ≤ L := mul_nonneg
    (ofRat_nonneg (Rat.le_trans hv.1 (L0BwenProb.rat_max_ge_left wp wn))) hM_nn
  have ⟨hδ_pos, hδ1, hLδ⟩ := lip_strict_lt_eps hL_nn (le_refl (0 : R)) hε
  rw [add_zero] at hδ_pos hδ1 hLδ
  refine ⟨minR (ofRat 1) (ε / (L + ofRat 1)), hδ_pos, fun r' hr' => ?_⟩
  let δ := minR (ofRat 1) (ε / (L + ofRat 1))
  have hr'_le : absR (r' - r) ≤ δ := le_of_lt hr'
  have hr_M : absR r ≤ M := by
    have h := add_le_add_left (le_of_lt (zero_lt_one (R := R))) (absR r)
    rwa [add_zero] at h
  have hr'_M : absR r' ≤ M := by
    have htri := absR_triangle (r' - r) r
    rw [af_sub_add_cancel, add_comm] at htri
    exact le_trans htri (add_le_add_left (le_trans hr'_le hδ1) (absR r))
  have hlip := pwqPointLossR_lip_bound hv hr_M hr'_M
  exact af_lt_of_le_lt (le_trans hlip (mul_le_mul_of_nonneg_left hr'_le hL_nn)) hLδ

private theorem pwqDataFit_lip_bound (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (β : Fin P.p → R) :
    ∃ C : R, 0 ≤ C ∧
      ∀ (γ : Fin P.p → R) (δ : R), 0 ≤ δ → δ ≤ ofRat 1 →
        (∀ j : Fin P.p, absR (γ j - β j) ≤ δ) →
        absR (pwqDataFitR ch (P.resR γ) - pwqDataFitR ch (P.resR β)) ≤ C * δ := by
  let rowL1 : Fin P.n → R := fun i => finSumR (fun j => absR (ofRat (R := R) (P.X i j)))
  let M : Fin P.n → R := fun i => absR (P.resR β i) + rowL1 i
  let C : R := finSumR fun i : Fin P.n =>
    ofRat (max (ch.wPos i) (ch.wNeg i)) * M i * rowL1 i
  have hrow_nn : ∀ i, 0 ≤ rowL1 i := fun i => finSumR_nonneg fun j => absR_nonneg _
  have hM_nn : ∀ i, 0 ≤ M i := fun i => af_an (absR_nonneg _) (hrow_nn i)
  have hW_nn : ∀ i, (0 : R) ≤ ofRat (max (ch.wPos i) (ch.wNeg i)) := fun i =>
    ofRat_nonneg (Rat.le_trans (hValid i).1 (L0BwenProb.rat_max_ge_left _ _))
  have hC_nn : 0 ≤ C := finSumR_nonneg fun i =>
    mul_nonneg (mul_nonneg (hW_nn i) (hM_nn i)) (hrow_nn i)
  refine ⟨C, hC_nn, fun γ δ hδ0 hδ1 hclose => ?_⟩
  have hdiff_i : ∀ i : Fin P.n, absR (P.resR γ i - P.resR β i) ≤ rowL1 i * δ := fun i => by
    have hsub : P.resR γ i - P.resR β i =
        -finSumR (fun j => ofRat (P.X i j) * (γ j - β j)) := by
      unfold UnifiedProb.resR UnifiedProb.matVecR
      have hfs : finSumR (fun j => ofRat (P.X i j) * γ j) -
          finSumR (fun j => ofRat (P.X i j) * β j) =
          finSumR (fun j => ofRat (P.X i j) * (γ j - β j)) := by
        rw [← finSumR_sub]; exact finSumR_congr fun j => (af_mul_sub _ _ _).symm
      rw [← hfs]; exact af_sub_sub_sub_same _ _ _
    rw [hsub, absR_neg]; refine le_trans (finSumR_absR_le _) ?_
    have hterm : finSumR (fun j => absR (ofRat (P.X i j) * (γ j - β j))) ≤
        finSumR (fun j => δ * absR (ofRat (P.X i j))) :=
      finSumR_le fun j => by
        rw [absR_mul, mul_comm δ]
        exact mul_le_mul_of_nonneg_left (hclose j) (absR_nonneg (ofRat (P.X i j)))
    rw [finSumR_mul_left, mul_comm δ] at hterm; exact hterm
  have hterm_i : ∀ i : Fin P.n,
      absR (pwqPointLossR (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i) (P.resR γ i) -
            pwqPointLossR (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i) (P.resR β i)) ≤
        (ofRat (max (ch.wPos i) (ch.wNeg i)) * M i * rowL1 i) * δ := fun i => by
    have hrβ_M : absR (P.resR β i) ≤ M i := by
      have h := add_le_add_left (hrow_nn i) (absR (P.resR β i)); rwa [add_zero] at h
    have hrγ_M : absR (P.resR γ i) ≤ M i := by
      have htri := absR_triangle (P.resR γ i - P.resR β i) (P.resR β i)
      rw [af_sub_add_cancel, add_comm] at htri
      have hd1 : absR (P.resR γ i - P.resR β i) ≤ rowL1 i := by
        have hm := mul_le_mul_of_nonneg_left hδ1 (hrow_nn i); rw [mul_one] at hm
        exact le_trans (hdiff_i i) hm
      exact le_trans htri (add_le_add_left hd1 _)
    have hlip := pwqPointLossR_lip_bound (hValid i) hrβ_M hrγ_M
    have hmul := mul_le_mul_of_nonneg_left (hdiff_i i) (mul_nonneg (hW_nn i) (hM_nn i))
    rw [← mul_assoc] at hmul
    exact le_trans hlip hmul
  unfold pwqDataFitR; rw [← finSumR_sub]
  have hs := le_trans (finSumR_absR_le _) (finSumR_le hterm_i)
  have hr : finSumR (fun i : Fin P.n =>
      (ofRat (max (ch.wPos i) (ch.wNeg i)) * M i * rowL1 i) * δ) = C * δ := by
    dsimp only [C]; rw [mul_comm C δ, ← finSumR_mul_left]
    exact finSumR_congr fun _ => mul_comm _ δ
  rwa [hr] at hs

private theorem penCoord_lip_bound (lp ln ρ : Rat) (hρ : 0 ≤ ρ) (x : R) :
    ∀ (y δ : R), 0 ≤ δ → δ ≤ ofRat 1 → absR (y - x) ≤ δ →
      absR ((ofRat lp * posPartR y + ofRat ln * negPartR y + ofRat (ρ / 2) * sqR y) -
            (ofRat lp * posPartR x + ofRat ln * negPartR x + ofRat (ρ / 2) * sqR x)) ≤
        (absR (ofRat lp) + absR (ofRat ln) +
          ofRat (ρ / 2) * (ofRat 2 * absR x + ofRat 1)) * δ := by
  intro y δ _ hδ1 hclose
  have ht1 := absR_add_sub_le
    (ofRat lp * posPartR y + ofRat ln * negPartR y) (ofRat (ρ / 2) * sqR y)
    (ofRat lp * posPartR x + ofRat ln * negPartR x) (ofRat (ρ / 2) * sqR x)
  have ht2 := absR_add_sub_le (ofRat lp * posPartR y) (ofRat ln * negPartR y)
    (ofRat lp * posPartR x) (ofRat ln * negPartR x)
  have h1 : absR (ofRat lp * posPartR y - ofRat lp * posPartR x) ≤ absR (ofRat lp) * δ := by
    rw [← af_mul_sub, absR_mul]
    exact mul_le_mul_of_nonneg_left (le_trans (posPartR_sub_absR_le x y) hclose) (absR_nonneg _)
  have h2 : absR (ofRat ln * negPartR y - ofRat ln * negPartR x) ≤ absR (ofRat ln) * δ := by
    rw [← af_mul_sub, absR_mul]
    exact mul_le_mul_of_nonneg_left (le_trans (negPartR_sub_absR_le x y) hclose) (absR_nonneg _)
  have hρ2_nn : (0 : R) ≤ ofRat (ρ / 2) := ofRat_nonneg (rat_div_nonneg hρ (by decide))
  have h3 : absR (ofRat (ρ / 2) * sqR y - ofRat (ρ / 2) * sqR x) ≤
      ofRat (ρ / 2) * (ofRat 2 * absR x + ofRat 1) * δ := by
    rw [← af_mul_sub, absR_mul, absR_of_nonneg hρ2_nn]
    have hfac_nn : 0 ≤ ofRat 2 * absR x + ofRat 1 :=
      af_an (mul_nonneg (le_of_lt ofRat_two_pos) (absR_nonneg x)) (le_of_lt zero_lt_one)
    have hs3 := le_trans (sqR_sub_absR_le x y)
      (le_trans (mul_le_mul_of_nonneg_right
          (add_le_add_left (le_trans hclose hδ1) (ofRat 2 * absR x)) (absR_nonneg (y - x)))
        (mul_le_mul_of_nonneg_left hclose hfac_nn))
    have hm := mul_le_mul_of_nonneg_left hs3 hρ2_nn
    rwa [← mul_assoc] at hm
  have hsum := le_trans ht1 (af_add_le (le_trans ht2 (af_add_le h1 h2)) h3)
  rwa [← right_distrib, ← right_distrib] at hsum

/-- **Fixed-Support Local Continuity of `pwqL0ObjR` over EVERY `[ArchimedeanField R]`
(`<= std3`, ZERO `hlo`/`hhi`/`hcurv` restrictions):** -/
public theorem pwqL0ObjR_continuous_same_supp (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (lam0 : RVec P.p) (β : Fin P.p → R) {ε : R} (hε : 0 < ε) :
    ∃ δ : R, 0 < δ ∧
      ∀ γ : Fin P.p → R, suppEqR γ β → (∀ j : Fin P.p, absR (γ j - β j) < δ) →
        absR (pwqL0ObjR P ch lam0 γ - pwqL0ObjR P ch lam0 β) < ε := by
  classical
  rcases pwqDataFit_lip_bound (R := R) P ch hValid β with ⟨Cfit, hCfit_nn, hCfit⟩
  let Cpen : R := finSumR fun j : Fin P.p =>
    absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
      ofRat (P.rho j / 2) * (ofRat 2 * absR (β j) + ofRat 1)
  have hCpen_nn : 0 ≤ Cpen := finSumR_nonneg fun j => by
    have h3 : (0 : R) ≤ ofRat (P.rho j / 2) :=
      ofRat_nonneg (rat_div_nonneg (P.hrho j) (by decide))
    have h4 : (0 : R) ≤ ofRat 2 * absR (β j) + ofRat 1 :=
      af_an (mul_nonneg (le_of_lt ofRat_two_pos) (absR_nonneg (β j))) (le_of_lt zero_lt_one)
    exact af_an (af_an (absR_nonneg _) (absR_nonneg _)) (mul_nonneg h3 h4)
  have ⟨hδ_pos, hδ1, hCδ⟩ := lip_strict_lt_eps hCfit_nn hCpen_nn hε
  refine ⟨minR (ofRat 1) (ε / (Cfit + Cpen + ofRat 1)), hδ_pos, fun γ hsupp hγ => ?_⟩
  let δ := minR (ofRat 1) (ε / (Cfit + Cpen + ofRat 1))
  have hγ_le : ∀ j, absR (γ j - β j) ≤ δ := fun j => le_of_lt (hγ j)
  have hfit := hCfit γ δ (le_of_lt hδ_pos) hδ1 hγ_le
  have hpen : absR (finSumR (fun j => P.penCoordR j (γ j)) -
      finSumR (fun j => P.penCoordR j (β j))) ≤ Cpen * δ := by
    rw [← finSumR_sub]; refine le_trans (finSumR_absR_le _) ?_
    have hs := finSumR_le fun j =>
      penCoord_lip_bound (R := R) (P.lamPos j) (P.lamNeg j) (P.rho j) (P.hrho j) (β j)
        (γ j) δ (le_of_lt hδ_pos) hδ1 (hγ_le j)
    have hr : finSumR (fun j : Fin P.p =>
        (absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
          ofRat (P.rho j / 2) * (ofRat 2 * absR (β j) + ofRat 1)) * δ) = Cpen * δ := by
      dsimp only [Cpen]; rw [mul_comm Cpen δ, ← finSumR_mul_left]
      exact finSumR_congr fun _ => mul_comm _ δ
    rwa [hr] at hs
  have hl0_eq : finSumR (fun j : Fin P.p => if γ j = 0 then (0 : R) else ofRat (lam0 j)) =
      finSumR (fun j : Fin P.p => if β j = 0 then (0 : R) else ofRat (lam0 j)) := by
    refine finSumR_congr fun j => ?_
    by_cases h0 : β j = 0
    · simp [h0, (hsupp j).mpr h0]
    · have h0γ : γ j ≠ 0 := fun hz => h0 ((hsupp j).mp hz)
      simp [h0, h0γ]
  have hdiff : pwqL0ObjR P ch lam0 γ - pwqL0ObjR P ch lam0 β =
      (pwqDataFitR ch (P.resR γ) + finSumR (fun j => P.penCoordR j (γ j))) -
      (pwqDataFitR ch (P.resR β) + finSumR (fun j => P.penCoordR j (β j))) := by
    unfold pwqL0ObjR; rw [finSumR_add, finSumR_add, ← add_assoc, ← add_assoc, hl0_eq]
    exact af_add_sub_add_right _ _ _
  rw [hdiff]
  have htri := absR_add_sub_le
    (pwqDataFitR ch (P.resR γ)) (finSumR (fun j => P.penCoordR j (γ j)))
    (pwqDataFitR ch (P.resR β)) (finSumR (fun j => P.penCoordR j (β j)))
  exact af_lt_of_le_lt (le_trans htri (by rw [right_distrib]; exact af_add_le hfit hpen)) hCδ

/-- **Support- & `MinEffectFeas`-Preserving Rational Approximation for `pwqL0ObjR` (`<= std3`):**
Directly on `UnifiedProb` + `PwqChannels` (arbitrary `Option Rat` boxes including `[0, +∞)^p`,
ZERO `hlo`/`hhi`/`hcurv` restrictions). -/
public theorem exists_rat_approx_pwq_same_supp (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (lam0 : RVec P.p) {dEff : Rat} (hd : 0 ≤ dEff)
    (β' : Fin P.p → R) (hβ' : P.BoxFeasR β') (hme : MinEffectFeasR dEff β')
    {ε : R} (hε : 0 < ε) :
    ∃ q : RVec P.p, P.BoxFeas q ∧ (∀ j : Fin P.p, q j = 0 ↔ β' j = 0) ∧
      supportCount q = supportSizeR β' ∧ MinEffectFeas dEff q ∧
      absR (pwqL0ObjR P ch lam0 (fun j => ofRat (R := R) (q j)) - pwqL0ObjR P ch lam0 β') < ε := by
  rcases pwqL0ObjR_continuous_same_supp P ch hValid lam0 β' hε with ⟨δ, hδ_pos, hcont⟩
  have hex : ∀ j : Fin P.p,
      ∃ qj : Rat, loSat (P.lo j) qj ∧ hiSat (P.hi j) qj ∧ (qj = 0 ↔ β' j = 0) ∧
        (qj = 0 ∨ dEff ≤ qj.abs) ∧ absR (ofRat (R := R) qj - β' j) < δ :=
    fun j => exists_rat_approx_in_box_opt_min_effect (P.lo j) (P.hi j) dEff hd (β' j)
      (hβ' j).1 (hβ' j).2 (hme j) hδ_pos
  let q : RVec P.p := fun j => Classical.choose (hex j)
  have hq := fun j => Classical.choose_spec (hex j)
  have hsupp : suppEqR (fun j => ofRat (R := R) (q j)) β' := fun j => by
    rw [ofRat_eq_zero_iff]; exact (hq j).2.2.1
  have hcard : supportCount q = supportSizeR β' := by
    rw [← L0BwenProb.supportSizeR_ofRat (R := R) q]
    exact L0BwenProb.supportSizeR_eq_of_suppEq _ _ hsupp
  exact ⟨q, fun j => ⟨(hq j).1, (hq j).2.1⟩, fun j => (hq j).2.2.1, hcard,
    fun j => (hq j).2.2.2.1, hcont (fun j => ofRat (q j)) hsupp (fun j => (hq j).2.2.2.2)⟩

end ContinuityAndApprox

/-! ## 2. Universal `ℚ^p → R^p` Lifts of `PwqPoolInv` (Rashomon & `M = 1` Global Optimality) -/

section UniversalLifts

variable {R : Type u} [ArchimedeanField R]

private theorem cardFeas_of_eq_pwq {p : Nat} {mode : CardMode} {q : RVec p} {β' : Fin p → R}
    (hcard : CardFeasR mode β') (heq : supportCount q = supportSizeR β') :
    CardFeas mode q := by
  cases mode with
  | atMost _ => unfold CardFeas; unfold CardFeasR at hcard; omega
  | exact _ => unfold CardFeas; unfold CardFeasR at hcard; omega

private theorem pwq_exists_rat_approx_feas {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} {flags : BitVec 64} {K : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    (hChValid : PwqValidChannels ch) (hdmin : pwq1HasMinEff flags = true → 0 ≤ dmin)
    {β' : Fin P.p → R} (hF : PwqFeasR P flags K dmin compId β') {ε : R} (hε : 0 < ε) :
    ∃ q : RVec P.p, PwqFeas P flags K dmin compId q ∧
      (∀ j : Fin P.p, q j = 0 ↔ β' j = 0) ∧
      absR (pwqL0ObjR P ch lam0 (fun j => ofRat (R := R) (q j)) - pwqL0ObjR P ch lam0 β') < ε := by
  let dEff : Rat := if pwq1HasMinEff flags then dmin else 0
  have hdNN : 0 ≤ dEff := by
    dsimp only [dEff]; by_cases hmf : pwq1HasMinEff flags = true
    · simp only [hmf, ↓reduceIte]; exact hdmin hmf
    · simp [hmf]
  have hmeR : MinEffectFeasR dEff β' := by
    dsimp only [dEff]; by_cases hmf : pwq1HasMinEff flags = true
    · simp only [hmf, ↓reduceIte]; exact hF.2.2.1 hmf
    · simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      exact fun j => Or.inr (by rw [ofRat_zero]; exact absR_nonneg (β' j))
  obtain ⟨q, hqB, hqS, hqC, hqM, hnear⟩ :=
    exists_rat_approx_pwq_same_supp P ch hChValid lam0 hdNN β' hF.1 hmeR hε
  refine ⟨q, ⟨hqB, cardFeas_of_eq_pwq hF.2.1 hqC,
    fun hmf => by dsimp only [dEff] at hqM; simpa [hmf] using hqM,
    fun hcd j₁ j₂ hne hcid => ?_⟩, hqS, hnear⟩
  rcases hF.2.2.2 hcd j₁ j₂ hne hcid with h1 | h2
  · exact Or.inl ((hqS j₁).mpr h1)
  · exact Or.inr ((hqS j₂).mpr h2)

/-- **Universal `ℚ^p → R^p` Lift for `PWC1` Best-`M` Rashomon Certificates (`<= std3`):**
Lifts any rational empty-stack `PwqPoolInv` directly on `UnifiedProb` / `PwqChannels`
(arbitrary `Option Rat` boxes including `[0, +∞)^p`, ZERO `hlo`/`hhi`/`hcurv` restrictions,
supporting `EXACT_K`, `COMP_DISTINCT`, `MIN_EFFECT`, and `PWQ_OBBT`) to **EVERY**
`[ArchimedeanField R]`. -/
public theorem pwq_rashomon_lift_to_archimedean {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} {flags : BitVec 64} {K M : Nat} {dmin tol : Rat}
    {compId : Fin P.p → Nat} {pool : TopMPool P.p}
    (hChValid : PwqValidChannels ch) (hdmin : pwq1HasMinEff flags = true → 0 ≤ dmin)
    (hInv : PwqPoolInv P ch lam0 flags K dmin compId M pool tol []) :
    (∀ a : Nat, a < pool.len →
      PwqFeasR (R := R) P flags K dmin compId (fun j => ofRat (pool.beta a j)) ∧
      pwqL0ObjR P ch lam0 (fun j => ofRat (R := R) (pool.beta a j)) ≤ ofRat (pool.pHi a)) ∧
    (∀ β' : Fin P.p → R, PwqFeasR P flags K dmin compId β' →
      (∀ a : Nat, a < pool.len → ¬ suppEqR β' (fun j => ofRat (pool.beta a j))) →
      pool.len = M ∧ 0 < M ∧
        ofRat (R := R) (pool.pHi (M - 1)) - pwqL0ObjR P ch lam0 β' ≤ ofRat tol ∧
        pwqL0ObjR P ch lam0 (fun j => ofRat (pool.beta (M - 1) j)) - pwqL0ObjR P ch lam0 β' ≤
          ofRat tol) ∧
    (∀ a : Nat, a < pool.len →
      ∀ β' : Fin P.p → R, PwqFeasR P flags K dmin compId β' →
        suppEqR β' (fun j => ofRat (pool.beta a j)) →
        ofRat (R := R) (pool.pHi a) - pwqL0ObjR P ch lam0 β' ≤ ofRat tol ∧
        pwqL0ObjR P ch lam0 (fun j => ofRat (pool.beta a j)) - pwqL0ObjR P ch lam0 β' ≤
          ofRat tol) := by
  have hDomQ : ∀ β : RVec P.p, PwqFeas P flags K dmin compId β →
      (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
      pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - pwqL0Obj P ch lam0 β ≤ tol := by
    intro β hβ hnot
    rcases hInv.2.2 β hβ with ⟨a, ha, hs, _⟩ | ⟨_, hm, _⟩ | ⟨hfull, hMpos, hcut⟩
    · exact False.elim (hnot a ha hs)
    · cases hm
    · exact ⟨hfull, hMpos, hcut⟩
  have hPerSQ : ∀ a : Nat, a < pool.len →
      ∀ β : RVec P.p, PwqFeas P flags K dmin compId β → suppEq β (pool.beta a) →
        pool.pHi a - pwqL0Obj P ch lam0 β ≤ tol := by
    intro a ha β hβ hsupp
    rcases hInv.2.2 β hβ with ⟨b, hb, hsb, hgap⟩ | ⟨_, hm, _⟩ | ⟨hfull, hMpos, hcut⟩
    · have hab : a = b := Classical.byContradiction fun hne =>
        hInv.1.2.2.1 a b ha hb hne (suppEq_trans (suppEq_symm hsupp) hsb)
      subst hab; exact hgap
    · cases hm
    · have haM : a ≤ M - 1 := Nat.le_sub_one_of_lt (hfull ▸ ha)
      have hMlt : M - 1 < pool.len := by rw [hfull]; exact Nat.sub_lt hMpos Nat.zero_lt_one
      exact r_sub_le_trans (hInv.1.2.2.2 a (M - 1) haM hMlt) hcut
  have hEntry : ∀ a : Nat, a < pool.len →
      PwqFeasR (R := R) P flags K dmin compId (fun j => ofRat (pool.beta a j)) ∧
      pwqL0ObjR P ch lam0 (fun j => ofRat (R := R) (pool.beta a j)) ≤ ofRat (pool.pHi a) :=
    fun a ha => by
    have ⟨hf, hle⟩ := hInv.1.2.1 a ha
    exact ⟨(pwqFeasR_ofRat_iff P flags K dmin compId _).mpr hf,
      by rw [pwqL0ObjR_ofRat]; exact ofRat_le hle⟩
  refine ⟨hEntry, ?_, ?_⟩
  · intro β' hF hnot
    obtain ⟨q0, hq0F, hq0S, _⟩ :=
      pwq_exists_rat_approx_feas (ch := ch) (lam0 := lam0) hChValid hdmin hF (zero_lt_one (R := R))
    have hq0Not : ∀ a : Nat, a < pool.len → ¬ suppEq q0 (pool.beta a) := fun a ha hsq =>
      hnot a ha fun j => by rw [ofRat_eq_zero_iff]; exact (hq0S j).symm.trans (hsq j)
    have ⟨hfull, hMpos, _⟩ := hDomQ q0 hq0F hq0Not
    have hbound : ofRat (R := R) (pool.pHi (M - 1) - tol) ≤ pwqL0ObjR P ch lam0 β' := by
      apply le_of_forall_pos_lt; intro ε hε
      obtain ⟨q, hqF, hqS, hnear⟩ :=
        pwq_exists_rat_approx_feas (ch := ch) (lam0 := lam0) hChValid hdmin hF hε
      have hqNot : ∀ a : Nat, a < pool.len → ¬ suppEq q (pool.beta a) := fun a ha hsq =>
        hnot a ha fun j => by rw [ofRat_eq_zero_iff]; exact (hqS j).symm.trans (hsq j)
      have hqOpt := (hDomQ q hqF hqNot).2.2
      have hbd : ofRat (R := R) (pool.pHi (M - 1) - tol) ≤
          pwqL0ObjR P ch lam0 (fun j => ofRat (q j)) := by
        rw [pwqL0ObjR_ofRat]; exact ofRat_le (r_sub_le_swap hqOpt)
      exact af_lt_add_of_le_of_absR_sub_lt hbd hnear
    rw [ofRat_sub] at hbound
    have hobjM := (hEntry (M - 1) (by rw [hfull]; exact Nat.sub_lt hMpos Nat.zero_lt_one)).2
    have hgap1 : ofRat (R := R) (pool.pHi (M - 1)) - pwqL0ObjR P ch lam0 β' ≤ ofRat tol :=
      af_sub_le_swap hbound
    exact ⟨hfull, hMpos, hgap1, le_trans (af_sub_le hobjM (le_refl _)) hgap1⟩
  · intro a ha β' hF hsupp
    have hbound : ofRat (R := R) (pool.pHi a - tol) ≤ pwqL0ObjR P ch lam0 β' := by
      apply le_of_forall_pos_lt; intro ε hε
      obtain ⟨q, hqF, hqS, hnear⟩ :=
        pwq_exists_rat_approx_feas (ch := ch) (lam0 := lam0) hChValid hdmin hF hε
      have hqSupp : suppEq q (pool.beta a) := fun j => by
        have hs := hsupp j; rw [ofRat_eq_zero_iff] at hs; exact (hqS j).trans hs
      have hqOpt := hPerSQ a ha q hqF hqSupp
      have hbd : ofRat (R := R) (pool.pHi a - tol) ≤
          pwqL0ObjR P ch lam0 (fun j => ofRat (q j)) := by
        rw [pwqL0ObjR_ofRat]; exact ofRat_le (r_sub_le_swap hqOpt)
      exact af_lt_add_of_le_of_absR_sub_lt hbd hnear
    rw [ofRat_sub] at hbound
    have hobjA := (hEntry a ha).2
    have hgap1 : ofRat (R := R) (pool.pHi a) - pwqL0ObjR P ch lam0 β' ≤ ofRat tol :=
      af_sub_le_swap hbound
    exact ⟨hgap1, le_trans (af_sub_le hobjA (le_refl _)) hgap1⟩

/-- **Universal `ℚ^p → R^p` Lift for `PWC1` `M = 1` Global Optimality (`<= std3`):**
Directly lifts any empty-stack `M = 1` `PwqPoolInv` (`1 ≤ pool.len`) to **EVERY**
`[ArchimedeanField R]` with ZERO `hlo`/`hhi`/`hcurv` restrictions. -/
public theorem pwq_global_opt_lift_to_archimedean {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} {flags : BitVec 64} {K : Nat} {dmin tol : Rat}
    {compId : Fin P.p → Nat} {pool : TopMPool P.p}
    (hChValid : PwqValidChannels ch) (hdmin : pwq1HasMinEff flags = true → 0 ≤ dmin)
    (hlen1 : 1 ≤ pool.len)
    (hInv : PwqPoolInv P ch lam0 flags K dmin compId 1 pool tol []) :
    PwqFeasR (R := R) P flags K dmin compId (fun j => ofRat (pool.beta 0 j)) ∧
    pwqL0ObjR P ch lam0 (fun j => ofRat (R := R) (pool.beta 0 j)) ≤ ofRat (pool.pHi 0) ∧
    ∀ β' : Fin P.p → R, PwqFeasR P flags K dmin compId β' →
      ofRat (R := R) (pool.pHi 0) - pwqL0ObjR P ch lam0 β' ≤ ofRat tol ∧
      pwqL0ObjR P ch lam0 (fun j => ofRat (pool.beta 0 j)) - pwqL0ObjR P ch lam0 β' ≤
        ofRat tol := by
  have hlenEq : pool.len = 1 := Nat.le_antisymm hInv.1.1 hlen1
  have ⟨hEnt, hDom, hPerS⟩ := pwq_rashomon_lift_to_archimedean (R := R) hChValid hdmin hInv
  have h0 := hEnt 0 (by omega)
  refine ⟨h0.1, h0.2, fun β' hF => ?_⟩
  by_cases hs : suppEqR β' (fun j => ofRat (R := R) (pool.beta 0 j))
  · exact hPerS 0 (by omega) β' hF hs
  · have hnot : ∀ a : Nat, a < pool.len →
        ¬ suppEqR β' (fun j => ofRat (R := R) (pool.beta a j)) := fun a ha => by
      have ha0 : a = 0 := by omega
      subst ha0; exact hs
    have h2 := hDom β' hF hnot
    exact ⟨h2.2.2.1, h2.2.2.2⟩

end UniversalLifts

#assert_std3 pwqFeasR_ofRat_iff
#assert_std3 pwqPointLossR_lip_bound
#assert_std3 pwqPointLossR_continuous
#assert_std3 pwqL0ObjR_continuous_same_supp
#assert_std3 exists_rat_approx_pwq_same_supp
#assert_std3 pwq_rashomon_lift_to_archimedean
#assert_std3 pwq_global_opt_lift_to_archimedean

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ArchimedeanLift
