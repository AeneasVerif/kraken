/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.RealGrind
public import LeanQbe.T.Examples.Flint.Proofs.RealTransBase
public import LeanQbe.T.Examples.Flint.Proofs.RealTransExp
public import LeanQbe.T.Examples.Flint.Proofs.RealTransLog
public import LeanQbe.T.Examples.Flint.Proofs.RealTransTrig
public import LeanQbe.T.Examples.Flint.Proofs.RealTransAtan
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Unified Zero-Mathlib Elementary Real Analysis Hub (`Flint/Proofs/RealTrans.lean`)

Exports 100% of the pure real-analysis theorems required by:
* `Flint/Proofs/ArbTransMath.lean` (all 22 staged analysis primitives)
* `Flint/Proofs/AcbMath.lean` (all 14 fields of `RealTransLaws`, including `rt_cAtan_double_arg`)
* `Flint/Proofs/QqbarAuxMath.lean` (all 7 fields of `QqbarTrigLaws`)

All proofs are pure `<= std3` (`propext`, `Classical.choice`, `Quot.sound` only), `0` `sorry`,
zero Mathlib, zero C0/Kraken/FrameCalc dependencies, parametrized by `RealRefSpec` (discharged
in one line once `Ref/Real.lean` exports its 17 characterization lemmas).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

/-- Exact `AcbMath.RealTransLaws.cAtan_double_arg`:
`arg((1 - a^2)/(1 + a^2) + i * 2a/(1 + a^2)) = 2 * atan(a)` for all `a : CReal`. -/
public theorem rt_cAtan_double_arg (hR : RealRefSpec) (a : CReal) :
    cComplexArg ((1 - a * a) / (1 + a * a), (CReal.ofRat 2 * a) / (1 + a * a)) =
      CReal.ofRat 2 * cAtan a := by
  have h1pa2_pos : (0 : CReal) < 1 + a * a := by have := CReal.sq_nonneg a; grind
  have h1pa2_ne : 1 + a * a ≠ 0 := h1pa2_pos.2.symm
  have hinv_pos := rt_creal_inv_pos h1pa2_pos
  unfold cComplexArg; dsimp only
  have hquot : (CReal.ofRat 2 * a / (1 + a * a)) / ((1 - a * a) / (1 + a * a)) =
      CReal.ofRat 2 * a / (1 - a * a) := by
    by_cases h0 : 1 - a * a = 0
    · rw [h0]; grind
    · grind
  by_cases h1 : (0 : CReal) < (1 - a * a) / (1 + a * a)
  · simp only [h1, ↓reduceIte, hquot]
    have h1ma2 : (0 : CReal) < 1 - a * a := by
      have hm := CReal.mul_lt_mul_of_pos_right h1 h1pa2_pos
      rw [CReal.zero_mul, CReal.div_eq_mul_inv, CReal.mul_assoc,
        CReal.inv_mul_cancel h1pa2_ne, CReal.mul_one] at hm; exact hm
    have ha_lt1 : a < 1 := by
      rcases CReal.le_total 1 a with hge | hle
      · exfalso
        have hsq : 1 ≤ a * a := by
          have := CReal.mul_le_mul_of_nonneg_left hge CReal.zero_lt_one.1
          have := CReal.mul_le_mul_of_nonneg_right hge (by grind : 0 ≤ a); grind
        grind
      · exact ⟨hle, fun heq => by rw [heq] at h1ma2; grind⟩
    have ha_gt : -(1 : CReal) < a := by
      rcases CReal.le_total a (-1) with hle | hge
      · exfalso
        have hna : 1 ≤ -a := by grind
        have hsq : 1 ≤ (-a) * (-a) := by
          have := CReal.mul_le_mul_of_nonneg_left hna CReal.zero_lt_one.1
          have := CReal.mul_le_mul_of_nonneg_right hna (by grind : 0 ≤ -a); grind
        rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at hsq; grind
      · exact ⟨hge, fun heq => by rw [← heq] at h1ma2; grind⟩
    exact rt_cAtan_double_lt1 hR ha_gt ha_lt1
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (1 - a * a) / (1 + a * a) < 0
    · simp only [h2, ↓reduceIte, hquot]
      have h1ma2 : 1 - a * a < 0 := by
        have hm := CReal.mul_lt_mul_of_pos_right h2 h1pa2_pos
        rw [CReal.zero_mul, CReal.div_eq_mul_inv, CReal.mul_assoc,
          CReal.inv_mul_cancel h1pa2_ne, CReal.mul_one] at hm; exact hm
      by_cases h3 : 0 ≤ CReal.ofRat 2 * a / (1 + a * a)
      · simp only [h3, ↓reduceIte]
        have ha_nn : 0 ≤ a := by
          have hm := CReal.mul_le_mul_of_nonneg_right h3 h1pa2_pos.1
          rw [CReal.zero_mul, CReal.div_eq_mul_inv, CReal.mul_assoc,
            CReal.inv_mul_cancel h1pa2_ne, CReal.mul_one] at hm
          have hhalf := CReal.mul_le_mul_of_nonneg_left hm
            ((CReal.ofRat_le_iff 0 (1 / 2)).mpr (by grind))
          rw [CReal.mul_zero, ← CReal.mul_assoc, ← CReal.ofRat_mul,
            show (1 / 2 : Rat) * 2 = 1 by grind, CReal.ofRat_one, CReal.one_mul] at hhalf
          exact hhalf
        have ha_gt1 : 1 < a := by
          rcases CReal.le_total a 1 with hle | hge
          · exfalso
            have hsq : a * a ≤ 1 := by
              have h1' := CReal.mul_le_mul_of_nonneg_left hle ha_nn
              have h2' := CReal.mul_le_mul_of_nonneg_right hle CReal.zero_lt_one.1; grind
            grind
          · exact ⟨hge, fun heq => by rw [← heq] at h1ma2; grind⟩
        exact rt_cAtan_double_gt1 hR ha_gt1
      · simp only [h3, ↓reduceIte]
        have ha_neg : a < 0 := by
          rcases CReal.le_total 0 a with hge | hle
          · exfalso; apply h3
            rw [CReal.div_eq_mul_inv]
            exact CReal.mul_nonneg (CReal.mul_nonneg ((CReal.ofRat_le_iff 0 2).mpr (by decide)) hge)
              hinv_pos.1
          · exact ⟨hle, fun h0 => h3 (by rw [h0]; grind)⟩
        have hna_gt1 : 1 < -a := by
          rcases CReal.le_total (-a) 1 with hle | hge
          · exfalso
            have hsq : (-a) * (-a) ≤ 1 := by
              have h1' := CReal.mul_le_mul_of_nonneg_left hle (by grind : 0 ≤ -a)
              have h2' := CReal.mul_le_mul_of_nonneg_right hle CReal.zero_lt_one.1; grind
            rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at hsq; grind
          · exact ⟨hge, fun heq => by
              have : a = -1 := by grind
              rw [this] at h1ma2; grind⟩
        have hgt := rt_cAtan_double_gt1 hR hna_gt1
        have harg : CReal.ofRat 2 * -a / (1 - -a * -a) = -(CReal.ofRat 2 * a / (1 - a * a)) := by
          grind
        rw [harg, rt_cAtan_neg hR, rt_cAtan_neg hR] at hgt; grind
    · simp only [h2, ↓reduceIte]
      have hz1 : (1 - a * a) / (1 + a * a) = 0 := by
        rcases CReal.le_total 0 ((1 - a * a) / (1 + a * a)) with hge | hle
        · exact Classical.byContradiction fun hne => h1 ⟨hge, Ne.symm hne⟩
        · exact Classical.byContradiction fun hne => h2 ⟨hle, hne⟩
      have h1ma2 : a * a = 1 := by
        have hm := congrArg (· * (1 + a * a)) hz1
        rw [CReal.zero_mul, CReal.div_eq_mul_inv, CReal.mul_assoc,
          CReal.inv_mul_cancel h1pa2_ne, CReal.mul_one] at hm; grind
      have hor : a = 1 ∨ a = -1 := by
        have hf : (a - 1) * (a + 1) = 0 := by grind
        rcases CReal.mul_eq_zero_iff.mp hf with h | h
        · exact .inl (by grind)
        · exact .inr (by grind)
      rcases hor with rfl | rfl
      · have hpos : (0 : CReal) < CReal.ofRat 2 * 1 / (1 + 1 * 1) := by
          have : CReal.ofRat 2 * (1 : CReal) / (1 + 1 * 1) = 1 := by grind
          rw [this]; exact CReal.zero_lt_one
        simp only [hpos, ↓reduceIte, rt_cAtan_one hR]; grind
      · have hneg : CReal.ofRat 2 * (-1) / (1 + -1 * -1) < 0 := by
          have : CReal.ofRat 2 * (-1 : CReal) / (1 + -1 * -1) = -1 := by grind
          rw [this]; grind
        have hnpos : ¬ (0 : CReal) < CReal.ofRat 2 * (-1) / (1 + -1 * -1) :=
          fun hp => hneg.2 (CReal.le_antisymm hneg.1 hp.1)
        simp only [hnpos, hneg, ↓reduceIte, rt_cAtan_neg hR, rt_cAtan_one hR]; grind

/-- Convenience bundle: all 14 `AcbMath.RealTransLaws` fields proved purely from `RealRefSpec`. -/
public theorem rt_all_realTransLaws (hR : RealRefSpec) :
    (0 : CReal) ≤ cPi ∧
    cExp 0 = 1 ∧
    (∀ x : CReal, cExp x * cExp (-x) = 1) ∧
    cSin 0 = 0 ∧
    cCos 0 = 1 ∧
    cAtan 0 = 0 ∧
    (∀ x : CReal, cAtan (-x) = -cAtan x) ∧
    (∀ x : CReal, 0 ≤ x → 0 ≤ cAtan x) ∧
    (∀ x : CReal, cAtan x ≤ CReal.ofRat (1 / 2) * cPi) ∧
    (∀ u : CReal, (0 : CReal) < u → cAtan u + cAtan (1 / u) = CReal.ofRat (1 / 2) * cPi) ∧
    (∀ a : CReal, cComplexArg ((1 - a * a) / (1 + a * a), (CReal.ofRat 2 * a) / (1 + a * a)) =
      CReal.ofRat 2 * cAtan a) ∧
    cLog 1 = 0 ∧
    (∀ x : CReal, (0 : CReal) < x → cLog (cSqrt x) = CReal.ofRat (1 / 2) * cLog x) ∧
    (∀ x : CReal, -(1 : CReal) < x → x < 1 →
      cAtanh x = CReal.ofRat (1 / 2) * cLog ((1 + x) / (1 - x))) :=
  ⟨(rt_cPi_pos hR).1, rt_cExp_zero hR, rt_cExp_mul_neg hR, rt_cSin_zero hR, rt_cCos_zero hR,
   rt_cAtan_zero hR, rt_cAtan_neg hR, fun _ hx => rt_cAtan_nonneg hR hx,
   rt_cAtan_le_half_pi hR, fun _ hu => rt_cAtan_add_inv hR hu, rt_cAtan_double_arg hR,
   rt_cLog_one hR, fun _ hx => rt_cLog_cSqrt hR hx,
   fun _ h1 h2 => rt_cAtanh_eq_half_cLog hR h1 h2⟩

/-- Convenience bundle: all 7 `QqbarAuxMath.QqbarTrigLaws` fields proved purely from
`RealRefSpec`. -/
public theorem rt_all_qqbarTrigLaws (hR : RealRefSpec) :
    (0 : CReal) < cPi ∧
    cExp 0 = 1 ∧
    cSin 0 = 0 ∧
    cCos 0 = 1 ∧
    (∀ x y : CReal,
      cSin (x + y) = cSin x * cCos y + cCos x * cSin y ∧
      cCos (x + y) = cCos x * cCos y - cSin x * cSin y) ∧
    (cSin (CReal.ofRat (1 / 2) * cPi) = 1 ∧ cCos (CReal.ofRat (1 / 2) * cPi) = 0) ∧
    (∀ θ : CReal, (0 : CReal) < θ → θ < CReal.ofRat 2 * cPi → cCos θ ≠ 1) :=
  ⟨rt_cPi_pos hR, rt_cExp_zero hR, rt_cSin_zero hR, rt_cCos_zero hR, rt_cSin_cCos_add hR,
   rt_cSin_cCos_half_pi hR, fun _ h0 h1 => rt_cCos_ne_one_of_pos_lt_two_pi hR h0 h1⟩

/-- Complete machine-checked bundle of all 22 staged analysis primitives in `ArbTransMath.lean`. -/
public theorem rt_all_arbTransStaged (hR : RealRefSpec) :
    (∀ {m : Rat}, m.abs ≤ 1 / 2 → ∀ {k : Nat}, 1 ≤ k →
      CReal.ofRat (rtAtanSum m k - m.abs ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)) ≤
        cAtanHalf (CReal.ofRat m) ∧
      cAtanHalf (CReal.ofRat m) ≤
        CReal.ofRat (rtAtanSum m k + m.abs ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat))) ∧
    (∀ {m : Rat}, m.abs ≤ 1 / 2 → ∀ {k : Nat}, 1 ≤ k →
      let tail := m.abs * ((m * m) ^ k / (1 - m * m)) / ((2 * k + 1 : Nat) : Rat)
      CReal.ofRat (rtAtanhSum m k - tail) ≤ cAtanhHalf (CReal.ofRat m) ∧
      cAtanhHalf (CReal.ofRat m) ≤ CReal.ofRat (rtAtanhSum m k + tail)) ∧
    (∀ {u : Rat}, u.abs < 1 → ∀ {j : Nat}, 1 ≤ j →
      let tail := 2 * (u.abs ^ j / (natFact j : Rat))
      CReal.ofRat (rtExpSum u j - tail) ≤ cExp (CReal.ofRat u) ∧
      cExp (CReal.ofRat u) ≤ CReal.ofRat (rtExpSum u j + tail)) ∧
    (∀ {u : Rat}, u.abs < 1 → ∀ {j : Nat}, 1 ≤ j →
      let tail := u.abs ^ (2 * j + 1) / (natFact (2 * j + 1) : Rat)
      CReal.ofRat (rtSinSum u j - tail) ≤ cSin (CReal.ofRat u) ∧
      cSin (CReal.ofRat u) ≤ CReal.ofRat (rtSinSum u j + tail)) ∧
    (∀ {u : Rat}, u.abs < 1 → ∀ {j : Nat}, 1 ≤ j →
      let tail := u.abs ^ (2 * j) / (natFact (2 * j) : Rat)
      CReal.ofRat (rtCosSum u j - tail) ≤ cCos (CReal.ofRat u) ∧
      cCos (CReal.ofRat u) ≤ CReal.ofRat (rtCosSum u j + tail)) ∧
    cExp 0 = 1 ∧
    cExp 1 ≤ CReal.ofRat 3 ∧
    (∀ {r : Rat}, 0 ≤ r → r < 1 → cExp (CReal.ofRat r) - 1 ≤ CReal.ofRat (r / (1 - r))) ∧
    (∀ {x : CReal}, 0 ≤ x → 1 + x ≤ cExp x) ∧
    (∀ x y : CReal, cExp (x + y) = cExp x * cExp y) ∧
    cExp cLog2 = CReal.ofRat 2 ∧
    (∀ {x : CReal}, (0 : CReal) < x → cExp (cLog x) = x) ∧
    (∀ {x : CReal}, -(1 : CReal) < x → x < 1 →
      cAtanh x = CReal.ofRat (1 / 2) * cLog ((1 + x) / (1 - x))) ∧
    (∀ {m : Rat}, m.abs ≤ 1 / 2 → cAtanh (CReal.ofRat m) = cAtanhHalf (CReal.ofRat m)) ∧
    (∀ {x y : CReal} {B r : Rat}, 0 ≤ B → B < 1 → 0 ≤ r →
      (CReal.ofRat (-B) ≤ x ∧ x ≤ CReal.ofRat B) →
      (CReal.ofRat (-B) ≤ y ∧ y ≤ CReal.ofRat B) →
      (CReal.ofRat (-r) ≤ x - y ∧ x - y ≤ CReal.ofRat r) →
      CReal.ofRat (-(r / (1 - B * B))) ≤ cAtanh x - cAtanh y ∧
      cAtanh x - cAtanh y ≤ CReal.ofRat (r / (1 - B * B))) ∧
    (∀ x y : CReal,
      cSin (x + y) = cSin x * cCos y + cCos x * cSin y ∧
      cCos (x + y) = cCos x * cCos y - cSin x * cSin y) ∧
    (∀ x : CReal,
      cSin 0 = 0 ∧ cCos 0 = 1 ∧ cSin (-x) = -cSin x ∧ cCos (-x) = cCos x ∧
      (0 ≤ x → -x ≤ cSin x ∧ cSin x ≤ x)) ∧
    (cSin (CReal.ofRat (1 / 2) * cPi) = 1 ∧ cCos (CReal.ofRat (1 / 2) * cPi) = 0) ∧
    (cPi = CReal.ofRat 16 * cAtanHalf (CReal.ofRat (1 / 5)) -
      CReal.ofRat 4 * cAtanHalf (CReal.ofRat (1 / 239))) ∧
    (∀ x : CReal, cAtan x = CReal.ofRat 4 * cAtanHalf (rtAtanHalve (rtAtanHalve x))) ∧
    (∀ {u : CReal}, CReal.ofRat (-(1 / 2)) ≤ u → u ≤ CReal.ofRat (1 / 2) →
      CReal.ofRat 2 * cAtanHalf (rtAtanHalve u) = cAtanHalf u) ∧
    (∀ {x y : CReal} {r : Rat}, 0 ≤ r →
      (CReal.ofRat (-r) ≤ x - y ∧ x - y ≤ CReal.ofRat r) →
      CReal.ofRat (-r) ≤ cAtan x - cAtan y ∧ cAtan x - cAtan y ≤ CReal.ofRat r) :=
  ⟨fun {_} hm {_} hk => rt_cAtanHalf_ofRat_tail hR hm hk,
   fun {_} hm {_} hk => rt_cAtanhHalf_ofRat_tail hR hm hk,
   fun {_} hu {_} hj => rt_cExp_ofRat_tail hR hu hj,
   fun {_} hu {_} hj => rt_cSin_ofRat_tail hR hu hj,
   fun {_} hu {_} hj => rt_cCos_ofRat_tail hR hu hj,
   rt_cExp_zero hR,
   rt_cExp_one_le_three hR,
   fun {_} hr0 hr1 => rt_cExp_ofRat_sub_one_le_geom hR hr0 hr1,
   fun {_} hx => rt_one_add_le_cExp_of_nonneg hR hx,
   rt_cExp_add hR,
   rt_cExp_cLog2 hR,
   fun {_} hx => rt_cExp_cLog hR hx,
   fun {_} h1 h2 => rt_cAtanh_eq_half_cLog hR h1 h2,
   fun {_} hm => rt_cAtanh_ofRat_half_eq hR hm,
   fun {_ _ _ _} hB0 hB1 hr hx hy hxy => rt_cAtanh_lipschitz hR hB0 hB1 hr hx hy hxy,
   rt_cSin_cCos_add hR,
   rt_cSin_cCos_basic hR,
   rt_cSin_cCos_half_pi hR,
   hR.cPi_def_eq,
   hR.cAtan_def_eq,
   fun {_} h1 h2 => rt_cAtanHalf_halve hR h1 h2,
   fun {_ _ _} hr hxy => rt_cAtan_lipschitz hR hr hxy⟩

/-- Unconditional `RealRefSpec` witness discharged directly from `Ref/Real.lean` Section 8. -/
public theorem realRefSpec : RealRefSpec :=
  ⟨cLog2_approx,
   cAtanHalf_ofRat_approx,
   cAtanHalf_lip,
   cAtanhHalf_ofRat_approx,
   cAtanhHalf_lip,
   cExp_ofRat_approx,
   cExp_lip,
   cSin_ofRat_approx,
   cSin_lip,
   cCos_ofRat_approx,
   cCos_lip,
   cPi_def_eq,
   cAtan_def_eq,
   cLog_spec,
   cLog_of_nonpos,
   cAtanh_of_mem,
   cAtanh_of_not_mem⟩

#assert_std3 realRefSpec
#assert_std3 rt_cAtan_double_arg
#assert_std3 rt_all_realTransLaws
#assert_std3 rt_all_qqbarTrigLaws
#assert_std3 rt_all_arbTransStaged

end LeanQbe.T.Examples.Flint.Proofs
